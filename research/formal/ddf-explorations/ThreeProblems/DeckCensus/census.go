// Exhaustive finite check for the Wave 18 bounded causal-deck minima.
// Run with Run.ps1. The accompanying argument explains why the filters
// cannot separate any pair satisfying the Lean hypotheses.
package main

import (
	"flag"
	"fmt"
	"math/bits"
	"runtime"
	"slices"
	"sync"
)

const (
	maxN    = 12 // interior census limit
	capN    = 13 // includes the independent upper witnesses
	buckets = 256
	connBit = uint64(1) << 63
)

// Independent cross-checks, not an assumption in the generation algorithm.
// Brinkmann and McKay, Posets on up to 16 Points, Table 1.
var allCounts = [...]int{1, 1, 2, 5, 16, 63, 318, 2045, 16999, 183231, 2567284, 46749427, 1104891746}
var connectedCounts = [...]int{0, 1, 1, 3, 10, 44, 238, 1650, 14512, 163341, 2360719, 43944974, 1055019099}

type order struct{ down, up [capN]uint16 }
type record struct{ key, code uint64 }
type table [buckets][][]record

var showDual = flag.Bool("show-dual", false, "print a labelling of each surviving dual pair")

// Fixed-size blocks avoid a second large buffer when growing a bucket.
func (t *table) push(r record, n int) {
	b := r.key % buckets
	blocks := t[b]
	if len(blocks) == 0 || len(blocks[len(blocks)-1]) == cap(blocks[len(blocks)-1]) {
		size := 4096
		if n < 10 {
			size = 64
		}
		blocks = append(blocks, make([]record, 0, size))
		t[b] = blocks
	}
	j := len(blocks) - 1
	blocks[j] = append(blocks[j], r)
}

// Join a new maximal point over precisely D. Earlier vertices retain their
// strict past. The caller supplies an ideal of the already built prefix.
func (p *order) add(i int, d uint16) {
	p.down[i] = d
	for r := d; r != 0; r &= r - 1 {
		p.up[bits.TrailingZeros16(r)] |= 1 << i
	}
}

func (p *order) remove(i int, d uint16) {
	for r := d; r != 0; r &= r - 1 {
		p.up[bits.TrailingZeros16(r)] &^= 1 << i
	}
	p.down[i] = 0
}

func unpack(code uint64, n int) (p order) {
	for i := 1; i < n; i++ {
		p.add(i, uint16(code>>((i*(i-1))/2))&((1<<i)-1))
	}
	return
}

func (p *order) connected(n int) bool {
	seen, todo := uint16(1), uint16(1)
	for todo != 0 {
		i := bits.TrailingZeros16(todo)
		todo &= todo - 1
		fresh := (p.down[i] | p.up[i]) &^ seen
		todo |= fresh
		seen |= fresh
	}
	return n > 0 && seen == (1<<n)-1
}

// The hash of a sum of degree-(k-2)
// polynomials on vertex pairs. All arithmetic takes place in Z/(2^64).
// Only unequal keys reject a pair. Hash collisions lose speed, never data.
func mix(z uint64) uint64 {
	z ^= z >> 30
	z *= 0xbf58476d1ce4e5b9
	z ^= z >> 27
	z *= 0x94d049bb133111eb
	return z ^ (z >> 31)
}
func signature(p *order, n, k int) uint64 {
	var low, high [capN]uint64
	var s uint64
	for i := 0; i < n; i++ {
		a, b := uint64(bits.OnesCount16(p.down[i])), uint64(bits.OnesCount16(p.up[i]))
		low[i] = 0x323c0b31cb48d65d*a + 0xa148402417b9f135*b
		high[i] = 0x2fab6d33bbb11001*a + 0x4535fd3bc13749b9*b
		for j := 0; j < i; j++ {
			var z uint64
			if p.down[i]&(1<<j) != 0 {
				between := bits.OnesCount16(p.down[i] & p.up[j])
				z = 0x2ac66067d5866c59 + low[j] + high[i] + 0x9205137844e46819*uint64(between)
			} else {
				commonPast := bits.OnesCount16(p.down[i] & p.down[j])
				commonFuture := bits.OnesCount16(p.up[i] & p.up[j])
				z = 0x9cd2fbdf6c2c8d33 + low[j] + low[i] + 0x451d49ad74e93a29*uint64(commonPast) + 0xe0004159cb73b375*uint64(commonFuture)
			}
			switch k {
			case 4:
				s += z * z
			case 5:
				s += z * z * z
			case 6:
				s += z * z * z * z
			case 7:
				s += z * z * z * z * z
			default:
				panic("invalid deck size")
			}
		}
	}
	return mix(s)
}

// At depth i, ideals[:count] contains exactly the ideals of the prefix.
// A twin bit j records equal strict pasts and equal strict futures for j-1,j.
type generator struct {
	p      order
	ideals [1 << (maxN - 1)]uint16
}
type prefix struct {
	g        generator
	i, count int
	twins    uint16
	code     uint64
}

// Rows of vertices 0 through 6 use 21 bits. Encode their entire prefix
// by its index in the generated list (12 bits). Thus even a 12-element
// order takes only 57 bits. No hashes are used for decoding.
type queue struct {
	tasks    chan prefix
	prefixes []uint64
}

func (q *queue) decode(code uint64, n int) order {
	if n <= 7 {
		return unpack(code, n)
	}
	p := unpack(q.prefixes[code&4095], 7)
	for i := 7; i < n; i++ {
		p.add(i, uint16(code>>(i*(i-1)/2-9))&((1<<i)-1))
	}
	return p
}

func (g *generator) grow(i, count int, twins uint16, code uint64,
	n, k, split int, jobs *queue, out *table) {
	if i == split && jobs != nil {
		if i == 7 {
			id := len(jobs.prefixes)
			if id >= 4096 {
				panic("prefix index overflow")
			}
			jobs.prefixes = append(jobs.prefixes, code)
			code = uint64(id)
		}
		jobs.tasks <- prefix{*g, i, count, twins, code}
		return
	}
	var prev uint16
	if i > 0 {
		prev = g.p.down[i-1]
	}
	size := bits.OnesCount16(prev)
	for j := 0; j < count; j++ {
		d := g.ideals[j]
		degree := bits.OnesCount16(d)
		if degree < size || (degree == size && d < prev) || d&twins&^(d<<1) != 0 {
			continue
		}
		g.p.add(i, d)
		shift := i * (i - 1) / 2
		if i >= 7 {
			shift -= 9
		}
		nextCode := code | uint64(d)<<shift
		if i+1 == n {
			key := signature(&g.p, n, k)
			if g.p.connected(n) {
				nextCode |= connBit
			}
			out.push(record{key, nextCode}, n)
		} else {
			// An ideal containing i must include all of d.
			nextCount := count
			for _, e := range g.ideals[:count] {
				if d&^e == 0 {
					g.ideals[nextCount] = e | (1 << i)
					nextCount++
				}
			}
			nextTwins := twins &^ (d ^ (d << 1))
			if i > 0 && d == prev {
				nextTwins |= 1 << i
			}
			g.grow(i+1, nextCount, nextTwins, nextCode, n, k, split, jobs, out)
		}
		g.p.remove(i, d)
	}
}

// Given any two strict orders, try every possible matching of their
// vertices in order of the first argument's topological labels.
func iso(p, q *order, n int) bool {
	var choices [capN]uint16
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			if bits.OnesCount16(p.down[i]) == bits.OnesCount16(q.down[j]) &&
				bits.OnesCount16(p.up[i]) == bits.OnesCount16(q.up[j]) {
				choices[i] |= 1 << j
			}
		}
		if choices[i] == 0 {
			return false
		}
	}
	var image [capN]uint16
	var search func(int, uint16) bool
	search = func(i int, used uint16) bool {
		if i == n {
			return true
		}
		var wanted uint16
		for r := p.down[i]; r != 0; r &= r - 1 {
			wanted |= image[bits.TrailingZeros16(r)]
		}
		for c := choices[i] &^ used; c != 0; c &= c - 1 {
			if q.down[bits.TrailingZeros16(c)] != wanted {
				continue
			}
			image[i] = c & -c
			if search(i+1, used|image[i]) {
				return true
			}
		}
		return false
	}
	return search(0, 0)
}

// All transitive triangular k-bit-row matrices are indexed by their
// exact directed isomorphism class, using the same backtracking test.
type deckIndex struct {
	k  int
	id [1 << 21]int16
}

func buildIndex(k int) *deckIndex {
	d := &deckIndex{k: k}
	var reps []order
	byDegree := make(map[uint64][]int)
	for code := 0; code < 1<<(k*(k-1)/2); code++ {
		p := unpack(uint64(code), k)
		trans := true
		for i := 0; i < k; i++ {
			for s := p.down[i]; s != 0; s &= s - 1 {
				if p.down[bits.TrailingZeros16(s)]&^p.down[i] != 0 {
					trans = false
				}
			}
		}
		if !trans {
			continue
		}
		var key uint64
		for i := 0; i < k; i++ {
			key += mix(uint64(1 + 16*bits.OnesCount16(p.down[i]) + bits.OnesCount16(p.up[i])))
		}
		r := len(reps)
		for _, candidate := range byDegree[key] {
			if iso(&p, &reps[candidate], k) {
				r = candidate
				break
			}
		}
		if r == len(reps) {
			reps = append(reps, p)
			byDegree[key] = append(byDegree[key], r)
		}
		d.id[code] = int16(r + 1)
	}
	if len(reps) != allCounts[k] {
		panic("incorrect number of directed card classes")
	}
	return d
}

type deck [2045]uint16

func (index *deckIndex) count(p *order, n int) (hist deck) {
	var v [7]int
	var visit func(int, int, int)
	visit = func(start, t, code int) {
		if t == index.k {
			hist[index.id[code]-1]++
			return
		}
		for x := start; x <= n-(index.k-t); x++ {
			v[t] = x
			row := 0
			for j := 0; j < t; j++ {
				row |= int((p.down[x]>>v[j])&1) << j
			}
			visit(x+1, t+1, code|(row<<(t*(t-1)/2)))
		}
	}
	visit(0, 0, 0)
	return
}

// All five global invariants are covered by these four interior arrays
// together with the directed 3-deck implied by the directed k-deck.
type globals struct {
	degrees                       [capN * capN]uint16
	intervals, chains, antichains [capN + 1]uint16
}

func invariants(p *order, n int) (g globals) {
	var comparable [capN]uint16
	for i := 0; i < n; i++ {
		comparable[i] = p.down[i] | p.up[i]
		g.degrees[capN*bits.OnesCount16(p.down[i])+bits.OnesCount16(p.up[i])]++
		for r := p.down[i]; r != 0; r &= r - 1 {
			g.intervals[bits.OnesCount16(p.down[i]&p.up[bits.TrailingZeros16(r)])]++
		}
	}
	for s := uint16(0); s < 1<<n; s++ {
		chain, anti := true, true
		for r := s; r != 0; r &= r - 1 {
			i := bits.TrailingZeros16(r)
			others := r & (r - 1)
			chain = chain && others&^comparable[i] == 0
			anti = anti && others&comparable[i] == 0
			if !chain && !anti {
				break
			}
		}
		if chain {
			g.chains[bits.OnesCount16(s)]++
		}
		if anti {
			g.antichains[bits.OnesCount16(s)]++
		}
	}
	return
}

type stats struct {
	records, connected, distinct, ties, pairs, deckPairs, duals, hits, connectedHits int
	restored                                                                         int
}

func (s *stats) plus(t stats) {
	s.records += t.records
	s.connected += t.connected
	s.distinct += t.distinct
	s.ties += t.ties
	s.pairs += t.pairs
	s.deckPairs += t.deckPairs
	s.duals += t.duals
	s.hits += t.hits
	s.connectedHits += t.connectedHits
	s.restored += t.restored
}

func checkBucket(v []record, n int, index *deckIndex, jobs *queue) (s stats) {
	slices.SortFunc(v, func(a, b record) int {
		if a.key < b.key {
			return -1
		}
		if a.key > b.key {
			return 1
		}
		return 0
	})
	s.records = len(v)
	for i, end := 0, 0; i < len(v); i = end {
		end = i + 1
		for end < len(v) && v[i].key == v[end].key {
			end++
		}
		if end == i+1 {
			s.distinct++
			if v[i].code&connBit != 0 {
				s.connected++
			}
			continue
		}
		var small [8]order
		reps := small[:0]
		for _, r := range v[i:end] {
			p := jobs.decode(r.code, n)
			duplicate := false
			for j := range reps {
				if iso(&p, &reps[j], n) {
					duplicate = true
					break
				}
			}
			if !duplicate {
				s.distinct++
				if r.code&connBit != 0 {
					s.connected++
				}
				reps = append(reps, p)
			}
		}
		if len(reps) < 2 {
			continue
		}
		s.ties++
		cards := make([]deck, len(reps))
		for j := range reps {
			p := &reps[j]
			cards[j] = index.count(p, n)
			for h := 0; h < j; h++ {
				s.pairs++
				if cards[h] != cards[j] {
					continue
				}
				s.deckPairs++
				q := &reps[h]
				if invariants(p, n) != invariants(q, n) {
					continue
				}
				rev := order{down: q.up, up: q.down}
				if iso(p, &rev, n) {
					if *showDual {
						fmt.Printf("DUAL m=%d k=%d strict past masks %v and %v\n", n, index.k, p.down[:n], q.down[:n])
					}
					s.duals++
					continue
				}
				s.hits++
				if p.connected(n) && q.connected(n) {
					s.connectedHits++
				}
				fmt.Printf("HIT m=%d k=%d strict past masks %v and %v\n", n, index.k, p.down[:n], q.down[:n])
			}
		}
	}
	return
}

func census(n int, index *deckIndex, workers int) stats {
	k := index.k
	split := min(n-1, 7)
	jobs := &queue{tasks: make(chan prefix, 16)}
	var wg sync.WaitGroup
	partial := make([]table, workers)
	for w := range workers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for x := range jobs.tasks {
				x.g.grow(x.i, x.count, x.twins, x.code, n, k, split, nil, &partial[w])
			}
		}()
	}
	var g generator
	g.grow(0, 1, 0, 0, n, k, split, jobs, nil)
	close(jobs.tasks)
	wg.Wait()
	fmt.Printf("Generated m=%d. Sorting %d buckets.\n", n, buckets)
	results := make(chan stats, buckets)
	work := make(chan int, buckets)
	for b := range buckets {
		work <- b
	}
	close(work)
	for range workers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for b := range work {
				count := 0
				for w := range workers {
					for _, block := range partial[w][b] {
						count += len(block)
					}
				}
				rows := make([]record, 0, count)
				for w := range workers {
					for _, block := range partial[w][b] {
						rows = append(rows, block...)
					}
					partial[w][b] = nil
				}
				results <- checkBucket(rows, n, index, jobs)
			}
		}()
	}
	wg.Wait()
	close(results)
	var s stats
	for t := range results {
		s.plus(t)
	}
	if s.distinct != allCounts[n] || s.connected != connectedCounts[n] {
		panic(fmt.Sprintf("published count mismatch at m=%d: %+v", n, s))
	}
	return s
}

// Direct independent test of the upper-bound examples in Wave 18.
func path(k, side int) (p order) {
	type point struct{ level, row int }
	var lower, upper []point
	for level := 0; level <= k; level++ {
		for row := 0; row < 2; row++ {
			if (level == 0 && row != side) || (level == k && row == 0) {
				continue
			}
			x := point{level, row}
			if level%2 == 0 {
				lower = append(lower, x)
			} else {
				upper = append(upper, x)
			}
		}
	}
	if len(lower)+len(upper) != 2*k {
		panic("path size")
	}
	for i, x := range upper {
		var d uint16
		for j, y := range lower {
			if x.row != y.row || (x.level+1 != y.level && y.level+1 != x.level) {
				d |= 1 << j
			}
		}
		p.add(i+len(lower), d)
	}
	return
}
func newWitness(rows [6]uint16) (p order) {
	for j := 0; j < 7; j++ {
		var d uint16
		for i, r := range rows {
			d |= ((r >> j) & 1) << i
		}
		p.add(6+j, d)
	}
	return
}
func testWitness(index *deckIndex) {
	k := index.k
	n := 2 * k
	var p, q order
	if k == 7 {
		n = 13
		p = newWitness([6]uint16{120, 102, 85, 50, 25, 14})
		q = newWitness([6]uint16{120, 102, 85, 50, 41, 7})
	} else {
		p, q = path(k, 0), path(k, 1)
	}
	rev := order{down: q.up, up: q.down}
	if !p.connected(n) || !q.connected(n) || iso(&p, &q, n) || iso(&p, &rev, n) ||
		invariants(&p, n) != invariants(&q, n) || signature(&p, n, k) != signature(&q, n, k) ||
		index.count(&p, n) != index.count(&q, n) {
		panic("upper witness failed")
	}
	fmt.Printf("PASS connected upper witness k=%d, m=%d, bounded n=%d\n", k, n, n+2)
}

func main() {
	workers := flag.Int("workers", 4, "parallel workers, 1 through 8")
	minSize := flag.Int("min", 6, "minimum number of interior vertices")
	maxSize := flag.Int("max", maxN, "maximum number of interior vertices, 6 through 12")
	direct := flag.Bool("audit", false, "use the separate all-card projection audit")
	flag.Parse()
	if *workers < 1 || *workers > 8 || *minSize < 6 || *minSize > *maxSize || *maxSize > maxN {
		panic("invalid arguments")
	}
	runtime.GOMAXPROCS(*workers)
	if *direct {
		for n := *minSize; n <= *maxSize; n++ {
			audit(n, n/2+1, *workers)
		}
		return
	}
	fmt.Println("m k generated distinct connected tied_keys candidate_pairs equal_deck equal_five_duals hits connected_hits")
	for k := 4; k <= 7; k++ {
		index := buildIndex(k)
		testWitness(index)
		for n := max(*minSize, 2*k-2); n <= min(*maxSize, 2*k-1); n++ {
			s := census(n, index, *workers)
			fmt.Printf("%d %d %d %d %d %d %d %d %d %d %d\n", n, k, s.records, s.distinct, s.connected, s.ties, s.pairs, s.deckPairs, s.duals, s.hits, s.connectedHits)
			if s.hits != 0 {
				panic("counterexample found")
			}
		}
	}
}
