// Independent replay. This pass does not use signature(), iso(),
// buildIndex(), deckIndex.count(), generator.grow(), or queue.decode().
// It visits every k-subset and sums one fixed weight per directed card.
package main

import (
	"cmp"
	"fmt"
	"math/bits"
	"slices"
	"sync"
)

// A second card classifier. Append each new triangular row on the right.
// For each as yet unclassified transitive matrix, label every matrix
// obtained by a linear extension. This enumerates its complete class.
func directWeights(k int) []uint64 {
	weight := make([]uint64, 1<<(k*(k-1)/2))
	classes := 0
	for code := range weight {
		if weight[code] != 0 {
			continue
		}
		var rows [7]uint16
		z := code
		for i := k - 1; i > 0; i-- {
			rows[i] = uint16(z & ((1 << i) - 1))
			z >>= i
		}
		valid := true
		for j := 0; j < k; j++ {
			for i := 0; i < j; i++ {
				if rows[j]&(1<<i) != 0 && rows[i]|rows[j] != rows[j] {
					valid = false
				}
			}
		}
		if !valid {
			continue
		}
		classes++
		w := mix(uint64(classes))
		var position [7]int
		var extend func(int, uint16, int)
		extend = func(depth int, used uint16, word int) {
			if depth == k {
				if weight[word] != 0 && weight[word] != w {
					panic("overlapping card classes")
				}
				weight[word] = w
				return
			}
			for x := 0; x < k; x++ {
				if used&(1<<x) != 0 || rows[x]&^used != 0 {
					continue
				}
				position[x] = depth
				row := 0
				for y := 0; y < k; y++ {
					if rows[x]&(1<<y) != 0 {
						row |= 1 << position[y]
					}
				}
				extend(depth+1, used|(1<<x), (word<<depth)|row)
			}
		}
		extend(0, 0, 0)
		if weight[code] != w {
			panic("identity missing from linear extensions")
		}
	}
	if classes != allCounts[k] {
		panic("incorrect number of linear-extension classes")
	}
	return weight
}

// For a candidate past D, compress its bits to the selected old vertices S.
// Subsets too small to reach k or too large to be prefixes of k-cards
// are omitted. At the final vertex every retained S has size k-1.
type projections struct {
	masks  []uint16
	shifts []uint8
	rows   [][]uint8
}

func makeProjections(i, n, k int) (r projections) {
	for s := 0; s < 1<<i; s++ {
		size := bits.OnesCount(uint(s))
		if size < k-(n-i) || size >= k {
			continue
		}
		r.masks = append(r.masks, uint16(s))
		r.shifts = append(r.shifts, uint8(size))
	}
	r.rows = make([][]uint8, 1<<i)
	for d := range r.rows {
		row := make([]uint8, len(r.masks))
		for j, mask := range r.masks {
			out := uint8(0)
			for x := i - 1; x >= 0; x-- {
				if mask&(1<<x) != 0 {
					out = (out << 1) | uint8((d>>x)&1)
				}
			}
			row[j] = out
		}
		r.rows[d] = row
	}
	return
}

type directRun struct {
	n, k, split int
	weight      []uint64
	proj        [maxN]projections
	prefixes    []uint64
	jobs        chan directJob
}
type directJob struct {
	down        [maxN]uint16
	ideals      [1 << (maxN - 1)]uint16
	cards       [1 << (maxN - 1)]uint32
	count, skew int
	total, code uint64
}

// Numeric order of past masks alone, unlike the primary size-first rule.
// A lexicographically least linear extension has nondecreasing past masks.
func (r *directRun) visit(p *directJob, i, count, skew int, code, total uint64, out *table) {
	if i == r.split && out == nil {
		if i == 7 {
			id := len(r.prefixes)
			if id >= 65536 {
				panic("direct prefix index overflow")
			}
			r.prefixes = append(r.prefixes, code)
			code = uint64(id)
		}
		p.total, p.code, p.count = total, code, count
		p.skew = skew
		r.jobs <- *p
		return
	}
	var last, twins uint16
	if i > 0 {
		last = p.down[i-1]
	}
	for j := 1; j < i; j++ {
		if p.down[j] != p.down[j-1] {
			continue
		}
		same := true
		for h := j + 1; h < i; h++ {
			b := (p.down[h] >> (j - 1)) & 3
			if b == 1 || b == 2 {
				same = false
				break
			}
		}
		if same {
			twins |= 1 << j
		}
	}
	shift := i * (i - 1) / 2
	if i >= 7 {
		shift -= 5
	}
	stage := &r.proj[i]
	for _, d := range p.ideals[:count] {
		if d < last || d&twins&^(d<<1) != 0 {
			continue
		}
		expanded := code | (uint64(d) << shift)
		// At m=12 retain all zero-skew orders and just the positive
		// orientation of each nonzero-skew dual pair. The difference
		// (#two predecessors - #two successors) is a 3-deck statistic.
		nextSkew := skew
		if r.n == 12 {
			a := bits.OnesCount16(d)
			nextSkew += a * (a - 1) / 2
			for _, past := range p.down[:i] {
				nextSkew -= bits.OnesCount16(d & past)
			}
			if i == r.n-1 {
				if nextSkew < 0 {
					continue
				}
				if nextSkew > 0 {
					expanded |= 1 << 63
				}
			}
		}
		sum := total
		row := stage.rows[d]
		if i == r.n-1 {
			for j, s := range stage.masks {
				word := (p.cards[s] << uint(r.k-1)) | uint32(row[j])
				sum += r.weight[word]
			}
			out.push(record{sum, expanded}, r.n)
			continue
		}
		for j, s := range stage.masks {
			word := (p.cards[s] << stage.shifts[j]) | uint32(row[j])
			if int(stage.shifts[j]) == r.k-1 {
				sum += r.weight[word]
			} else {
				p.cards[s|(1<<i)] = word
			}
		}
		p.down[i] = d
		next := count
		for _, old := range p.ideals[:count] {
			if old|d == old {
				p.ideals[next] = old | (1 << i)
				next++
			}
		}
		r.visit(p, i+1, next, nextSkew, expanded, sum, out)
	}
}

func (r *directRun) read(code uint64) (p order) {
	low := code
	if r.n > 7 {
		low = r.prefixes[code&65535]
	}
	for i := 0; i < r.n; i++ {
		if i == 7 {
			low = code >> 16
		}
		p.down[i] = uint16(low & ((1 << i) - 1))
		low >>= i
		for j := 0; j < i; j++ {
			if p.down[i]&(1<<j) != 0 {
				p.up[j] |= 1 << i
			}
		}
	}
	return
}

// Independent backtracking by propagating comparability constraints to
// unassigned vertices. Here the second input may have reversed labels.
func directIso(a, b *order, n int) bool {
	var avail [maxN]uint16
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			if bits.OnesCount16(a.up[i]) == bits.OnesCount16(b.up[j]) &&
				bits.OnesCount16(a.down[i]) == bits.OnesCount16(b.down[j]) {
				avail[i] |= 1 << j
			}
		}
		if avail[i] == 0 {
			return false
		}
	}
	var search func(int, [maxN]uint16) bool
	search = func(i int, options [maxN]uint16) bool {
		if i == n {
			return true
		}
		for choices := options[i]; choices != 0; choices &= choices - 1 {
			j := bits.TrailingZeros16(choices)
			next := options
			ok := true
			for h := i + 1; h < n; h++ {
				if a.up[i]&(1<<h) != 0 {
					next[h] &= b.up[j]
				} else {
					next[h] &^= b.up[j] | b.down[j] | (1 << j)
				}
				if next[h] == 0 {
					ok = false
					break
				}
			}
			if ok && search(i+1, next) {
				return true
			}
		}
		return false
	}
	return search(0, avail)
}

// Every equal projected sum must be explained by an explicit isomorphism
// or dual isomorphism. A false-positive hash tie would stop the check.
func (r *directRun) verify(v []record) (s stats) {
	slices.SortFunc(v, func(a, b record) int { return cmp.Compare(a.key, b.key) })
	s.records = len(v)
	for i := 0; i < len(v); {
		end := i + 1
		for end < len(v) && v[end].key == v[i].key {
			end++
		}
		s.distinct++
		if v[i].code>>63 == 1 {
			s.distinct++
			s.restored++
		}
		if end > i+1 {
			a := r.read(v[i].code)
			dual := false
			for j := i + 1; j < end; j++ {
				if v[i].code>>63 != v[j].code>>63 {
					panic("projected tie across different skew signs")
				}
				b := r.read(v[j].code)
				if directIso(&a, &b, r.n) {
					continue
				}
				b.up, b.down = b.down, b.up
				if !directIso(&a, &b, r.n) {
					panic(fmt.Sprintf("unresolved projected-deck tie at m=%d, k=%d: %v, %v", r.n, r.k, a.down, b.up))
				}
				dual = true
			}
			if dual {
				if v[i].code>>63 == 1 {
					panic("dual pair with both skews positive")
				}
				s.duals++
				s.distinct++
			}
		}
		i = end
	}
	return
}

func audit(n, k, workers int) {
	r := directRun{n: n, k: k, split: min(7, n-1), weight: directWeights(k), jobs: make(chan directJob, 8)}
	for i := 0; i < n; i++ {
		r.proj[i] = makeProjections(i, n, k)
	}
	partial := make([]table, workers)
	var wg sync.WaitGroup
	for w := range workers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for p := range r.jobs {
				r.visit(&p, r.split, p.count, p.skew, p.code, p.total, &partial[w])
			}
		}()
	}
	r.visit(&directJob{}, 0, 1, 0, 0, 0, nil)
	close(r.jobs)
	wg.Wait()
	fmt.Printf("Projected every card at m=%d. Checking ties.\n", n)
	work := make(chan int, buckets)
	done := make(chan stats, buckets)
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
				done <- r.verify(rows)
			}
		}()
	}
	wg.Wait()
	close(done)
	var total stats
	for s := range done {
		total.plus(s)
	}
	if total.distinct != allCounts[n] {
		panic(fmt.Sprintf("direct count mismatch: %+v", total))
	}
	fmt.Printf("AUDIT PASS m=%d k=%d retained=%d distinct=%d restored_by_duality=%d dual_ties=%d\n", n, k, total.records, total.distinct, total.restored, total.duals)
}
