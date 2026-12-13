// Exact, bounded degree-shard pilot for nine-decks on fourteen points.
package main

import (
	"bufio"
	"flag"
	"fmt"
	"math/bits"
	"os"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

var nineJobs = flag.String("nineJobs", "", "file of nondecreasing past-degree prefixes in hexadecimal")
var nineSize = flag.Int("nineSize", 14, "thirteen-point control or fourteen-point pilot")
var nineRows = flag.Int("nineRows", 2000000, "maximum retained records per pilot job")
var nineThreads = flag.Int("nineThreads", 2, "logical processors for the bounded pilot")
var nineWorkers = flag.Int("nineWorkers", 1, "concurrent disjoint pilot jobs")
var nineStructural = flag.Bool("nineStructural", false, "count the sweep's analytic classes in the fixed pilot")

type wideOrder struct {
	down, up [16]uint16
}

func (p *wideOrder) add(i int, d uint16) {
	p.down[i] = d
	for r := d; r != 0; r &= r - 1 {
		p.up[bits.TrailingZeros16(r)] |= 1 << i
	}
}

func (p *wideOrder) remove(i int, d uint16) {
	p.down[i] = 0
	for r := d; r != 0; r &= r - 1 {
		p.up[bits.TrailingZeros16(r)] &^= 1 << i
	}
}

func wideIso(p, q *wideOrder, n int) bool {
	var targets [256]uint16
	var choices, image [16]uint16
	for i := range n {
		key := 16*bits.OnesCount16(q.down[i]) + bits.OnesCount16(q.up[i])
		targets[key] |= 1 << i
	}
	for i := range n {
		choices[i] = targets[16*bits.OnesCount16(p.down[i])+bits.OnesCount16(p.up[i])]
		if choices[i] == 0 {
			return false
		}
	}
	var search func(int, uint16) bool
	search = func(i int, used uint16) bool {
		if i == n {
			return true
		}
		var past uint16
		for r := p.down[i]; r != 0; r &= r - 1 {
			past |= image[bits.TrailingZeros16(r)]
		}
		for v := choices[i] &^ used; v != 0; v &= v - 1 {
			if q.down[bits.TrailingZeros16(v)] == past {
				image[i] = v & -v
				if search(i+1, used|image[i]) {
					return true
				}
			}
		}
		return false
	}
	return search(0, 0)
}

type nineProjector struct {
	base      *exactCards
	compress  [256][256]uint8
	inside    []projectStep
	eight     []projectStep
	nine      []uint16
	words     [1 << 16]uint32
	matrixIDs [1 << 16]uint16
}

func (w *nineProjector) setup(c *exactCards, n int) {
	w.base = c
	for mask := range 256 {
		for value := range 256 {
			var v uint8
			for r := mask; r != 0; r &= r - 1 {
				j := bits.TrailingZeros(uint(r))
				v |= uint8((value>>j)&1) << bits.OnesCount(uint(mask&((1<<j)-1)))
			}
			w.compress[mask][value] = v
		}
	}
	for s := 1; s < 1<<n; s++ {
		k := bits.OnesCount(uint(s))
		if k == 9 {
			w.nine = append(w.nine, uint16(s))
		}
		top := bits.Len(uint(s)) - 1
		if k > 8 || k+n-1-top < 8 {
			continue
		}
		parent := s &^ (1 << top)
		step := projectStep{uint16(parent), uint16(s), uint8(top), uint8((k - 1) * (k - 2) / 2),
			uint8(parent), uint8(parent >> 8), uint8(bits.OnesCount8(uint8(parent)))}
		if k == 8 {
			w.eight = append(w.eight, step)
		} else {
			w.inside = append(w.inside, step)
		}
	}
}

func (w *nineProjector) fillEight(p *wideOrder) uint64 {
	for _, s := range w.inside {
		row := p.down[s.vertex]
		v := w.compress[s.low][uint8(row)] | w.compress[s.high][row>>8]<<s.lowCount
		w.words[s.subset] = w.words[s.parent] | uint32(v)<<s.shift
	}
	var sum uint64
	for _, s := range w.eight {
		row := p.down[s.vertex]
		v := w.compress[s.low][uint8(row)] | w.compress[s.high][row>>8]<<s.lowCount
		id := w.base.index[w.words[s.parent]|uint32(v)<<s.shift]
		if id == 0 {
			panic("missing eight-card")
		}
		w.matrixIDs[s.subset] = id
		sum += w.base.classes[id]
	}
	return sum
}

// A nine-card is uniquely recognized by its nine eight-card deletions:
// its five-deck is determined by these and reconstructs all nine-point orders.
type nineLabel [9]uint16

func (w *nineProjector) nineDeck() []nineLabel {
	out := make([]nineLabel, len(w.nine))
	for i, s := range w.nine {
		j := 0
		for r := s; r != 0; r &= r - 1 {
			out[i][j] = w.matrixIDs[s&^(r&-r)]
			j++
		}
		slices.Sort(out[i][:])
	}
	slices.SortFunc(out, func(a, b nineLabel) int { return slices.Compare(a[:], b[:]) })
	return out
}

func (w *nineProjector) equal(p, q *wideOrder) (bool, bool) {
	a := w.fillEight(p)
	if a != w.fillEight(q) {
		return false, false
	}
	rightEight := make([]uint16, len(w.eight))
	for i, step := range w.eight {
		rightEight[i] = w.matrixIDs[step.subset]
	}
	w.fillEight(p)
	leftEight := make([]uint16, len(w.eight))
	for i, step := range w.eight {
		leftEight[i] = w.matrixIDs[step.subset]
	}
	slices.Sort(leftEight)
	slices.Sort(rightEight)
	if !slices.Equal(leftEight, rightEight) {
		return false, false
	}
	leftNine := w.nineDeck()
	w.fillEight(q)
	return true, slices.Equal(leftNine, w.nineDeck())
}

func wideWitness(rows [6]uint16, upper int) (p wideOrder) {
	for j := range upper {
		var d uint16
		for i, r := range rows {
			d |= ((r >> j) & 1) << i
		}
		p.add(6+j, d)
	}
	return
}

func dualTopological(p *wideOrder, n int) (q wideOrder) {
	for i := range n {
		var down uint16
		for r := p.up[i]; r != 0; r &= r - 1 {
			down |= 1 << (n - 1 - bits.TrailingZeros16(r))
		}
		q.add(n-1-i, down)
	}
	return
}

func insertExtension(p *wideOrder, lower, upper uint16) (q wideOrder) {
	place := bits.Len16(lower)
	lowBits := uint16(1<<place) - 1
	shift := func(v uint16) uint16 { return v&lowBits | (v&^lowBits)<<1 }
	q.add(place, shift(lower))
	for old := range 14 {
		i := old
		if old >= place {
			i++
		}
		d := shift(p.down[old])
		if upper&(1<<old) != 0 {
			d |= 1 << place
		}
		q.add(i, d)
	}
	return
}

// Every extension is a predecessor ideal D and a successor filter U
// with x<y for each x in D, y in U. The two may be empty independently.
func TestNineExtensions(t *testing.T) {
	protectProcess(*nineThreads, 4)
	base := pilotCatalogue()
	proj := nineProjector{}
	proj.setup(base, 15)
	var source []wideOrder
	for _, rows := range [][6]uint16{
		{240, 204, 163, 30, 73, 19}, {240, 204, 163, 30, 81, 11},
		{248, 230, 209, 135, 60, 43}, {248, 230, 209, 141, 58, 39},
	} {
		p := wideWitness(rows, 8)
		source = append(source, p, dualTopological(&p, 14))
	}
	groups := make(map[uint64][]wideOrder)
	var raw, types, multi, typesMulti, eight, nine, qualifying, allKept int
	var counts [8]int
	for sourceIndex, p := range source {
		var ideal, filter [1 << 14]bool
		ideals := 0
		for mask := 0; mask < 1<<14; mask++ {
			d := uint16(mask)
			past, future := true, true
			for r := d; r != 0; r &= r - 1 {
				i := bits.TrailingZeros16(r)
				past = past && p.down[i]&^d == 0
				future = future && p.up[i]&^d == 0
			}
			ideal[mask] = past
			filter[mask] = future
			if past {
				ideals++
			}
		}
		both := 0
		for mask, legal := range ideal {
			if !legal {
				continue
			}
			d := uint16(mask)
			above := uint16((1 << 14) - 1)
			for r := d; r != 0; r &= r - 1 {
				above &= p.up[bits.TrailingZeros16(r)]
			}
			if d != 0 {
				// Every nonempty common future of a nonempty D in a
				// height-two input consists only of maximal vertices.
				both += (1 << bits.OnesCount16(above)) - 1
			}
			for u := above; ; u = (u - 1) & above {
				if filter[u] {
					raw++
					counts[sourceIndex]++
					q := insertExtension(&p, d, u)
					middle := 0
					for i := range 15 {
						if q.down[i] != 0 && q.up[i] != 0 {
							middle++
						}
						for r := q.down[i]; r != 0; r &= r - 1 {
							j := bits.TrailingZeros16(r)
							if j >= i || q.down[j]&^q.down[i] != 0 {
								t.Fatal("extension transitivity or topological order")
							}
						}
					}
					if middle >= 2 {
						multi++
					}
					hash := proj.fillEight(&q)
					reps := groups[hash]
					duplicate := false
					for j := range reps {
						if wideIso(&q, &reps[j], 15) {
							duplicate = true
							break
						}
					}
					if !duplicate {
						types++
						if middle >= 2 {
							typesMulti++
						}
						for j := range reps {
							allKept++
							eq8, eq9 := proj.equal(&q, &reps[j])
							if eq8 {
								eight++
							}
							if eq9 {
								nine++
								r := wideOrder{down: reps[j].up, up: reps[j].down}
								if wideGlobals(&q, 15) == wideGlobals(&reps[j], 15) && !wideIso(&q, &r, 15) {
									qualifying++
								}
							}
						}
						groups[hash] = append(reps, q)
					}
				}
				if u == 0 {
					break
				}
			}
		}
		if counts[sourceIndex] != 2*ideals-1+both {
			t.Fatal("extension count differs from height-two formula")
		}
		fmt.Printf("EXTENSION source=%d ideals=%d both=%d all=%d\n", sourceIndex, ideals, both, counts[sourceIndex])
	}
	for i := 0; i < len(counts); i += 2 {
		if counts[i] != counts[i+1] {
			t.Fatal("dual extension totals differ")
		}
	}
	fmt.Printf("EXTENSION all=%d multiMiddle=%d types=%d typesMultiMiddle=%d candidatePairs=%d eight=%d nine=%d qualifying=%d peakMiB=%d\n", raw, multi, types, typesMulti, allKept, eight, nine, qualifying, memNow().peakPagefile>>20)
	if qualifying > 0 {
		t.Error("extension collision needs witness review")
	}
}

func pilotCatalogue() *exactCards {
	seedLen, seeds = 9, nil
	g := shardGen{}
	g.makeSeeds(0, 1, 0, 0, 0)
	base := &exactCards{}
	base.makeIndex(13, 8)
	return base
}

func TestNineControls(t *testing.T) {
	protectProcess(*nineThreads, 4)
	began := time.Now()
	base := pilotCatalogue()
	cardTypes := make(map[nineLabel]struct{})
	for _, s := range seeds {
		var signature nineLabel
		for omitted := range 9 {
			var word uint32
			j := 0
			for x := range 9 {
				if x == omitted {
					continue
				}
				mask := uint16(1<<omitted) - 1
				row := (s.p.down[x] & mask) | ((s.p.down[x] >> 1) &^ mask)
				word |= uint32(row) << (j * (j - 1) / 2)
				j++
			}
			id := base.index[word]
			if id == 0 {
				t.Fatal("missing eight-card in complete nine-point catalogue")
			}
			signature[omitted] = id
		}
		slices.Sort(signature[:])
		cardTypes[signature] = struct{}{}
	}
	if len(cardTypes) != 183231 {
		t.Fatal("nine-deletion catalogue mismatch", len(cardTypes))
	}
	t.Logf("all %d nine-point types independently distinguished by their eight-deletions", len(cardTypes))
	initWeights(9)
	for _, tc := range []struct {
		q, upper int
		a, b     [6]uint16
	}{
		{8, 8, [6]uint16{240, 204, 163, 30, 73, 19}, [6]uint16{240, 204, 163, 30, 81, 11}},
		{9, 10, [6]uint16{960, 816, 652, 330, 166, 43}, [6]uint16{960, 816, 652, 330, 178, 43}},
	} {
		w := nineProjector{}
		w.setup(base, 6+tc.upper)
		p, q := wideWitness(tc.a, tc.upper), wideWitness(tc.b, tc.upper)
		eight, nine := w.equal(&p, &q)
		if !eight || nine != (tc.q == 9) || wideIso(&p, &q, 6+tc.upper) {
			t.Fatal("connected witness control", tc.q, eight, nine)
		}
		if tc.q == 9 {
			key := func(p *wideOrder) uint64 {
				w := pilotJob{}
				var score uint64
				for i := range 6 + tc.upper {
					d := p.down[i]
					a := bits.OnesCount16(d)
					v, _ := w.terms(i, d, a)
					score += v
					w.downSize[i] = uint8(a)
					w.p.add(i, d)
				}
				return score
			}
			if key(&p) != key(&q) || wideMoment(&p, 16) != wideMoment(&q, 16) || wideStar(&p, 16) != wideStar(&q, 16) || wideFlag(&p, 16) != wideFlag(&q, 16) {
				t.Fatal("a preliminary filter split the true nine-deck witness")
			}
		}
		for _, width := range []int{tc.upper, 9} {
			if width == 9 && tc.q != 9 {
				continue
			}
			bench := &w
			if width != tc.upper {
				bench = &nineProjector{}
				bench.setup(base, 6+width)
			}
			example := wideWitness(tc.a, width)
			stamp := time.Now()
			for range 1200 {
				bench.fillEight(&example)
			}
			eightTime := time.Since(stamp) / 1200
			stamp = time.Now()
			for range 60 {
				bench.nineDeck()
			}
			t.Logf("m=%d eight=%d nine=%d eightProjection=%v exactNine=%v", 6+width,
				len(bench.eight), len(bench.nine), eightTime, time.Since(stamp)/60)
		}
	}
	t.Logf("controls passed, setup and tests %v peakMiB=%d", time.Since(began), memNow().peakPagefile>>20)
}

type pilotRecord struct {
	key, body uint64
	seed      uint32
	flags     uint16
}

type pilotStats struct {
	comparableMiddle, incomparableMiddle                                                              uint64
	raw, kept, types, restored, candidates, moment, block, star, flag, eight, nine, easy, small, hits uint64
	heightTwo, oneMiddle, ordinal, tall, twoChain, orientedPrefixes                                   uint64
}

func (a *pilotStats) add(b pilotStats) {
	a.raw += b.raw
	a.kept += b.kept
	a.types += b.types
	a.restored += b.restored
	a.candidates += b.candidates
	a.moment += b.moment
	a.block += b.block
	a.star += b.star
	a.flag += b.flag
	a.eight += b.eight
	a.nine += b.nine
	a.easy += b.easy
	a.small += b.small
	a.hits += b.hits
	a.heightTwo += b.heightTwo
	a.oneMiddle += b.oneMiddle
	a.ordinal += b.ordinal
	a.tall += b.tall
	a.twoChain += b.twoChain
	a.orientedPrefixes += b.orientedPrefixes
	a.comparableMiddle += b.comparableMiddle
	a.incomparableMiddle += b.incomparableMiddle
}

type wideProfiles struct {
	degree                [256]uint8
	interval, chain, anti [17]uint16
}

func wideGlobals(p *wideOrder, n int) (out wideProfiles) {
	for i := range n {
		out.degree[16*bits.OnesCount16(p.down[i])+bits.OnesCount16(p.up[i])]++
		for r := p.down[i]; r != 0; r &= r - 1 {
			j := bits.TrailingZeros16(r)
			out.interval[bits.OnesCount16(p.down[i]&p.up[j])]++
		}
	}
	for subset := 0; subset < 1<<n; subset++ {
		chain, anti := true, true
		for r := uint16(subset); r != 0; r &= r - 1 {
			j := bits.TrailingZeros16(r)
			neighbors := p.down[j] | p.up[j]
			rest := r & (r - 1)
			chain = chain && rest&^neighbors == 0
			anti = anti && rest&neighbors == 0
			if !chain && !anti {
				break
			}
		}
		i := bits.OnesCount(uint(subset))
		if chain {
			out.chain[i]++
		}
		if anti {
			out.anti[i]++
		}
	}
	return
}

type pilotJob struct {
	n, length  int
	prefix     uint64
	p          wideOrder
	downSize   [16]uint8
	ideals     [1 << 13]uint16
	rows       []pilotRecord
	stats      pilotStats
	projector  *nineProjector
	overflow   bool
	hashBits   int
	hashPart   uint64
	sweep      bool
	nextShapes bool
	stop       *atomic.Bool
	seedIDs    []int
	witnesses  [][2][16]uint16
}

func (w *pilotJob) idealsAfter(i, count int, d uint16) int {
	end := count
	for _, x := range w.ideals[:count] {
		if d&^x == 0 {
			w.ideals[end] = x | (1 << i)
			end++
		}
	}
	return end
}

func (w *pilotJob) terms(i int, d uint16, a int) (uint64, int) {
	score := degreeTerm[a][0]
	skew := a * (a - 1) / 2
	for j := range i {
		b := int(w.downSize[j])
		if d&(1<<j) != 0 {
			f := bits.OnesCount16(w.p.up[j])
			skew -= f
			score += degreeTerm[b][f+1] - degreeTerm[b][f] + weightCmp[b][a][bits.OnesCount16(w.p.up[j]&d)]
		} else {
			score += weightInc[b][a][bits.OnesCount16(w.p.down[j]&d)]
		}
	}
	return score, skew
}

func (w *pilotJob) visit(i, count, mins, skew int, maxes, twins uint16, key, body uint64, seed uint32) {
	if w.stop != nil && w.stop.Load() {
		return
	}
	if w.sweep && mins > bits.OnesCount16(maxes)+w.n-i {
		w.stats.orientedPrefixes++
		return
	}
	old := int(w.downSize[i-1])
	want := -1
	if i < w.length {
		want = int((w.prefix >> (4 * i)) & 15)
	}
	var components [16]uint16
	componentCount := 0
	allSmall := i+1 == w.n
	if allSmall {
		for rest := uint16(1<<i) - 1; rest != 0; {
			seen := rest & -rest
			todo := seen
			for todo != 0 {
				j := bits.TrailingZeros16(todo)
				todo &= todo - 1
				fresh := (w.p.down[j] | w.p.up[j]) &^ seen
				seen |= fresh
				todo |= fresh
			}
			if bits.OnesCount16(seen) > 9 {
				allSmall = false
				break
			}
			components[componentCount] = seen
			componentCount++
			rest &^= seen
		}
	}
	for _, d := range w.ideals[:count] {
		a := bits.OnesCount16(d)
		if a < old || (a == old && d < w.p.down[i-1]) || (want >= 0 && a != want) || d&twins&^(d<<1) != 0 {
			continue
		}
		m := mins
		if d == 0 {
			m++
		}
		u := (maxes &^ d) | (1 << i)
		code := body | uint64(d)<<(i*(i-1)/2-36)
		if i+1 == w.n {
			w.stats.raw++
			hi := bits.OnesCount16(u)
			if m > hi {
				continue
			}
			delta, ds := w.terms(i, d, a)
			if m == hi && skew+ds < 0 {
				continue
			}
			label := mix(key + delta)
			if w.hashBits > 0 && label>>(64-w.hashBits) != w.hashPart {
				continue
			}
			flags := uint16(0)
			if m < hi || skew+ds > 0 {
				flags = 1
			}
			if m == 1 || hi == 1 {
				flags |= 2
			} else {
				for x := range i {
					if w.p.down[x] == 0 && w.p.up[x] == 0 && d&(1<<x) == 0 {
						flags |= 2
						break
					}
				}
				if d == 0 {
					flags |= 2
				}
			}
			if allSmall && flags&2 == 0 {
				var joined uint16
				for _, component := range components[:componentCount] {
					if component&d != 0 {
						joined |= component
					}
				}
				if bits.OnesCount16(joined) < 9 {
					flags |= 4
				}
			}
			if w.sweep && flags&6 == 0 {
				middle := 0
				for x := 0; x < i && middle < 2; x++ {
					if w.p.down[x] != 0 && (w.p.up[x] != 0 || d&(1<<x) != 0) {
						middle++
					}
				}
				if middle == 0 {
					flags |= 8
				} else if middle == 1 {
					flags |= 16
				}
			}
			if w.sweep && flags&30 == 0 {
				all := d
				for r := i; r > 0; r-- {
					mask := uint16(1<<r) - 1
					if all&mask == mask {
						flags |= 32
						break
					}
					all &= w.p.down[r-1]
				}
			}
			if w.sweep && flags&62 == 0 && a >= 9 {
				var rank [16]uint8
				for x := 0; x <= i; x++ {
					past := w.p.down[x]
					if x == i {
						past = d
					}
					var h uint8
					for r := past; r != 0; r &= r - 1 {
						h = max(h, rank[bits.TrailingZeros16(r)])
					}
					rank[x] = h + 1
					if rank[x] >= 10 {
						flags |= 64
						break
					}
				}
			}
			if w.sweep && flags&126 == 0 {
				possible := false
				for x := 0; x < i && !possible; x++ {
					if w.p.down[x] != 0 {
						continue
					}
					up := w.p.up[x]
					if d&(1<<x) != 0 {
						up |= 1 << i
					}
					if bits.OnesCount16(up) != 1 {
						continue
					}
					y := bits.TrailingZeros16(up)
					dy := w.p.down[y]
					if y == i {
						dy = d
					}
					possible = bits.OnesCount16(dy) == 1
				}
				if possible {
					var colors [256]bool
					nc := 0
					for x := 0; x <= i && nc <= 9; x++ {
						b := int(w.downSize[x])
						f := bits.OnesCount16(w.p.up[x])
						if x == i {
							b, f = a, 0
						} else if d&(1<<x) != 0 {
							f++
						}
						ix := 16*b + f
						if !colors[ix] {
							colors[ix] = true
							nc++
						}
					}
					if nc <= 9 {
						flags |= 128
					}
				}
			}
			if w.nextShapes && flags&254 == 0 {
				var middle, minimal uint16
				for x := 0; x < i; x++ {
					if w.p.down[x] == 0 {
						minimal |= 1 << x
					} else if w.p.up[x] != 0 || d&(1<<x) != 0 {
						middle |= 1 << x
					}
				}
				if d == 0 {
					minimal |= 1 << i
				}
				if bits.OnesCount16(middle) == 2 {
					x := bits.TrailingZeros16(middle)
					y := bits.Len16(middle) - 1
					if w.p.down[y]&(1<<x) != 0 {
						flags |= 256
					} else {
						below := w.p.down[x] | w.p.down[y]
						above := w.p.up[x] | w.p.up[y]
						if d&middle != 0 {
							above |= 1 << i
						}
						if m <= 2 || hi <= 2 || (m == 3 && minimal&^below == 0) || (hi == 3 && u&^above == 0) {
							flags |= 512
						}
					}
				}
			}
			w.stats.kept++
			if len(w.rows) == cap(w.rows) {
				w.overflow = true
				return
			}
			w.rows = append(w.rows, pilotRecord{label, code, seed, flags})
			continue
		}
		delta, ds := w.terms(i, d, a)
		tw := nextTwin(i, twins, w.p.down[i-1], d)
		w.p.add(i, d)
		w.downSize[i] = uint8(a)
		w.visit(i+1, w.idealsAfter(i, count, d), m, skew+ds, u, tw, key+delta, code, seed)
		w.p.remove(i, d)
		if w.overflow {
			return
		}
	}
}

func (w *pilotJob) generate() {
	root := w.prefix & ((1 << 36) - 1)
	fromSeed := func(id int) {
		s := seeds[id]
		w.p = wideOrder{}
		count, mins, skew := 1, 0, 0
		var mx, tw uint16
		var key uint64
		for i := range 9 {
			d := s.p.down[i]
			a := bits.OnesCount16(d)
			delta, ds := w.terms(i, d, a)
			key += delta
			skew += ds
			var prev uint16
			if i > 0 {
				prev = w.p.down[i-1]
			}
			tw = nextTwin(i, tw, prev, d)
			count = w.idealsAfter(i, count, d)
			if d == 0 {
				mins++
			}
			mx = (mx &^ d) | (1 << i)
			w.p.add(i, d)
			w.downSize[i] = uint8(a)
		}
		w.visit(9, count, mins, skew, mx, tw, key, 0, uint32(id))
	}
	if w.seedIDs != nil {
		for _, id := range w.seedIDs {
			fromSeed(id)
			if w.overflow || (w.stop != nil && w.stop.Load()) {
				return
			}
		}
		return
	}
	for id, s := range seeds {
		if s.degree == root {
			fromSeed(id)
			if w.overflow {
				return
			}
		}
	}
}

func (w *pilotJob) decode(r pilotRecord) (p wideOrder) {
	s := seeds[r.seed]
	for i := range 9 {
		p.add(i, s.p.down[i])
	}
	for i := 9; i < w.n; i++ {
		p.add(i, uint16(r.body>>(i*(i-1)/2-36))&((1<<i)-1))
	}
	return
}

type wideKeys struct{ moment, block uint64 }

func wideMoment(p *wideOrder, n int) (out wideKeys) {
	var degrees, lo, hi [16]uint64
	var seen [256]bool
	colors := 0
	for i := range n {
		a, b := uint64(bits.OnesCount16(p.down[i])), uint64(bits.OnesCount16(p.up[i]))
		degrees[i] = 16*a + b
		if !seen[degrees[i]] {
			seen[degrees[i]] = true
			colors++
		}
		lo[i] = 0x323c0b31cb48d65d*a + 0xa148402417b9f135*b
		hi[i] = 0x2fab6d33bbb11001*a + 0x4535fd3bc13749b9*b
	}
	for i := range n {
		for j := 0; j < i; j++ {
			var z uint64
			if p.down[i]&(1<<j) != 0 {
				z = 0x2ac66067d5866c59 + lo[j] + hi[i] + 0x9205137844e46819*uint64(bits.OnesCount16(p.down[i]&p.up[j]))
				if colors <= 9 {
					out.block += mix(1 + 256*degrees[j] + degrees[i])
				}
			} else {
				z = 0x9cd2fbdf6c2c8d33 + lo[i] + lo[j] + 0x451d49ad74e93a29*uint64(bits.OnesCount16(p.down[i]&p.down[j])) + 0xe0004159cb73b375*uint64(bits.OnesCount16(p.up[i]&p.up[j]))
			}
			t := z * z
			out.moment += t * t * t * z
		}
	}
	return
}

func wideStar(p *wideOrder, n int) uint64 {
	var mark [16]uint64
	for i := range n {
		mark[i] = 853*uint64(bits.OnesCount16(p.down[i])) + 443*uint64(bits.OnesCount16(p.up[i]))
	}
	var sum uint64
	for x := range n {
		for side, arms := range [2]uint16{p.down[x], p.up[x]} {
			for a := arms; a != 0; a &= a - 1 {
				y := bits.TrailingZeros16(a)
				for b := a & (a - 1); b != 0; b &= b - 1 {
					z := bits.TrailingZeros16(b)
					v := 263 + 6337*uint64(side) + 37*mark[x] + mark[y] + mark[z] + 761*uint64(bits.OnesCount16(p.down[y]&p.down[z])) + 859*uint64(bits.OnesCount16(p.up[y]&p.up[z]))
					t := v * v
					sum += t * t * t
				}
			}
		}
	}
	return sum
}

// Each rooted neighbor-degree term needs at most two extra vertices.
// Four terms on a single root need at most nine. With two marked roots,
// three terms and one ordinary degree also have support at most nine.
func wideFlag(p *wideOrder, n int) uint64 {
	var mark, near [16]uint64
	for i := range n {
		mark[i] = 379*uint64(bits.OnesCount16(p.down[i])) + 1129*uint64(bits.OnesCount16(p.up[i]))
	}
	sumMark := func(mask uint16) uint64 {
		var s uint64
		for r := mask; r != 0; r &= r - 1 {
			s += mark[bits.TrailingZeros16(r)]
		}
		return s
	}
	var score uint64
	for i := range n {
		near[i] = 37*mark[i] + 19*sumMark(p.down[i]) + 73*sumMark(p.up[i])
		t := near[i] * near[i]
		score += t * t
	}
	for i := range n {
		for j := 0; j < i; j++ {
			z := 127 + near[i] + near[j] + 331*sumMark(p.down[i]&p.down[j]) + 571*sumMark(p.up[i]&p.up[j])
			t := 61 + mark[i] + mark[j]
			if p.down[i]&(1<<j) != 0 {
				z += 109*near[i] + 1031*sumMark(p.down[i]&p.up[j])
				t += 19 * mark[j]
			}
			score += z * z * z * t
		}
	}
	return score
}

func (w *pilotJob) analyze() {
	slices.SortFunc(w.rows, func(a, b pilotRecord) int {
		if a.key < b.key {
			return -1
		}
		if a.key > b.key {
			return 1
		}
		return 0
	})
	for start, end := 0, 0; start < len(w.rows); start = end {
		if w.stop != nil && w.stop.Load() {
			return
		}
		end = start + 1
		for end < len(w.rows) && w.rows[end].key == w.rows[start].key {
			end++
		}
		var local [8]wideOrder
		var cached [8]wideKeys
		reps, keys := local[:0], cached[:0]
		for _, r := range w.rows[start:end] {
			var p wideOrder
			if end > start+1 {
				p = w.decode(r)
				duplicate := false
				for j := range reps {
					if wideIso(&p, &reps[j], w.n) {
						duplicate = true
						break
					}
				}
				if duplicate {
					continue
				}
			}
			extra := uint64(r.flags & 1)
			w.stats.types += 1 + extra
			w.stats.restored += extra
			if r.flags&2 != 0 {
				w.stats.easy += 1 + extra
			}
			if r.flags&4 != 0 {
				w.stats.small += 1 + extra
			}
			if r.flags&8 != 0 {
				w.stats.heightTwo += 1 + extra
			}
			if r.flags&16 != 0 {
				w.stats.oneMiddle += 1 + extra
			}
			if r.flags&32 != 0 {
				w.stats.ordinal += 1 + extra
			}
			if r.flags&64 != 0 {
				w.stats.tall += 1 + extra
			}
			if r.flags&128 != 0 {
				w.stats.twoChain += 1 + extra
			}
			if r.flags&256 != 0 {
				w.stats.comparableMiddle += 1 + extra
			}
			if r.flags&512 != 0 {
				w.stats.incomparableMiddle += 1 + extra
			}
			if end == start+1 {
				continue
			}
			if len(reps) == 1 {
				keys[0] = wideMoment(&reps[0], w.n)
			}
			var key wideKeys
			if len(reps) > 0 {
				key = wideMoment(&p, w.n)
			}
			for j, q := range reps {
				w.stats.candidates++
				if r.flags&^uint16(1) != 0 {
					continue
				}
				if key.moment != keys[j].moment {
					continue
				}
				w.stats.moment++
				if key.block != keys[j].block {
					continue
				}
				w.stats.block++
				if wideStar(&p, w.n) != wideStar(&q, w.n) {
					continue
				}
				w.stats.star++
				if wideFlag(&p, w.n) != wideFlag(&q, w.n) {
					continue
				}
				w.stats.flag++
				eight, nine := w.projector.equal(&p, &q)
				if eight {
					w.stats.eight++
				}
				if nine {
					w.stats.nine++
					reverse := wideOrder{down: q.up, up: q.down}
					if wideGlobals(&p, w.n) == wideGlobals(&q, w.n) && !wideIso(&p, &reverse, w.n) {
						w.stats.hits++
						w.witnesses = append(w.witnesses, [2][16]uint16{p.down, q.down})
						fmt.Printf("NINE-COLLISION n=%d %v %v\n", w.n, p.down[:w.n], q.down[:w.n])
					}
				}
			}
			reps = append(reps, p)
			keys = append(keys, key)
		}
	}
}

// On a large job subdivide only by a future sorted degree or by bits
// of the full primary key. Equal qualifying pairs remain together.
func (w *pilotJob) solve() (pilotStats, time.Duration) {
	w.rows = w.rows[:0]
	w.overflow = false
	w.stats = pilotStats{}
	begin := time.Now()
	w.generate()
	gen := time.Since(begin)
	if w.stop != nil && w.stop.Load() {
		return pilotStats{}, gen
	}
	if !w.overflow {
		w.analyze()
		if w.hashBits > 0 && w.hashPart != 0 {
			w.stats.raw = 0
		}
		return w.stats, gen
	}
	var out pilotStats
	if w.length < w.n {
		depth, prefix := w.length, w.prefix
		low := int((prefix >> (4 * (depth - 1))) & 15)
		for d := low; d <= depth; d++ {
			if w.stop != nil && w.stop.Load() {
				return pilotStats{}, gen
			}
			w.length, w.prefix = depth+1, prefix|uint64(d)<<(4*depth)
			s, t := w.solve()
			out.add(s)
			gen += t
		}
		w.length, w.prefix = depth, prefix
	} else {
		bits, group := w.hashBits, w.hashPart
		if bits >= 63 {
			panic("an identical key exceeded the record budget")
		}
		for b := range 2 {
			if w.stop != nil && w.stop.Load() {
				return pilotStats{}, gen
			}
			w.hashBits, w.hashPart = bits+1, 2*group+uint64(b)
			s, t := w.solve()
			out.add(s)
			gen += t
		}
		w.hashBits, w.hashPart = bits, group
	}
	return out, gen
}

func TestNinePilot(t *testing.T) {
	if *nineSize < 13 || *nineSize > 14 || *nineJobs == "" {
		t.Fatal("explicit size and pilot job file required")
	}
	protectProcess(*nineThreads, 6)
	base := pilotCatalogue()
	initWeights(9)
	if *nineWorkers < 1 || *nineWorkers > *nineThreads || uint64(*nineRows)*24*uint64(*nineWorkers) > uint64(3)<<30 {
		t.Fatal("pilot worker limits")
	}
	f, err := os.Open(*nineJobs)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	scan := bufio.NewScanner(f)
	var jobs []string
	for scan.Scan() {
		line := strings.TrimSpace(scan.Text())
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		if *nineSize == 13 && len(line) == 14 {
			continue
		}
		if len(line) < 9 || len(line) > *nineSize {
			t.Fatal("bad prefix", line)
		}
		last := 0
		for j, x := range line {
			d := strings.IndexRune("0123456789abcdef", x)
			if d < last || d > j {
				t.Fatal("invalid degree sequence", line)
			}
			last = d
		}
		jobs = append(jobs, line)
	}
	if err := scan.Err(); err != nil {
		t.Fatal(err)
	}
	queue := make(chan string, len(jobs))
	// Larger fixed-profile cases occur last in the file. Start them
	// first so the parallel measurement includes a smaller tail.
	for i := len(jobs) - 1; i >= 0; i-- {
		queue <- jobs[i]
	}
	close(queue)
	var running, ready sync.WaitGroup
	start := make(chan struct{})
	for range *nineWorkers {
		running.Add(1)
		ready.Add(1)
		go func() {
			defer running.Done()
			proj := nineProjector{}
			proj.setup(base, *nineSize)
			rows := make([]pilotRecord, 0, *nineRows)
			ready.Done()
			<-start
			for line := range queue {
				w := pilotJob{n: *nineSize, length: len(line), rows: rows[:0], projector: &proj, sweep: *nineStructural}
				for j, x := range line {
					w.prefix |= uint64(strings.IndexRune("0123456789abcdef", x)) << (4 * j)
				}
				began := time.Now()
				a, enumerated := w.solve()
				fmt.Printf("PILOT n=%d degree=%s raw=%d kept=%d types=%d restored=%d removable=%d smallComponents=%d candidates=%d moment=%d block=%d star=%d flag=%d eight=%d nine=%d hits=%d generate=%.4f seconds=%.4f peakMiB=%d\n", w.n, line, a.raw, a.kept, a.types, a.restored, a.easy, a.small, a.candidates, a.moment, a.block, a.star, a.flag, a.eight, a.nine, a.hits, enumerated.Seconds(), time.Since(began).Seconds(), memNow().peakPagefile>>20)
				if *nineStructural {
					fmt.Printf("STRUCTURAL degree=%s types=%d removable=%d small=%d heightTwo=%d oneMiddle=%d ordinal=%d tall=%d twoChain=%d nine=%d\n", line, a.types, a.easy, a.small, a.heightTwo, a.oneMiddle, a.ordinal, a.tall, a.twoChain, a.nine)
				}
			}
		}()
	}
	ready.Wait()
	began := time.Now()
	close(start)
	running.Wait()
	fmt.Printf("BATCH workers=%d jobs=%d seconds=%.4f peakMiB=%d\n", *nineWorkers, len(jobs), time.Since(began).Seconds(), memNow().peakPagefile>>20)
}
