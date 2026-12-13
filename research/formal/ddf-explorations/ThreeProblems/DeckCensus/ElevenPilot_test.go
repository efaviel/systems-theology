package main

import (
	"fmt"
	"math/bits"
	"math/rand"
	"slices"
	"testing"
	"time"
)

type tenLookup struct{ byRare [][]int32 }

// Assign each ten-core to a least frequent one of its nine-card types.
// Only the posting lists for a target's present types can contain a
// compatible core. The final subset test is exact.
func makeTenLookup(f *fewState, idx *tenIndex) tenLookup {
	lookup := tenLookup{make([][]int32, len(f.nine.data)+1)}
	for j, c := range f.level[10].data {
		s := f.sets[c.anchor]
		rare := s[0]
		for _, v := range s {
			if v == 0 {
				break
			}
			if len(idx.postings[v]) < len(idx.postings[rare]) {
				rare = v
			}
		}
		lookup.byRare[rare] = append(lookup.byRare[rare], int32(j))
	}
	return lookup
}

func elevenPilotOrder(rng *rand.Rand, kind int) (p wideOrder) {
	prob := []int{10, 17, 24, 31, 38}[rng.Intn(5)]
	for j := range 11 {
		var d uint16
		for i := range j {
			if kind == 1 && (j < 3 || i >= 3 && j < 7 || i >= 7) {
				continue
			}
			if rng.Intn(100) < prob {
				d |= 1<<i | p.down[i]
			}
		}
		p.add(j, d)
	}
	return
}

func supportIDs(p *wideOrder, n int, f *fewState, allowed []bool) []int {
	var ids []int
	for s := 0; s < 1<<n; s++ {
		if bits.OnesCount(uint(s)) != 9 || !twinFreeOn(p, uint16(s)) {
			continue
		}
		sub := inducedCore(p, uint16(s))
		j := f.nine.find(&sub, 9, coreFingerprint(&sub, 9))
		if j < 0 {
			panic("incomplete nine-core library")
		}
		if !allowed[j] {
			allowed[j] = true
			ids = append(ids, j)
		}
	}
	return ids
}

func TestElevenCost(t *testing.T) {
	protectQuotient()
	*fewCap = 10
	f := fewState{id: make(map[fewSet]int)}
	f.collectTen()
	index := buildTenIndex(&f)
	lookup := makeTenLookup(&f, &index)
	lower := 0
	for k := 1; k <= 9; k++ {
		for _, h := range twinCores(t, k) {
			w := widen(&h, k)
			lower += orbitCount(wideAut(&w, k), 11, k)
		}
	}
	for _, c := range f.level[10].data {
		var points uint16
		g := wideAut(&c.p, 10)
		for i := range 10 {
			v := uint8(i)
			for _, p := range g {
				v = min(v, p[i])
			}
			points |= 1 << v
		}
		lower += bits.OnesCount16(points)
	}
	fmt.Printf("eleven twin-free quotient count all=%d smallerQuotients=%d twinFree=%d\n", allCounts[11], lower, allCounts[11]-lower)
	rng := rand.New(rand.NewSource(20261207))
	allowed := make([]bool, len(f.nine.data))
	for kind := range 2 {
		start := time.Now()
		var support, ten, eleven, proposals []int
		unique := 0
		for len(support) < 64 {
			p := elevenPilotOrder(rng, kind)
			if goodDeletions(&p, 11) == 0 {
				continue
			}
			ids := supportIDs(&p, 11, &f, allowed)
			var levels [16]monoLevel
			for _, j := range ids {
				for _, q := range lookup.byRare[j+1] {
					c := &f.level[10].data[q]
					ok := true
					for _, v := range f.sets[c.anchor] {
						if v == 0 {
							break
						}
						if !allowed[v-1] {
							ok = false
							break
						}
					}
					if ok {
						levels[10].insert(&c.p, 10, 0)
					}
				}
			}
			all := 0
			for _, c := range levels[10].data {
				onePointExtensions(&c.p, 10, func(q *wideOrder) {
					all++
					if eligibleFixed(q, 11, &levels, &f.nine, allowed) {
						levels[11].insert(q, 11, 0)
					}
				})
			}
			at := levels[11].find(&p, 11, coreFingerprint(&p, 11))
			if at < 0 {
				t.Fatal("missing sample")
			}
			for _, j := range ids {
				allowed[j] = false
			}
			if len(levels[11].data) == 1 {
				unique++
			}
			support = append(support, len(ids))
			ten = append(ten, len(levels[10].data))
			eleven = append(eleven, len(levels[11].data))
			proposals = append(proposals, all)
		}
		stats := func(v []int) [3]int {
			v = slices.Clone(v)
			slices.Sort(v)
			return [3]int{v[0], v[len(v)/2], v[len(v)-1]}
		}
		fmt.Printf("eleven pilot kind=%d count=64 support_min_med_max=%v ten=%v eleven=%v extensions=%v uniqueEleven=%d seconds=%.4f peakMiB=%d\n",
			kind, stats(support), stats(ten), stats(eleven), stats(proposals), unique, time.Since(start).Seconds(), memNow().peakPagefile>>20)
	}
}
