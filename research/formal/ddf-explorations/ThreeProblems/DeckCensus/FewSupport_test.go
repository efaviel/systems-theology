package main

import (
	"flag"
	"fmt"
	"math/bits"
	"slices"
	"testing"
	"time"
)

var fewMax = flag.Int("fewMax", 10, "largest quotient in the bounded support search")
var fewCap = flag.Int("fewCap", 2, "maximum number of different twin-free nine-card types")
var fewWeights = flag.Bool("fewWeights", false, "compare multiplicities for supports of exactly the chosen size")
var supportStart = flag.Int("supportStart", 0, "first deterministic family of the requested support size")
var supportCount = flag.Int("supportCount", 0, "maximum number of weight families, zero means all")
var supportSymbolic = flag.Bool("supportSymbolic", true, "use full-rank unique-support multiplicity certificates")

// Values identify twin-free nine-orders in a shared exact catalog. Zero is
// an unused position. Storing the list in sorted order identifies sets.
type fewSet [10]int32

func (s *fewSet) add(v int) bool {
	if v == 0 {
		return true
	}
	for i := 0; i < *fewCap; i++ {
		if s[i] == int32(v) {
			return true
		}
		if s[i] == 0 {
			s[i] = int32(v)
			slices.Sort(s[:i+1])
			return true
		}
	}
	return false
}

func (s *fewSet) size() int {
	for i, v := range s {
		if v == 0 {
			return i
		}
	}
	return len(s)
}

type fewState struct {
	nine  monoLevel
	level [16]monoLevel
	sets  []fewSet
	id    map[fewSet]int
}

func (f *fewState) save(p *wideOrder, n int, s fewSet) {
	id, ok := f.id[s]
	if !ok {
		id = len(f.sets)
		f.sets = append(f.sets, s)
		f.id[s] = id
	}
	f.level[n].insert(p, n, id)
}

func (f *fewState) collectTen() (int, int, int, int) {
	tf, coarse, kept := 0, 0, 0
	words := streamCores(10, func(p *wideOrder) {
		good := goodDeletions(p, 10)
		if good == 0 {
			return
		}
		tf++
		var deg [10]uint64
		num := 0
		for a := good; a != 0; a &= a - 1 {
			k := degreeAfterDeleting(p, 10, bits.TrailingZeros16(a))
			if slices.Contains(deg[:num], k) {
				continue
			}
			if num == *fewCap {
				return
			}
			deg[num] = k
			num++
		}
		coarse++
		var s fewSet
		for a := good; a != 0; a &= a - 1 {
			q := inducedCore(p, 1023&^(a&-a))
			if !s.add(1 + f.nine.insert(&q, 9, -1)) {
				return
			}
		}
		kept++
		f.save(p, 10, s)
	})
	return words, tf, coarse, kept
}

func (f *fewState) candidate(p *wideOrder, n int, initial fewSet) (fewSet, bool) {
	if goodDeletions(p, n) == 0 {
		return initial, false
	}
	set := initial
	mask := uint16(1<<n) - 1
	for v := range n {
		q, k := twinQuotient(p, mask&^(1<<v))
		if k < 9 {
			continue
		}
		if k == 9 {
			if !set.add(1 + f.nine.insert(&q, 9, -1)) {
				return set, false
			}
		} else {
			idx := f.level[k].find(&q, k, coreFingerprint(&q, k))
			if idx < 0 {
				return set, false
			}
			from := f.sets[f.level[k].data[idx].anchor]
			for _, id := range from {
				if id == 0 {
					break
				}
				if !set.add(int(id)) {
					return set, false
				}
			}
		}
	}
	return set, true
}

func (f *fewState) report(n int, t0 time.Time, words, pass int) {
	families := make(map[int]bool)
	counts := make([]int, *fewCap+1)
	for _, core := range f.level[n].data {
		width := f.sets[core.anchor].size()
		counts[width]++
		if width == *fewCap {
			families[core.anchor] = true
		}
	}
	fmt.Printf("few n=%d candidates=%d passing=%d counts=%v maxFamilies=%d seconds=%.2f peakMiB=%d\n", n, words, pass, counts[1:], len(families), time.Since(t0).Seconds(), memNow().peakPagefile>>20)
}

func TestFewNine(t *testing.T) {
	if *fewMax < 10 || *fewMax > 15 || *fewCap < 2 || *fewCap > 10 || *supportStart < 0 || *supportCount < 0 {
		t.Fatal("choose 10 through 15 points and a support cap of 2 through 10")
	}
	protectQuotient()
	f := fewState{id: make(map[fewSet]int)}
	start := time.Now()
	words, tf, coarse, pass := f.collectTen()
	fmt.Printf("ten screen cap=%d twinFree=%d degreeKeysPass=%d\n", *fewCap, tf, coarse)
	f.report(10, start, words, pass)
	for n := 11; n <= *fewMax; n++ {
		count, kept := 0, 0
		for _, parent := range f.level[n-1].data {
			onePointExtensions(&parent.p, n-1, func(p *wideOrder) {
				count++
				if s, ok := f.candidate(p, n, f.sets[parent.anchor]); ok {
					kept++
					f.save(p, n, s)
				}
			})
		}
		f.report(n, start, count, kept)
	}
	if !*fewWeights {
		return
	}
	if *fewMax != 15 {
		t.Fatal("weight search requires all levels")
	}
	var total [2]monoWeightStats
	type member struct{ id, k, index int32 }
	var members []member
	for k := 10; k <= 15; k++ {
		for j := range f.level[k].data {
			c := &f.level[k].data[j]
			if f.sets[c.anchor].size() == *fewCap {
				members = append(members, member{int32(c.anchor), int32(k), int32(j)})
			}
		}
	}
	slices.SortFunc(members, func(a, b member) int { return int(a.id - b.id) })
	family, done := 0, 0
	for lo := 0; lo < len(members); {
		hi := lo + 1
		for hi < len(members) && members[hi].id == members[lo].id {
			hi++
		}
		fam := members[lo:hi]
		lo = hi
		family++
		if family <= *supportStart || (*supportCount > 0 && done >= *supportCount) {
			continue
		}
		done++
		groups := make([][]twinWord, len(fam))
		for j, m := range fam {
			groups[j] = wideAut(&f.level[m.k].data[m.index].p, int(m.k))
		}
		first := fam[0]
		symbolic := *supportSymbolic && len(fam) == 1 && len(groups[0]) == 1 &&
			uniqueProductRank(&f.level[first.k].data[first.index].p, int(first.k)) == int(first.k)
		for b := range 2 {
			n := 14 + b
			table := make(map[monoKey][]monoWeighted)
			for j, m := range fam {
				if int(m.k) <= n {
					monoAssignments(t, &f.level[m.k].data[m.index].p, int(m.k), n, groups[j], symbolic, table, &total[b])
				}
			}
		}
	}
	fmt.Printf("support weights cap=%d families=%d interval=[%d,%d) n=14 %+v n=15 %+v seconds=%.2f peakMiB=%d\n", *fewCap, family, *supportStart, *supportStart+done, total[0], total[1], time.Since(start).Seconds(), memNow().peakPagefile>>20)
}
