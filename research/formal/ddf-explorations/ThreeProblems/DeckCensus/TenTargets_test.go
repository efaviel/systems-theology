package main

import (
	"flag"
	"fmt"
	"math/bits"
	"testing"
	"time"
)

var tenExtend = flag.Bool("tenExtend", false, "complete all higher cores compatible with a ten-core target")
var tenWeights = flag.Bool("tenWeights", false, "compare weights on the selected ten-core target families")
var tenMinWidth = flag.Int("tenMinWidth", 7, "minimum target support width for the finite multiplicity check")
var tenFirst = flag.Int("tenFirst", 0, "first deterministic target family in the selected width range")
var tenCount = flag.Int("tenCount", 0, "maximum number of weight families, zero means all")

func containsSupport(big, small *fewSet) bool {
	j := 0
	for _, v := range small {
		if v == 0 {
			return true
		}
		for j < len(big) && big[j] != 0 && big[j] < v {
			j++
		}
		if j == len(big) || big[j] != v {
			return false
		}
		j++
	}
	return true
}

type tenIndex struct {
	postings                         [][]int32
	multiplicity, subCount, supCount []int32
}

func buildTenIndex(f *fewState) tenIndex {
	index := tenIndex{postings: make([][]int32, len(f.nine.data)+1), multiplicity: make([]int32, len(f.sets)),
		subCount: make([]int32, len(f.sets)), supCount: make([]int32, len(f.sets))}
	for _, core := range f.level[10].data {
		index.multiplicity[core.anchor]++
	}
	for id, s := range f.sets {
		for _, v := range s {
			if v == 0 {
				break
			}
			index.postings[v] = append(index.postings[v], int32(id))
		}
	}
	for id, s := range f.sets {
		seed := index.postings[s[0]]
		for _, v := range s {
			if v == 0 {
				break
			}
			if len(index.postings[v]) < len(seed) {
				seed = index.postings[v]
			}
		}
		for _, target := range seed {
			if containsSupport(&f.sets[target], &s) {
				index.supCount[id]++
				index.subCount[target] += index.multiplicity[id]
			}
		}
	}
	return index
}

func (idx *tenIndex) compatible(f *fewState, s *fewSet) bool {
	seed := idx.postings[s[0]]
	for _, v := range s {
		if v == 0 {
			break
		}
		if len(idx.postings[v]) < len(seed) {
			seed = idx.postings[v]
		}
	}
	for _, t := range seed {
		if containsSupport(&f.sets[t], s) {
			return true
		}
	}
	return false
}

func growTenTargets(f *fewState, idx *tenIndex, except *monoLevel, start time.Time) {
	for n := 11; n <= 15; n++ {
		eligible, total, pass := 0, 0, 0
		for _, parent := range f.level[n-1].data {
			id := parent.anchor
			if n == 11 && idx.subCount[id] == 1 && idx.supCount[id] == 1 &&
				except.find(&parent.p, 10, coreFingerprint(&parent.p, 10)) < 0 {
				continue
			}
			eligible++
			onePointExtensions(&parent.p, n-1, func(p *wideOrder) {
				total++
				if s, ok := f.candidate(p, n, f.sets[id]); ok && idx.compatible(f, &s) {
					pass++
					f.save(p, n, s)
				}
			})
		}
		fmt.Printf("ten extension n=%d roots=%d candidates=%d passing=%d types=%d seconds=%.2f peakMiB=%d\n",
			n, eligible, total, pass, len(f.level[n].data), time.Since(start).Seconds(), memNow().peakPagefile>>20)
	}
}

func universallyRecognizedTen(f *fewState, idx *tenIndex, targets int) int {
	blocked := make([]bool, targets)
	for _, node := range f.level[11].data {
		s := f.sets[node.anchor]
		seed := idx.postings[s[0]]
		for _, v := range s {
			if v == 0 {
				break
			}
			if len(idx.postings[v]) < len(seed) {
				seed = idx.postings[v]
			}
		}
		for _, j := range seed {
			if containsSupport(&f.sets[j], &s) {
				blocked[j] = true
			}
		}
	}
	found := 0
	for j := 0; j < targets; j++ {
		if f.sets[j].size() > 1 && idx.multiplicity[j] == 1 && !blocked[j] {
			found++
		}
	}
	return found
}

func checkTenWeights(t *testing.T, f *fewState, targets int, start time.Time) {
	if *tenFirst < 0 || *tenCount < 0 || *tenMinWidth < 2 || *tenMinWidth > 10 {
		t.Fatal("invalid weight interval")
	}
	type member struct{ k, index int }
	extra := make(map[int][]member)
	for k := 11; k <= 15; k++ {
		for j, c := range f.level[k].data {
			if c.anchor < targets {
				extra[c.anchor] = append(extra[c.anchor], member{k, j})
			}
		}
	}
	first := make([]int32, targets)
	for j, c := range f.level[10].data {
		if first[c.anchor] == 0 {
			first[c.anchor] = int32(j + 1)
		} else {
			extra[c.anchor] = append(extra[c.anchor], member{10, j})
		}
	}
	var totals [2]monoWeightStats
	family, done := 0, 0
	for id, head := range first {
		if f.sets[id].size() < *tenMinWidth {
			continue
		}
		family++
		if family <= *tenFirst || (*tenCount > 0 && done >= *tenCount) {
			continue
		}
		done++
		members := append([]member{{10, int(head - 1)}}, extra[id]...)
		groups := make([][]twinWord, len(members))
		for j, m := range members {
			groups[j] = wideAut(&f.level[m.k].data[m.index].p, m.k)
		}
		h := &f.level[10].data[head-1].p
		symbolic := len(members) == 1 && len(groups[0]) == 1 && uniqueProductRank(h, 10) == 10
		for b := range 2 {
			n := 14 + b
			table := make(map[monoKey][]monoWeighted)
			for j, m := range members {
				if m.k <= n {
					monoAssignments(t, &f.level[m.k].data[m.index].p, m.k, n, groups[j], symbolic, table, &totals[b])
				}
			}
		}
		if done%100000 == 0 {
			fmt.Printf("ten weight progress index=%d seconds=%.2f\n", family, time.Since(start).Seconds())
		}
	}
	fmt.Printf("ten weights minWidth=%d families=%d interval=[%d,%d) n=14 %+v n=15 %+v seconds=%.2f peakMiB=%d\n",
		*tenMinWidth, family, *tenFirst, *tenFirst+done, totals[0], totals[1], time.Since(start).Seconds(), memNow().peakPagefile>>20)
}

// A larger target with a single compatible ten-order must have just one
// eligible ten-deletion type at eleven. Stream that independent library.
func uniqueTenExtension() (out monoLevel, words, tf, coarse int) {
	words = streamCores(11, func(p *wideOrder) {
		good := goodDeletions(p, 11)
		if good == 0 {
			return
		}
		tf++
		i := bits.TrailingZeros16(good)
		want := degreeAfterDeleting(p, 11, i)
		for a := good & (good - 1); a != 0; a &= a - 1 {
			if want != degreeAfterDeleting(p, 11, bits.TrailingZeros16(a)) {
				return
			}
		}
		coarse++
		f := inducedCore(p, 2047&^(1<<i))
		for a := good & (good - 1); a != 0; a &= a - 1 {
			q := inducedCore(p, 2047&^(a&-a))
			if !wideIso(&f, &q, 10) {
				return
			}
		}
		out.insert(&f, 10, -1)
	})
	return
}

func TestTenTargets(t *testing.T) {
	protectQuotient()
	*fewCap = 10
	start := time.Now()
	f := fewState{id: make(map[fewSet]int)}
	words, tf, _, _ := f.collectTen()
	if len(f.nine.data) != 91873 {
		t.Fatal("nine-core catalogue", len(f.nine.data))
	}
	fmt.Printf("ten library words=%d twinFreeWords=%d tenTypes=%d nineTypes=%d sets=%d seconds=%.2f peakMiB=%d\n",
		words, tf, len(f.level[10].data), len(f.nine.data), len(f.sets), time.Since(start).Seconds(), memNow().peakPagefile>>20)
	idx := buildTenIndex(&f)
	unique, relevant, maxK := 0, 0, 0
	for j := range f.sets {
		if idx.subCount[j] == 1 {
			unique++
		}
		if idx.subCount[j] > 1 || idx.supCount[j] > 1 {
			relevant += int(idx.multiplicity[j])
		}
		maxK = max(maxK, int(idx.subCount[j]))
	}
	fmt.Printf("target containments unique=%d ambiguous=%d relevantTenCores=%d maxAlphabet=%d seconds=%.2f peakMiB=%d\n",
		unique, len(f.sets)-unique, relevant, maxK, time.Since(start).Seconds(), memNow().peakPagefile>>20)
	ex, eleven, tfEleven, coarse := uniqueTenExtension()
	fmt.Printf("single ten-deletion types elevenWords=%d tfElevenWords=%d degreePass=%d differentTenAnchors=%d seconds=%.2f peakMiB=%d\n",
		eleven, tfEleven, coarse, len(ex.data), time.Since(start).Seconds(), memNow().peakPagefile>>20)
	for _, a := range ex.data {
		fmt.Printf("ten singleton anchor %v\n", a.p.down[:10])
	}
	if *tenWeights && !*tenExtend {
		t.Fatal("weights need the complete extension search")
	}
	if *tenExtend {
		targets := len(f.sets)
		growTenTargets(&f, &idx, &ex, start)
		fmt.Printf("ten universal quotient recognitions=%d\n", universallyRecognizedTen(&f, &idx, targets))
		if *tenWeights {
			checkTenWeights(t, &f, targets, start)
		}
	}
}

func TestTenCountControl(t *testing.T) {
	protectQuotient()
	var lower [2]int
	for k := 1; k <= 9; k++ {
		for _, p := range twinCores(t, k) {
			full := widen(&p, k)
			g := wideAut(&full, k)
			lower[0] += orbitCount(g, 9, k)
			lower[1] += orbitCount(g, 10, k)
		}
	}
	if lower[0] != allCounts[9] || lower[1]+1405173 != allCounts[10] {
		t.Fatal("ambient-size controls", lower)
	}
	fmt.Printf("ten control allNine=%d tenWithAtMostNineClasses=%d tenWithTenClasses=%d allTen=%d\n",
		lower[0], lower[1], 1405173, lower[1]+1405173)
}
