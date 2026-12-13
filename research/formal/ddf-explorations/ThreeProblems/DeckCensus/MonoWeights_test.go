package main

import (
	"flag"
	"fmt"
	"math/bits"
	"testing"
	"time"
)

var weightStart = flag.Int("weightStart", 0, "first deterministic twin-free nine-core index")
var weightCount = flag.Int("weightCount", 1000, "maximum number of consecutive nine-core indices")

func twinFreeOn(p *wideOrder, mask uint16) bool {
	for a := mask; a != 0; a &= a - 1 {
		i := bits.TrailingZeros16(a)
		for b := a & (a - 1); b != 0; b &= b - 1 {
			j := bits.TrailingZeros16(b)
			if ((p.down[i]^p.down[j])|(p.up[i]^p.up[j]))&mask == 0 {
				return false
			}
		}
	}
	return true
}

// Every twin-free card occurs in a blow-up by choosing one representative
// per participating class. A unique unweighted card type thus supplies the
// product of its class weights. Full incidence rank recovers all positive
// weights by applying the real logarithm. Full rank modulo two suffices.
func uniqueProductRank(p *wideOrder, k int) int {
	var basis [16]uint16
	rank := 0
	for s := min(9, k); s >= 2 && rank < k; s-- {
		single := make(map[uint64]uint16)
		for x := 1; x < 1<<k; x++ {
			mask := uint16(x)
			if bits.OnesCount16(mask) != s || !twinFreeOn(p, mask) {
				continue
			}
			var key uint64
			for a := mask; a != 0; a &= a - 1 {
				i := bits.TrailingZeros16(a)
				d := bits.OnesCount16(p.down[i] & mask)
				u := bits.OnesCount16(p.up[i] & mask)
				key += mix(uint64(1 + 16*d + u))
			}
			if _, found := single[key]; found {
				single[key] = 0
			} else {
				single[key] = mask
			}
		}
		for _, mask := range single {
			for mask != 0 {
				i := bits.TrailingZeros16(mask)
				if basis[i] == 0 {
					basis[i] = mask
					rank++
					break
				}
				mask ^= basis[i]
			}
		}
	}
	return rank
}

type monoWeighted struct {
	source *weightSource
	w      twinWord
	tfNine uint64
}
type weightSource struct {
	core  *wideOrder
	k     int
	trans []uint16
}
type monoKey uint64
type monoWeightStats struct{ cores, rankCores, types, rankTypes, keyTies, momentTies, laterTies, dualTies int }

var weightedDegreeTerms = func() (a [256]uint64) {
	for i := range a {
		a[i] = mix(uint64(1 + i))
	}
	return
}()

func sameLiteralNine(a, b *wideOrder, n int) bool {
	type counted struct {
		card  wideOrder
		delta int
	}
	buckets := make(map[uint64][]counted)
	for side, p := range []*wideOrder{a, b} {
		sign := 1 - 2*side
		for x := 0; x < 1<<n; x++ {
			if bits.OnesCount(uint(x)) != 9 {
				continue
			}
			card := inducedCore(p, uint16(x))
			key := coreFingerprint(&card, 9)
			found := false
			for j := range buckets[key] {
				v := &buckets[key][j]
				if wideIso(&v.card, &card, 9) {
					v.delta += sign
					found = true
					break
				}
			}
			if !found {
				buckets[key] = append(buckets[key], counted{card, sign})
			}
		}
	}
	for _, v := range buckets {
		for _, c := range v {
			if c.delta != 0 {
				return false
			}
		}
	}
	return true
}

func (s *weightSource) count(w twinWord) uint64 {
	if s.trans == nil {
		s.trans = make([]uint16, 0)
		for x := 0; x < 1<<s.k; x++ {
			if bits.OnesCount(uint(x)) == 9 && twinFreeOn(s.core, uint16(x)) {
				s.trans = append(s.trans, uint16(x))
			}
		}
	}
	var active uint16
	for i := range s.k {
		if w[i] > 1 {
			active |= 1 << i
		}
	}
	var total uint64
	for _, mask := range s.trans {
		v := uint64(1)
		for a := mask & active; a != 0; a &= a - 1 {
			v *= uint64(w[bits.TrailingZeros16(a)])
		}
		total += v
	}
	return total
}

func monoAssignments(t *testing.T, h *wideOrder, k, n int, group []twinWord, rank bool, table map[monoKey][]monoWeighted, s *monoWeightStats) {
	s.cores++
	if rank {
		if len(group) != 1 {
			t.Fatal("full-rank incidence certificate has a nontrivial automorphism")
		}
		c := binom(n-1, k-1)
		s.rankCores++
		s.types += c
		s.rankTypes += c
		return
	}
	source := &weightSource{core: h, k: k}
	var w, degree twinWord
	for i := range k {
		w[i] = 1
		degree[i] = uint8(16*bits.OnesCount16(h.down[i]) + bits.OnesCount16(h.up[i]))
	}
	actual := 0
	leaf := func() {
		if !leastWeight(w, group, k) {
			return
		}
		actual++
		var key monoKey
		for i := range k {
			key += monoKey(uint64(w[i]) * weightedDegreeTerms[degree[i]])
		}
		list := table[key]
		var tf uint64
		if len(list) > 0 {
			tf = source.count(w)
		}
		for i := range list {
			other := &list[i]
			if other.tfNine == 0 {
				other.tfNine = other.source.count(other.w)
			}
			if tf != other.tfNine {
				continue
			}
			s.keyTies++
			a, b := weightedOrder(h, w, k), weightedOrder(other.source.core, other.w, other.source.k)
			if wideMoment(&a, n).moment != wideMoment(&b, n).moment {
				continue
			}
			s.momentTies++
			if wideStar(&a, n) != wideStar(&b, n) || wideFlag(&a, n) != wideFlag(&b, n) {
				continue
			}
			if wideGlobals(&a, n) != wideGlobals(&b, n) {
				continue
			}
			if !sameLiteralNine(&a, &b, n) {
				continue
			}
			dual := dualTopological(&a, n)
			if wideIso(&dual, &b, n) {
				s.dualTies++
				continue
			}
			s.laterTies++
			if s.laterTies <= 3 {
				t.Errorf("nonisomorphic nondual weighted tie n=%d k=%d,%d cores=%v,%v weights=%v,%v", n, k, other.source.k, h.down[:k], other.source.core.down[:other.source.k], w[:k], other.w[:other.source.k])
			}
		}
		table[key] = append(list, monoWeighted{source, w, tf})
	}
	var distribute func(int, int)
	distribute = func(first, extra int) {
		if extra == 0 {
			leaf()
			return
		}
		for i := first; i < k; i++ {
			w[i]++
			for a := h.down[i]; a != 0; a &= a - 1 {
				degree[bits.TrailingZeros16(a)]++
			}
			for a := h.up[i]; a != 0; a &= a - 1 {
				degree[bits.TrailingZeros16(a)] += 16
			}
			distribute(i, extra-1)
			for a := h.down[i]; a != 0; a &= a - 1 {
				degree[bits.TrailingZeros16(a)]--
			}
			for a := h.up[i]; a != 0; a &= a - 1 {
				degree[bits.TrailingZeros16(a)] -= 16
			}
			w[i]--
		}
	}
	distribute(0, n-k)
	if actual != orbitCount(group, n, k) {
		t.Fatal("Burnside mismatch", k, n)
	}
	s.types += actual
}

func checkMonoWeights(t *testing.T, level *[16]monoLevel) {
	start := time.Now()
	cores := twinCores(t, 9)
	end := min(len(cores), *weightStart+*weightCount)
	if *weightStart < 0 || *weightStart >= end {
		t.Fatal("empty nine-core interval")
	}
	var s [2]monoWeightStats
	for j := *weightStart; j < end; j++ {
		h := widen(&cores[j], 9)
		exc := level[9].find(&h, 9, coreFingerprint(&h, 9))
		group := wideAut(&h, 9)
		rank := exc < 0 && len(group) == 1 && uniqueProductRank(&h, 9) == 9
		for b := range 2 {
			n := 14 + b
			table := make(map[monoKey][]monoWeighted)
			monoAssignments(t, &h, 9, n, group, rank, table, &s[b])
			if exc >= 0 {
				for k := 10; k <= n; k++ {
					for z := range level[k].data {
						node := &level[k].data[z]
						if node.anchor == exc {
							monoAssignments(t, &node.p, k, n, wideAut(&node.p, k), false, table, &s[b])
						}
					}
				}
			}
		}
		if (j+1-*weightStart)%10000 == 0 {
			fmt.Printf("weight progress index=%d of %d seconds=%.2f\n", j+1, end, time.Since(start).Seconds())
		}
	}
	fmt.Printf("mono weights nineCores=%d interval=[%d,%d) n=14 %+v n=15 %+v seconds=%.2f peakMiB=%d\n",
		len(cores), *weightStart, end, s[0], s[1], time.Since(start).Seconds(), memNow().peakPagefile>>20)
}
