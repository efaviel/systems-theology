package main

import (
	"flag"
	"fmt"
	"math/bits"
	"slices"
	"testing"
	"time"
)

type twinWord [16]uint8

var quotientCPU = flag.Int("quotientCPU", 0, "single logical processor for an idle-priority quotient check")

func protectQuotient() {
	if *quotientCPU < 0 || *quotientCPU > 62 {
		panic("invalid logical CPU")
	}
	protectProcess(1, 2)
	callWin("SetProcessAffinityMask", processHandle, uintptr(1)<<*quotientCPU)
}

type twinStats struct {
	cores, rigid, types, rigidTypes, keyTies, momentTies, flagTies, cardTies int
}

func binom(n, k int) int {
	if k < 0 || n < k {
		return 0
	}
	v := 1
	for i := 1; i <= min(k, n-k); i++ {
		v = v * (n + 1 - i) / i
	}
	return v
}

// Every accepted assignment preserves both directions on the whole core.
func wideAut(h *wideOrder, k int) []twinWord {
	var group []twinWord
	var image twinWord
	var visit func(int, uint16)
	visit = func(i int, used uint16) {
		if i == k {
			group = append(group, image)
			return
		}
		var d uint16
		for m := h.down[i]; m != 0; m &= m - 1 {
			d |= 1 << image[bits.TrailingZeros16(m)]
		}
		for j := range k {
			if used&(1<<j) == 0 && d == h.down[j] && bits.OnesCount16(h.up[i]) == bits.OnesCount16(h.up[j]) {
				image[i] = uint8(j)
				visit(i+1, used|1<<j)
			}
		}
	}
	visit(0, 0)
	return group
}

func widen(h *order, k int) (p wideOrder) {
	copy(p.down[:k], h.down[:k])
	copy(p.up[:k], h.up[:k])
	return
}

func weightedOrder(h *wideOrder, w twinWord, k int) (p wideOrder) {
	var mask [16]uint16
	n := 0
	for i := range k {
		var down uint16
		for m := h.down[i]; m != 0; m &= m - 1 {
			down |= mask[bits.TrailingZeros16(m)]
		}
		for range w[i] {
			p.add(n, down)
			mask[i] |= 1 << n
			n++
		}
	}
	return
}

func twinCores(t *testing.T, k int) []order {
	seedLen, seeds = k, nil
	g := shardGen{}
	g.makeSeeds(0, 1, 0, 0, 0)
	seen := make(map[uint64][]order)
	var cores []order
	total := 0
	for _, s := range seeds {
		h := s.p
		key := signature(&h, k, 6)
		copies := seen[key]
		if slices.ContainsFunc(copies, func(p order) bool { return iso(&p, &h, k) }) {
			continue
		}
		total++
		seen[key] = append(copies, h)
		unique := true
		for i := range k {
			for j := range i {
				if h.down[i] == h.down[j] && h.up[i] == h.up[j] {
					unique = false
				}
			}
		}
		if unique {
			cores = append(cores, h)
		}
	}
	if total != allCounts[k] {
		t.Fatalf("%d core seed classes, expected %d", total, allCounts[k])
	}
	return cores
}

// Burnside independently counts positive weight assignments modulo core
// automorphisms. A fixed assignment is constant on each permutation cycle.
func orbitCount(group []twinWord, n, k int) int {
	if len(group) == 1 {
		return binom(n-1, k-1)
	}
	total := 0
	for _, perm := range group {
		var dp [16]int
		dp[0] = 1
		var seen uint16
		for i := range k {
			if seen&(1<<i) != 0 {
				continue
			}
			length := 0
			for v := i; seen&(1<<v) == 0; v = int(perm[v]) {
				seen |= 1 << v
				length++
			}
			var next [16]int
			for j := range n + 1 {
				for a := length; a <= n-j; a += length {
					next[j+a] += dp[j]
				}
			}
			dp = next
		}
		total += dp[n]
	}
	if total%len(group) != 0 {
		panic("Burnside divisibility")
	}
	return total / len(group)
}

func leastWeight(w twinWord, group []twinWord, k int) bool {
	for _, perm := range group {
		for i := range k {
			v := w[perm[i]]
			if v != w[i] {
				if v < w[i] {
					return false
				}
				break
			}
		}
	}
	return true
}

type twinKey struct {
	degrees, orbitSum uint64
	product           int
}

func weightKey(h *order, orbit twinWord, w twinWord, k int) twinKey {
	key := twinKey{product: 1}
	var sums [8]int
	for i := range k {
		down, up := 0, 0
		for a := h.down[i]; a != 0; a &= a - 1 {
			down += int(w[bits.TrailingZeros16(a)])
		}
		for a := h.up[i]; a != 0; a &= a - 1 {
			up += int(w[bits.TrailingZeros16(a)])
		}
		key.degrees += uint64(w[i]) * mix(uint64(1+16*down+up))
		sums[orbit[i]] += int(w[i])
		key.product *= int(w[i])
	}
	for i := range k {
		key.orbitSum |= uint64(sums[i]) << (4 * i)
	}
	return key
}

// This is an additive isomorphism invariant of the directed nine-deck.
// Restrict to each multiplicity vector for the card, with its exact number
// of inductions in the blow-up. Only unequal residues reject a comparison.
func weightedNine(h *order, weights twinWord, k int) uint64 {
	var row twinWord
	var score uint64
	var visit func(int, int, uint64)
	visit = func(i, rest int, ways uint64) {
		if i == k {
			if rest != 0 {
				return
			}
			var marks [8]uint64
			for v := range k {
				for u := range k {
					if h.down[v]&(1<<u) != 0 {
						marks[v] += 16 * uint64(row[u])
					}
					if h.up[v]&(1<<u) != 0 {
						marks[v] += uint64(row[u])
					}
				}
			}
			var card uint64
			for v := range k {
				m := marks[v]
				for u := range k {
					if h.down[v]&(1<<u) != 0 {
						m += 853 * marks[u] * uint64(row[u])
					}
					if h.up[v]&(1<<u) != 0 {
						m += 7879 * marks[u] * uint64(row[u])
					}
				}
				card += uint64(row[v]) * mix(1+m)
			}
			score += ways * mix(1+card)
			return
		}
		for x := 0; x <= min(rest, int(weights[i])); x++ {
			row[i] = uint8(x)
			visit(i+1, rest-x, ways*uint64(binom(int(weights[i]), x)))
		}
	}
	visit(0, 9, 1)
	return score
}

func checkAssignments(t *testing.T, h *order, group []twinWord, k, n int, s *twinStats) {
	s.cores++
	theory := orbitCount(group, n, k)
	if len(group) == 1 {
		s.rigid++
		if theory != binom(n-1, k-1) {
			t.Fatal("composition count")
		}
		s.rigidTypes += theory
		s.types += theory
		return
	}
	var orbit, w twinWord
	for i := range k {
		orbit[i] = uint8(i)
		for _, perm := range group {
			orbit[i] = min(orbit[i], perm[i])
		}
	}
	m := make(map[twinKey][]twinWord)
	actual := 0
	var visit func(int, int)
	visit = func(i, available int) {
		if i+1 != k {
			for x := 1; x <= available-(k-i-1); x++ {
				w[i] = uint8(x)
				visit(i+1, available-x)
			}
			return
		}
		w[i] = uint8(available)
		if !leastWeight(w, group, k) {
			return
		}
		actual++
		key := weightKey(h, orbit, w, k)
		for _, u := range m[key] {
			s.keyTies++
			full := widen(h, k)
			p, q := weightedOrder(&full, w, k), weightedOrder(&full, u, k)
			if wideMoment(&p, n).moment != wideMoment(&q, n).moment {
				continue
			}
			s.momentTies++
			if wideFlag(&p, n) != wideFlag(&q, n) || wideStar(&p, n) != wideStar(&q, n) {
				continue
			}
			s.flagTies++
			if weightedNine(h, w, k) == weightedNine(h, u, k) {
				s.cardTies++
				if s.cardTies < 4 {
					t.Errorf("unresolved weighted core %v on %d: %v vs %v", h.down[:k], n, w, u)
				}
			}
		}
		m[key] = append(m[key], w)
	}
	visit(0, n)
	if actual != theory {
		t.Fatal("canonical weight enumeration", actual, theory)
	}
	s.types += actual
}

func TestTwinQuotients(t *testing.T) {
	protectQuotient()
	start := time.Now()
	var controls [9]int
	for k := 1; k <= 8; k++ {
		var row14, row15 twinStats
		for _, core := range twinCores(t, k) {
			full := widen(&core, k)
			group := wideAut(&full, k)
			for n := k; n <= 8; n++ {
				controls[n] += orbitCount(group, n, k)
			}
			checkAssignments(t, &core, group, k, 14, &row14)
			checkAssignments(t, &core, group, k, 15, &row15)
		}
		fmt.Printf("t=%d n=14 %+v\nt=%d n=15 %+v seconds=%.2f peakMiB=%d\n",
			k, row14, k, row15, time.Since(start).Seconds(), memNow().peakPagefile>>20)
	}
	for n := 1; n <= 8; n++ {
		if controls[n] != allCounts[n] {
			t.Fatal("small-order controls", n, controls[n], allCounts[n])
		}
	}
	fmt.Println("small-order controls", controls[1:])
}
