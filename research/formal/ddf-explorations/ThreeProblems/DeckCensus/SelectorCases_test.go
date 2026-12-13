package main

import (
	"bufio"
	"encoding/json"
	"flag"
	"fmt"
	"math/bits"
	"os"
	"testing"
	"time"
)

var fixedPath = flag.String("fixedCases", ".build/selector-cases.jsonl", "fixed past-mask cases from ShortSelectors.py")
var fixedBudget = flag.Int("fixedBudget", 4000000, "one-point proposal cap per target")

func eligibleFixed(p *wideOrder, n int, levels *[16]monoLevel, nine *monoLevel, allowed []bool) bool {
	if goodDeletions(p, n) == 0 {
		return false
	}
	mask := uint16(1<<n) - 1
	for v := range n {
		q, k := twinQuotient(p, mask&^(1<<v))
		if k < 9 {
			continue
		}
		if k == 9 {
			id := nine.find(&q, 9, coreFingerprint(&q, 9))
			if id < 0 || !allowed[id] {
				return false
			}
		} else if levels[k].find(&q, k, coreFingerprint(&q, k)) < 0 {
			return false
		}
	}
	return true
}

func fixedDegrees(p *wideOrder, n int) (profile [256]uint8) {
	for i := range n {
		profile[16*bits.OnesCount16(p.down[i])+bits.OnesCount16(p.up[i])]++
	}
	return
}

// No isomorphism reduction on weight assignments is needed: every surviving
// order is compared directly with the given target.
func testFixedWeights(t *testing.T, p *wideOrder, n int, levels *[16]monoLevel, support int) (weights, degree, moment, equal int) {
	want := fixedDegrees(p, n)
	mark := wideMoment(p, n).moment
	for k := 10; k <= n; k++ {
		if binom(k, 9) < support {
			continue
		}
		for _, core := range levels[k].data {
			var w twinWord
			var visit func(int, int)
			visit = func(i, rest int) {
				if i+1 < k {
					for x := 1; x <= rest-(k-i-1); x++ {
						w[i] = uint8(x)
						visit(i+1, rest-x)
					}
					return
				}
				w[i] = uint8(rest)
				weights++
				q := weightedOrder(&core.p, w, k)
				if fixedDegrees(&q, n) != want {
					return
				}
				degree++
				if wideMoment(&q, n).moment != mark {
					return
				}
				moment++
				if !sameLiteralNine(&q, p, n) {
					return
				}
				equal++
				if !wideIso(&q, p, n) {
					t.Fatal("nonisomorphic fixed-target nine-deck tie", p.down[:n], q.down[:n])
				}
			}
			visit(0, n)
		}
	}
	if equal == 0 {
		t.Fatal("target missing from its own support census")
	}
	return
}

func TestFixedSelectorCases(t *testing.T) {
	protectQuotient()
	if *fixedBudget < 1 {
		t.Fatal("positive case budget required")
	}
	f := fewState{id: make(map[fewSet]int)}
	*fewCap = 10
	f.collectTen()
	file, err := os.Open(*fixedPath)
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	sc := bufio.NewScanner(file)
	caseCount := 0
	for sc.Scan() {
		caseCount++
		var c struct {
			Label string
			Down  []uint16
		}
		if err := json.Unmarshal(sc.Bytes(), &c); err != nil {
			t.Fatal(err)
		}
		n := len(c.Down)
		if n < 10 || n > 15 {
			t.Fatal("target size")
		}
		var p wideOrder
		for i, d := range c.Down {
			if bits.Len16(d) > i {
				t.Fatal("nontopological row")
			}
			for a := d; a != 0; a &= a - 1 {
				if p.down[bits.TrailingZeros16(a)]&^d != 0 {
					t.Fatal("nontransitive row")
				}
			}
			p.add(i, d)
		}
		allowed := make([]bool, len(f.nine.data))
		support := 0
		for s := 0; s < 1<<n; s++ {
			if bits.OnesCount(uint(s)) != 9 || !twinFreeOn(&p, uint16(s)) {
				continue
			}
			q := inducedCore(&p, uint16(s))
			j := f.nine.find(&q, 9, coreFingerprint(&q, 9))
			if j < 0 {
				t.Fatal("missing nine-type")
			}
			if !allowed[j] {
				allowed[j] = true
				support++
			}
		}
		if support <= 1 {
			t.Fatal("this fixed-target search starts above singleton support")
		}
		start := time.Now()
		var local [16]monoLevel
		for _, ten := range f.level[10].data {
			ok := true
			for _, v := range f.sets[ten.anchor] {
				if v == 0 {
					break
				}
				if !allowed[v-1] {
					ok = false
					break
				}
			}
			if ok {
				local[10].insert(&ten.p, 10, 0)
			}
		}
		proposals := 0
		counts := []int{len(local[10].data)}
		for k := 11; k <= n && proposals <= *fixedBudget; k++ {
			for _, h := range local[k-1].data {
				if proposals > *fixedBudget {
					break
				}
				onePointExtensions(&h.p, k-1, func(q *wideOrder) {
					proposals++
					if proposals <= *fixedBudget && eligibleFixed(q, k, &local, &f.nine, allowed) {
						local[k].insert(q, k, 0)
					}
				})
			}
			counts = append(counts, len(local[k].data))
		}
		if proposals > *fixedBudget {
			t.Errorf("fixed %s support=%d proposalCap=%d incompleteLevels=%v seconds=%.2f", c.Label, support, *fixedBudget, counts, time.Since(start).Seconds())
			continue
		}
		w, d, m, e := testFixedWeights(t, &p, n, &local, support)
		fmt.Printf("fixed %s support=%d levels=%v proposals=%d weightWords=%d degree=%d moment=%d equal=%d seconds=%.2f\n",
			c.Label, support, counts, proposals, w, d, m, e, time.Since(start).Seconds())
	}
	if sc.Err() != nil {
		t.Fatal(sc.Err())
	}
	if caseCount == 0 {
		t.Fatal("empty fixed-target input")
	}
}
