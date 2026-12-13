package main

import (
	"flag"
	"fmt"
	"math/bits"
	"testing"
	"time"
)

var monoMax = flag.Int("monoMax", 10, "largest twin-free core with just one twin-free nine-card type")
var monoCheckWeights = flag.Bool("monoCheckWeights", false, "test weighted cores in the requested interval")

func coreFingerprint(p *wideOrder, n int) uint64 {
	var d [16]uint64
	for i := range n {
		d[i] = uint64(1 + 16*bits.OnesCount16(p.down[i]) + bits.OnesCount16(p.up[i]))
	}
	var key uint64
	for i := range n {
		z := d[i]
		for m := p.down[i]; m != 0; m &= m - 1 {
			z += 853 * d[bits.TrailingZeros16(m)]
		}
		for m := p.up[i]; m != 0; m &= m - 1 {
			z += 7879 * d[bits.TrailingZeros16(m)]
		}
		key += mix(z)
	}
	return key
}

// Distinct classes in a twin-free core stay distinct after the specified
// deletion unless the deleted point was their unique distinguishing column.
func goodDeletions(p *wideOrder, n int) uint16 {
	good := uint16(1<<n) - 1
	for i := range n {
		for j := range i {
			diff := (p.down[i] ^ p.down[j]) | (p.up[i] ^ p.up[j])
			if diff == 0 {
				return 0
			}
			if diff&(diff-1) == 0 {
				good &^= diff
			}
		}
	}
	if good == 0 {
		panic("distinct rows need at most n-1 separating columns")
	}
	return good
}

// Restriction to the selected positions, preserving topological labelling.
func inducedCore(p *wideOrder, mask uint16) (q wideOrder) {
	var image [16]uint16
	count := 0
	for a := mask; a != 0; a &= a - 1 {
		i := bits.TrailingZeros16(a)
		var d uint16
		for b := p.down[i] & mask; b != 0; b &= b - 1 {
			d |= image[bits.TrailingZeros16(b)]
		}
		q.add(count, d)
		image[i] = 1 << count
		count++
	}
	return
}

type monoCore struct {
	p      wideOrder
	anchor int
}
type monoLevel struct {
	data    []monoCore
	buckets map[uint64][]int
}

func (lev *monoLevel) find(p *wideOrder, n int, key uint64) int {
	for _, i := range lev.buckets[key] {
		if wideIso(p, &lev.data[i].p, n) {
			return i
		}
	}
	return -1
}

func (lev *monoLevel) insert(p *wideOrder, n, anchor int) int {
	if lev.buckets == nil {
		lev.buckets = make(map[uint64][]int)
	}
	key := coreFingerprint(p, n)
	if i := lev.find(p, n, key); i >= 0 {
		if anchor >= 0 && lev.data[i].anchor != anchor {
			panic("inconsistent nine-card support")
		}
		return i
	}
	i := len(lev.data)
	if anchor < 0 {
		anchor = i
	}
	lev.data = append(lev.data, monoCore{*p, anchor})
	lev.buckets[key] = append(lev.buckets[key], i)
	return i
}

func degreeAfterDeleting(p *wideOrder, n, v int) uint64 {
	var key uint64
	for i := range n {
		if i == v {
			continue
		}
		d := bits.OnesCount16(p.down[i] &^ (1 << v))
		u := bits.OnesCount16(p.up[i] &^ (1 << v))
		key += mix(uint64(1 + 16*d + u))
	}
	return key
}

// Stream all topologically sorted strict-past rows with the same proven
// safe ordering and prefix-twin breaks as the main finite census. Exact
// isomorphism deduplicates every retained order.
func streamCores(n int, output func(*wideOrder)) int {
	var p wideOrder
	var ideals [1 << 11]uint16
	words := 0
	var grow func(int, int, uint16)
	grow = func(i, count int, twins uint16) {
		var prev uint16
		if i > 0 {
			prev = p.down[i-1]
		}
		last := bits.OnesCount16(prev)
		for _, d := range ideals[:count] {
			size := bits.OnesCount16(d)
			if size < last || (size == last && d < prev) || d&twins&^(d<<1) != 0 {
				continue
			}
			p.add(i, d)
			if i+1 == n {
				words++
				output(&p)
			} else {
				next := count
				for _, s := range ideals[:count] {
					if d&^s == 0 {
						ideals[next] = s | 1<<i
						next++
					}
				}
				grow(i+1, next, nextTwin(i, twins, prev, d))
			}
			p.remove(i, d)
		}
	}
	grow(0, 1, 0)
	return words
}

func firstMono(level *[16]monoLevel) (words, tf, coarse, accepted int) {
	words = streamCores(10, func(p *wideOrder) {
		good := goodDeletions(p, 10)
		if good == 0 {
			return
		}
		tf++
		first := bits.TrailingZeros16(good)
		want := degreeAfterDeleting(p, 10, first)
		for a := good & (good - 1); a != 0; a &= a - 1 {
			if want != degreeAfterDeleting(p, 10, bits.TrailingZeros16(a)) {
				return
			}
		}
		coarse++
		mask := uint16(1023)
		h := inducedCore(p, mask&^(1<<first))
		for a := good & (good - 1); a != 0; a &= a - 1 {
			q := inducedCore(p, mask&^(a&-a))
			if !wideIso(&h, &q, 9) {
				return
			}
		}
		anchor := level[9].insert(&h, 9, -1)
		level[10].insert(p, 10, anchor)
		accepted++
	})
	return
}

// One representative of each genuinely distinct row of the restriction.
func twinQuotient(p *wideOrder, mask uint16) (wideOrder, int) {
	var reps uint16
	for a := mask; a != 0; a &= a - 1 {
		i := bits.TrailingZeros16(a)
		fresh := true
		for b := reps; b != 0; b &= b - 1 {
			j := bits.TrailingZeros16(b)
			if ((p.down[i]^p.down[j])|(p.up[i]^p.up[j]))&mask == 0 {
				fresh = false
				break
			}
		}
		if fresh {
			reps |= 1 << i
		}
	}
	return inducedCore(p, reps), bits.OnesCount16(reps)
}

func extendsMono(p *wideOrder, n, anchor int, level *[16]monoLevel) bool {
	if goodDeletions(p, n) == 0 {
		return false
	}
	full := uint16(1<<n) - 1
	for v := range n {
		q, s := twinQuotient(p, full&^(1<<v))
		if s < 9 {
			continue
		}
		if s == 9 {
			if !wideIso(&q, &level[9].data[anchor].p, 9) {
				return false
			}
		} else {
			at := level[s].find(&q, s, coreFingerprint(&q, s))
			if at < 0 || level[s].data[at].anchor != anchor {
				return false
			}
		}
	}
	return true
}

// Every ideal D and filter U with D below U defines one extension.
func onePointExtensions(p *wideOrder, n int, visit func(*wideOrder)) {
	full := uint16(1<<n) - 1
	filter := make([]bool, 1<<n)
	for u := range filter {
		ok := true
		for a := uint16(u); a != 0; a &= a - 1 {
			if p.up[bits.TrailingZeros16(a)]&^uint16(u) != 0 {
				ok = false
				break
			}
		}
		filter[u] = ok
	}
	for x := 0; x < 1<<n; x++ {
		d := uint16(x)
		possible, ideal := full&^d, true
		for a := d; a != 0; a &= a - 1 {
			i := bits.TrailingZeros16(a)
			if p.down[i]&^d != 0 {
				ideal = false
				break
			}
			possible &= p.up[i]
		}
		if !ideal {
			continue
		}
		at := bits.Len16(d)
		low := uint16(1<<at) - 1
		shift := func(a uint16) uint16 { return a&low | (a&^low)<<1 }
		for u := possible; ; u = (u - 1) & possible {
			if filter[u] {
				var q wideOrder
				q.add(at, d)
				for i := range n {
					to := i
					if i >= at {
						to++
					}
					row := shift(p.down[i])
					if u&(1<<i) != 0 {
						row |= 1 << at
					}
					q.add(to, row)
				}
				visit(&q)
			}
			if u == 0 {
				break
			}
		}
	}
}

func TestMonoNine(t *testing.T) {
	if *monoMax < 10 || *monoMax > 15 {
		t.Fatal("choose 10 through 15")
	}
	protectQuotient()
	start := time.Now()
	var level [16]monoLevel
	words, tf, coarse, accepted := firstMono(&level)
	for i, a := range level[9].data {
		fmt.Printf("exceptional anchor %d %v\n", i, a.p.down[:9])
	}
	for _, a := range level[10].data {
		fmt.Printf("ten-point extension %d %v\n", a.anchor, a.p.down[:10])
	}
	fmt.Printf("mono n=10 words=%d twinFreeWords=%d degreePass=%d acceptedWords=%d types=%d distinctNine=%d seconds=%.2f peakMiB=%d\n",
		words, tf, coarse, accepted, len(level[10].data), len(level[9].data), time.Since(start).Seconds(), memNow().peakPagefile>>20)
	for n := 11; n <= *monoMax; n++ {
		extensions, kept := 0, 0
		for _, a := range level[n-1].data {
			onePointExtensions(&a.p, n-1, func(p *wideOrder) {
				extensions++
				if extendsMono(p, n, a.anchor, &level) {
					kept++
					level[n].insert(p, n, a.anchor)
				}
			})
		}
		fmt.Printf("mono n=%d extensions=%d passed=%d types=%d seconds=%.2f peakMiB=%d\n",
			n, extensions, kept, len(level[n].data), time.Since(start).Seconds(), memNow().peakPagefile>>20)
	}
	if *monoCheckWeights {
		if *monoMax != 15 {
			t.Fatal("weighted checks require cores through fifteen")
		}
		checkMonoWeights(t, &level)
	}
}
