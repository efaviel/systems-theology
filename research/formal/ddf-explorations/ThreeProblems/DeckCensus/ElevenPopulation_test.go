package main

import (
	"encoding/binary"
	"fmt"
	"math/bits"
	"os"
	"path/filepath"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

// Coefficients at x^3 and x^4 in the cycle-index specialization
// product (1-x^length)^-1, independently of the per-core DP.
func smallExtraPopulation(group []twinWord) (int, int) {
	if len(group) == 1 {
		return 286, 1001
	}
	a, b := 0, 0
	for _, p := range group {
		var c [5]int
		var seen uint16
		for i := range 11 {
			if seen&(1<<i) != 0 {
				continue
			}
			length := 0
			for j := i; seen&(1<<j) == 0; j = int(p[j]) {
				seen |= 1 << j
				length++
			}
			if length <= 4 {
				c[length]++
			}
		}
		a += binom(c[1]+2, 3) + c[1]*c[2] + c[3]
		b += binom(c[1]+3, 4) + binom(c[1]+1, 2)*c[2] + binom(c[2]+1, 2) + c[1]*c[3] + c[4]
	}
	if a%len(group) != 0 || b%len(group) != 0 {
		panic("cycle index divisibility")
	}
	return a / len(group), b / len(group)
}

func TestElevenPopulation(t *testing.T) {
	n := *elevenWorkers
	if n < 1 || n > 4 {
		t.Fatal("invalid worker count")
	}
	protectProcess(n, 3)
	if *elevenAffinity != 0 {
		if bits.OnesCount64(*elevenAffinity) != n {
			t.Fatal("CPU mask")
		}
		callWin("SetProcessAffinityMask", processHandle, uintptr(*elevenAffinity))
	}
	start := time.Now()
	m := readElevenManifest(t)
	file, e := os.Open(filepath.Join(elevenDir, "cores.bin"))
	if e != nil {
		t.Fatal(e)
	}
	defer file.Close()
	var next, tot14, tot15, totRigid atomic.Int64
	var wg sync.WaitGroup
	for range n {
		wg.Add(1)
		go func() {
			defer wg.Done()
			var a, b, rigid int64
			for {
				at := int(next.Add(1)) - 1
				if at >= len(m.Shards) {
					break
				}
				sh := m.Shards[at]
				buf := make([]byte, 8*sh.Count)
				if _, e := file.ReadAt(buf, int64(8*sh.Begin)); e != nil {
					t.Error(e)
					return
				}
				for i := range sh.Count {
					p := elevenDecode(binary.LittleEndian.Uint64(buf[8*i:]))
					g := wideAut(&p, 11)
					x, y := smallExtraPopulation(g)
					a += int64(x)
					b += int64(y)
					if len(g) == 1 {
						rigid++
					}
				}
			}
			tot14.Add(a)
			tot15.Add(b)
			totRigid.Add(rigid)
		}()
	}
	wg.Wait()
	fmt.Printf("independent eleven populations rigid=%d n14=%d n15=%d seconds=%.2f peakMiB=%d\n", totRigid.Load(), tot14.Load(), tot15.Load(), time.Since(start).Seconds(), memNow().peakPagefile>>20)
}
