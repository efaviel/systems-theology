package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"math/bits"
	"os"
	"path/filepath"
	"testing"
	"time"
)

type soleEleven struct {
	Version                                      string
	Words, TwinFree, Relations, Degree, Accepted int
	Parents, Children                            [][]uint16
}

const soleElevenVersion = "sole-eleven-deletions-1"
const soleElevenDigest = "7eac8e9b320762daa1c8b3a4c83f6fd95728ef2687d4885773145272e676c349"

func validSoleData(raw []byte) bool {
	h := sha256.Sum256(raw)
	return hex.EncodeToString(h[:]) == soleElevenDigest
}

func soleParentLevel(v *soleEleven) monoLevel {
	var lev monoLevel
	for _, rows := range v.Parents {
		if len(rows) != 11 {
			panic("bad critical parent")
		}
		var p wideOrder
		for i, d := range rows {
			p.add(i, d)
		}
		lev.insert(&p, 11, -1)
	}
	return lev
}

func TestSoleElevenParents(t *testing.T) {
	protectQuotient()
	start := time.Now()
	var v = soleEleven{Version: soleElevenVersion}
	var parents, children monoLevel
	v.Words = streamCores(12, func(p *wideOrder) {
		good := goodDeletions(p, 12)
		if good == 0 {
			return
		}
		v.TwinFree++
		i := bits.TrailingZeros16(good)
		mark := bits.OnesCount16(p.down[i] | p.up[i])
		for a := good & (good - 1); a != 0; a &= a - 1 {
			j := bits.TrailingZeros16(a)
			if mark != bits.OnesCount16(p.down[j]|p.up[j]) {
				return
			}
		}
		v.Relations++
		want := degreeAfterDeleting(p, 12, i)
		for a := good & (good - 1); a != 0; a &= a - 1 {
			if want != degreeAfterDeleting(p, 12, bits.TrailingZeros16(a)) {
				return
			}
		}
		v.Degree++
		h := removeVertex(p, 12, i)
		for a := good & (good - 1); a != 0; a &= a - 1 {
			q := removeVertex(p, 12, bits.TrailingZeros16(a))
			if !wideIso(&h, &q, 11) {
				return
			}
		}
		v.Accepted++
		j := parents.insert(&h, 11, -1)
		children.insert(p, 12, j)
	})
	for _, a := range parents.data {
		v.Parents = append(v.Parents, append([]uint16(nil), a.p.down[:11]...))
	}
	for _, a := range children.data {
		v.Children = append(v.Children, append([]uint16(nil), a.p.down[:12]...))
	}
	js, e := json.Marshal(v)
	if e != nil {
		t.Fatal(e)
	}
	if !validSoleData(js) {
		t.Fatal("independent critical-parent transcript differs")
	}
	path := filepath.Join(elevenDir, "sole-eleven.json")
	if e = os.WriteFile(path+".pending", js, 0644); e != nil {
		t.Fatal(e)
	}
	if e = os.Rename(path+".pending", path); e != nil {
		t.Fatal(e)
	}
	fmt.Printf("sole words=%d twinFree=%d relationPass=%d degreePass=%d qualifyingWords=%d parents=%d children=%d seconds=%.2f peakMiB=%d\n",
		v.Words, v.TwinFree, v.Relations, v.Degree, v.Accepted, len(v.Parents), len(v.Children), time.Since(start).Seconds(), memNow().peakPagefile>>20)
}
