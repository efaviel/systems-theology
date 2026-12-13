package main

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"hash"
	"io"
	"math/bits"
	"os"
	"path/filepath"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

// The retained coordinates stay in their original topological order.
func removeVertex(p *wideOrder, n, at int) (q wideOrder) {
	low := uint16(1<<at) - 1
	drop := func(v uint16) uint16 { return v&low | (v>>1)&^low }
	j := 0
	for i := range n {
		if i == at {
			continue
		}
		q.down[j] = drop(p.down[i])
		q.up[j] = drop(p.up[i])
		j++
	}
	return
}

type elevenIndexMeta struct {
	Version, Manifest, Ten, Tags string
	Types                        int
}

const elevenIndexVersion = "eleven-three-deletions-1"

func tenClassDigest(f *fewState) string {
	h := sha256.New()
	var buf [2]byte
	for _, c := range f.level[10].data {
		for _, r := range c.p.down[:10] {
			binary.LittleEndian.PutUint16(buf[:], r)
			h.Write(buf[:])
		}
	}
	return hex.EncodeToString(h.Sum(nil))
}

func digestFile(path string) (int64, string, error) {
	f, e := os.Open(path)
	if e != nil {
		return 0, "", e
	}
	defer f.Close()
	h := sha256.New()
	n, e := io.Copy(h, f)
	return n, hex.EncodeToString(h.Sum(nil)), e
}

func makeElevenTags(m *elevenManifest, f *fewState, workers int) ([]byte, error) {
	path := filepath.Join(elevenDir, "cores.bin")
	words, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	out := make([]byte, 12*m.Types)
	var next atomic.Int64
	var wg sync.WaitGroup
	for range workers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for {
				at := int(next.Add(1)) - 1
				if at >= len(m.Shards) {
					return
				}
				sh := m.Shards[at]
				for i := sh.Begin; i < sh.Begin+sh.Count; i++ {
					p := elevenDecode(binary.LittleEndian.Uint64(words[8*i:]))
					good := goodDeletions(&p, 11)
					var tags [3]uint32
					count := 0
					for a := good; a != 0 && count < 3; a &= a - 1 {
						q := removeVertex(&p, 11, bits.TrailingZeros16(a))
						j := f.level[10].find(&q, 10, coreFingerprint(&q, 10))
						if j < 0 {
							panic("missing ten-core tag")
						}
						v := uint32(j)
						if count >= 1 && tags[0] == v || count >= 2 && tags[1] == v {
							continue
						}
						tags[count] = v
						count++
					}
					if count == 0 {
						panic("missing twin-free ten deletion")
					}
					for count < 3 {
						tags[count] = tags[0]
						count++
					}
					for j, v := range tags {
						binary.LittleEndian.PutUint32(out[12*i+4*j:], v)
					}
				}
			}
		}()
	}
	wg.Wait()
	return out, nil
}

func TestElevenIndex(t *testing.T) {
	n := *elevenWorkers
	if n < 1 || n > 4 {
		t.Fatal("invalid worker count")
	}
	protectProcess(n, 4)
	if *elevenAffinity != 0 {
		if bits.OnesCount64(*elevenAffinity) != n {
			t.Fatal("CPU mask")
		}
		callWin("SetProcessAffinityMask", processHandle, uintptr(*elevenAffinity))
	}
	start := time.Now()
	m := readElevenManifest(t)
	*fewCap = 10
	f := fewState{id: make(map[fewSet]int)}
	f.collectTen()
	dest := filepath.Join(elevenDir, "three-tags.bin")
	metaPath := filepath.Join(elevenDir, "three-tags.json")
	ten := tenClassDigest(&f)
	if js, e := os.ReadFile(metaPath); e == nil {
		var v elevenIndexMeta
		if e = json.Unmarshal(js, &v); e != nil {
			t.Fatal(e)
		}
		size, digest, e := digestFile(dest)
		if e != nil || size != 12*int64(m.Types) || v.Version != elevenIndexVersion || v.Manifest != m.Digest || v.Tags != digest || v.Ten != ten {
			t.Fatal("cached deletion index mismatch")
		}
		fmt.Println("reused index", v)
		return
	}
	fmt.Printf("building shared deletion index cores=%d workers=%d\n", m.Types, n)
	tags, e := makeElevenTags(&m, &f, n)
	if e != nil {
		t.Fatal(e)
	}
	h := sha256.Sum256(tags)
	meta := elevenIndexMeta{elevenIndexVersion, m.Digest, ten, hex.EncodeToString(h[:]), m.Types}
	tmp := dest + ".pending"
	if e = os.WriteFile(tmp, tags, 0644); e != nil {
		t.Fatal(e)
	}
	if e = os.Rename(tmp, dest); e != nil {
		t.Fatal(e)
	}
	js, e := json.Marshal(meta)
	if e != nil {
		t.Fatal(e)
	}
	if e = os.WriteFile(metaPath+".pending", js, 0644); e != nil {
		t.Fatal(e)
	}
	if e = os.Rename(metaPath+".pending", metaPath); e != nil {
		t.Fatal(e)
	}
	fmt.Printf("deletion index ten=%s tags=%s bytes=%d seconds=%.2f peakMiB=%d\n", ten, meta.Tags, len(tags), time.Since(start).Seconds(), memNow().peakPagefile>>20)
}

type elevenPosting struct {
	word uint64
	a, b uint32
}
type elevenPostings struct {
	offset  []int
	entries []elevenPosting
}

func readIndexBytes(t *testing.T, file string, h hash.Hash, size int) []byte {
	data, e := os.ReadFile(filepath.Join(elevenDir, file))
	if e != nil || len(data) != size {
		t.Fatal("index length", file, e)
	}
	h.Write(data)
	return data
}

func loadElevenPostings(t *testing.T, m *elevenManifest, f *fewState) *elevenPostings {
	js, e := os.ReadFile(filepath.Join(elevenDir, "three-tags.json"))
	if e != nil {
		t.Fatal(e)
	}
	var meta elevenIndexMeta
	if e = json.Unmarshal(js, &meta); e != nil {
		t.Fatal(e)
	}
	if meta.Version != elevenIndexVersion || meta.Manifest != m.Digest || meta.Types != m.Types || meta.Ten != tenClassDigest(f) {
		t.Fatal("index ancestry")
	}
	h := sha256.New()
	tags := readIndexBytes(t, "three-tags.bin", h, 12*m.Types)
	if hex.EncodeToString(h.Sum(nil)) != meta.Tags {
		t.Fatal("tag digest")
	}
	h.Reset()
	words := readIndexBytes(t, "cores.bin", h, 8*m.Types)
	if hex.EncodeToString(h.Sum(nil)) != m.Digest {
		t.Fatal("word digest")
	}
	counts := make([]int, len(f.level[10].data))
	at := func(i, j int) uint32 { return binary.LittleEndian.Uint32(tags[12*i+4*j:]) }
	for i := range m.Types {
		a, b, c := at(i, 0), at(i, 1), at(i, 2)
		counts[a]++
		if b != a {
			counts[b]++
		}
		if c != a && c != b {
			counts[c]++
		}
	}
	rare := func(i int) (uint32, uint32, uint32) {
		a, b, c := at(i, 0), at(i, 1), at(i, 2)
		if counts[b] < counts[a] {
			a, b = b, a
		}
		if counts[c] < counts[a] {
			a, c = c, a
		}
		return a, b, c
	}
	out := &elevenPostings{offset: make([]int, len(counts)+1), entries: make([]elevenPosting, m.Types)}
	for i := range m.Types {
		a, _, _ := rare(i)
		out.offset[a+1]++
	}
	for i := range len(counts) {
		out.offset[i+1] += out.offset[i]
	}
	cur := append([]int(nil), out.offset...)
	for i := range m.Types {
		a, b, c := rare(i)
		out.entries[cur[a]] = elevenPosting{binary.LittleEndian.Uint64(words[8*i:]), b, c}
		cur[a]++
	}
	return out
}
