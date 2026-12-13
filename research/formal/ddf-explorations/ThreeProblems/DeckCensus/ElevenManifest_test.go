package main

import (
	"bufio"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"math/bits"
	"os"
	"path/filepath"
	"slices"
	"testing"
	"time"
)

const elevenManifestVersion = "eleven-canonical-prefix-1"
const elevenCoreTypes = 27799259
const elevenRawWords = 51938841
const elevenBlock = 1024
const elevenDir = ".build/eleven-classes"

type elevenShard struct {
	ID           int
	Prefix       uint32
	Begin, Count int
	First, Last  uint64
}
type elevenManifest struct {
	Version, Digest   string
	Words, Raw, Types int
	Shards            []elevenShard
}

func elevenCode(p *wideOrder) (x uint64) {
	for i := 1; i < 11; i++ {
		x |= uint64(p.down[i]) << (i * (i - 1) / 2)
	}
	return
}

func elevenDecode(x uint64) (p wideOrder) {
	for i := 1; i < 11; i++ {
		p.add(i, uint16(x>>(i*(i-1)/2))&(1<<i-1))
	}
	return
}

func elevenPrefix(p *wideOrder) (key uint32) {
	for i := range 8 {
		key |= uint32(bits.OnesCount16(p.down[i])) << (4 * i)
	}
	return
}

func readElevenManifest(t *testing.T) elevenManifest {
	var m elevenManifest
	raw, err := os.ReadFile(filepath.Join(elevenDir, "manifest.json"))
	if err != nil {
		t.Fatal(err)
	}
	if err = json.Unmarshal(raw, &m); err != nil {
		t.Fatal(err)
	}
	if m.Version != elevenManifestVersion || m.Raw != elevenRawWords || m.Types != elevenCoreTypes || m.Words != 81417546 {
		t.Fatal("manifest control totals", m.Version, m.Words, m.Raw, m.Types)
	}
	count := 0
	var prev elevenShard
	for j, s := range m.Shards {
		if s.ID != j || s.Begin != count || s.Count <= 0 || s.Count > elevenBlock || s.First > s.Last ||
			(j > 0 && (s.Prefix < prev.Prefix || (s.Prefix == prev.Prefix && s.First <= prev.Last))) {
			t.Fatal("invalid manifest partition", j)
		}
		count += s.Count
		prev = s
	}
	if count != m.Types {
		t.Fatal("manifest size")
	}
	f, err := os.Open(filepath.Join(elevenDir, "cores.bin"))
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	hash := sha256.New()
	size, err := io.Copy(hash, f)
	if err != nil || size != int64(count)*8 || hex.EncodeToString(hash.Sum(nil)) != m.Digest {
		t.Fatal("canonical-word file digest or length", size, err)
	}
	return m
}

func TestElevenManifest(t *testing.T) {
	protectProcess(1, 3)
	callWin("SetProcessAffinityMask", processHandle, uintptr(1)<<*quotientCPU)
	if _, err := os.Stat(filepath.Join(elevenDir, "manifest.json")); err == nil {
		m := readElevenManifest(t)
		fmt.Printf("manifest replay shards=%d digest=%s\n", len(m.Shards), m.Digest)
		return
	}
	start := time.Now()
	if err := os.MkdirAll(elevenDir, 0755); err != nil {
		t.Fatal(err)
	}
	bins := make(map[uint32][]uint64)
	m := elevenManifest{Version: elevenManifestVersion}
	m.Words = streamCores(11, func(p *wideOrder) {
		if goodDeletions(p, 11) == 0 {
			return
		}
		k := elevenPrefix(p)
		bins[k] = append(bins[k], elevenCode(p))
		m.Raw++
	})
	if m.Raw != elevenRawWords {
		t.Fatal("raw count", m.Raw)
	}
	keys := make([]uint32, 0, len(bins))
	for k := range bins {
		keys = append(keys, k)
	}
	slices.Sort(keys)
	file, err := os.CreateTemp(elevenDir, "cores-*.tmp")
	if err != nil {
		t.Fatal(err)
	}
	tmp := file.Name()
	defer os.Remove(tmp)
	hash := sha256.New()
	out := bufio.NewWriterSize(io.MultiWriter(file, hash), 1<<20)
	for _, k := range keys {
		row := bins[k]
		delete(bins, k)
		slices.Sort(row)
		heads := make(map[uint64]int)
		// Reuse the consumed front of the sorted input for representatives.
		count := 0
		var next []int32
		for _, x := range row {
			p := elevenDecode(x)
			key := coreFingerprint(&p, 11)
			head := heads[key]
			seen := false
			for j := head; j != 0; j = int(next[j-1]) {
				q := elevenDecode(row[j-1])
				if wideIso(&p, &q, 11) {
					seen = true
					break
				}
			}
			if seen {
				continue
			}
			row[count] = x
			next = append(next, int32(head))
			count++
			heads[key] = count
		}
		for i := 0; i < count; i += elevenBlock {
			end := min(count, i+elevenBlock)
			m.Shards = append(m.Shards, elevenShard{len(m.Shards), k, m.Types, end - i, row[i], row[end-1]})
			m.Types += end - i
		}
		var b [8]byte
		for _, x := range row[:count] {
			binary.LittleEndian.PutUint64(b[:], x)
			if _, err = out.Write(b[:]); err != nil {
				t.Fatal(err)
			}
		}
	}
	if m.Types != elevenCoreTypes {
		t.Fatal("independent eleven-count mismatch", m.Types)
	}
	if err = out.Flush(); err != nil {
		t.Fatal(err)
	}
	if err = file.Sync(); err != nil {
		t.Fatal(err)
	}
	if err = file.Close(); err != nil {
		t.Fatal(err)
	}
	m.Digest = hex.EncodeToString(hash.Sum(nil))
	if err = os.Rename(tmp, filepath.Join(elevenDir, "cores.bin")); err != nil {
		t.Fatal(err)
	}
	js, err := json.Marshal(m)
	if err != nil {
		t.Fatal(err)
	}
	manifestTmp := filepath.Join(elevenDir, "manifest.pending")
	if err = os.WriteFile(manifestTmp, js, 0644); err != nil {
		t.Fatal(err)
	}
	if err = os.Rename(manifestTmp, filepath.Join(elevenDir, "manifest.json")); err != nil {
		t.Fatal(err)
	}
	check := readElevenManifest(t)
	fmt.Printf("manifest words=%d raw=%d types=%d prefixes=%d shards=%d bytes=%d digest=%s seconds=%.2f peakMiB=%d\n", m.Words, m.Raw, m.Types, len(keys), len(check.Shards), 8*m.Types, m.Digest, time.Since(start).Seconds(), memNow().peakPagefile>>20)
}
