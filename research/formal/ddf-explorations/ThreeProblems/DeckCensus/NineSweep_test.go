// Bounded, resumable all-height fourteen-point sweep in native Windows Go.
package main

import (
	"bufio"
	"compress/gzip"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"math/bits"
	"os"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

var sweepPath = flag.String("sweepFile", "", "durable output checkpoint")
var sweepCap = flag.Int("sweepGiB", 6, "Windows job commit cap")
var sweepSec = flag.Int("sweepSeconds", 60, "hard wall-clock cap including initialization")
var sweepJobs = flag.Int("sweepJobs", 0, "cap on new completed jobs, zero uses the time cap")
var sweepOrder = flag.String("sweepOrder", "middle", "middle or small")
var sweepOnly = flag.Uint64("sweepOnly", 0, "one exact scheduled job for independent replay")
var sweepAffinity = flag.Uint64("sweepAffinity", 0, "optional mask selecting exactly the requested number of logical processors")
var sweepRules = flag.Int("sweepRules", 2, "structural comparison rules, preserved on each completed part")

const sweepVersion = "fourteen-nine-1"
const sourceDigest = "5b1e4bd334771f68ba1b627e2a741cda7ffce9a529d20956f77fba213ec59701"

type sweepUnit struct {
	id, estimate, density uint64
	score                 int
}

func intersectsPilot(key uint64, h int, pilots []string) bool {
	for _, s := range pilots {
		same := true
		for j := range min(h, len(s)) {
			if int((key>>(4*j))&15) != strings.IndexByte("0123456789abcdef", s[j]) {
				same = false
				break
			}
		}
		if same {
			return true
		}
	}
	return false
}

func sweepManifest() (map[uint64]sweepUnit, string) {
	f, e := os.Open("ThirteenCounts.jsonl.gz")
	if e != nil {
		panic(e)
	}
	defer f.Close()
	z, e := gzip.NewReader(f)
	if e != nil {
		panic(e)
	}
	defer z.Close()
	digest := sha256.New()
	input := bufio.NewScanner(io.TeeReader(z, digest))
	file, e := os.ReadFile("NinePilotJobs.txt")
	if e != nil {
		panic(e)
	}
	var pilots []string
	for _, s := range strings.Split(string(file), "\n") {
		s = strings.TrimSpace(s)
		if s != "" && s[0] != '#' {
			pilots = append(pilots, s)
		}
	}
	m := make(map[uint64]sweepUnit)
	for input.Scan() {
		var p completed
		if e = json.Unmarshal(input.Bytes(), &p); e != nil {
			panic(e)
		}
		h := int(p.Job >> 56)
		prefix := p.Job & ((uint64(1) << 56) - 1)
		target := h
		for _, t := range []uint64{300000, 4000000, 24000000} {
			if p.Count.Raw >= t {
				target++
			}
		}
		target = min(14, target)
		var add func(uint64, int, uint64)
		add = func(key uint64, depth int, est uint64) {
			last := int((key >> (4 * (depth - 1))) & 15)
			if depth < target {
				for d := last; d <= depth; d++ {
					add(key|uint64(d)<<(4*depth), depth+1, est/uint64(depth-last+1))
				}
				return
			}
			lo := 0
			for lo < depth && (key>>(4*lo))&15 == 0 {
				lo++
			}
			score := 0
			if intersectsPilot(key, depth, pilots) {
				score += 64
			}
			if lo < 2 {
				score += 32
			}
			if last < lo+2 {
				score += 16
			}
			if lo < 3 || lo > 5 {
				score += 8
			}
			density := p.Count.Types * 1000 / max(uint64(1), p.Count.Raw)
			if density < 250 {
				score += 4
			}
			id := key | uint64(depth)<<56
			if _, ok := m[id]; ok {
				panic("duplicate in manifest")
			}
			m[id] = sweepUnit{id, est, density, score}
		}
		add(prefix, h, p.Count.Types)
	}
	if e = input.Err(); e != nil {
		panic(e)
	}
	if hex.EncodeToString(digest.Sum(nil)) != sourceDigest {
		panic("unexpected thirteen-point archive")
	}
	ids := make([]uint64, 0, len(m))
	for id := range m {
		ids = append(ids, id)
	}
	slices.Sort(ids)
	hash := sha256.New()
	for _, id := range ids {
		var b [8]byte
		binary.BigEndian.PutUint64(b[:], id)
		hash.Write(b[:])
	}
	return m, hex.EncodeToString(hash.Sum(nil))
}

type sweepNumbers struct {
	Raw, Kept, Types, Restored, Removable, SmallComponents, HeightTwo, OneMiddle, Ordinal, Tall, TwoChain uint64
	Candidates, Moment, Block, Star, Flag, Eight, Nine, Hits, OrientedPrefixes                            uint64
}

func numbers(s pilotStats) sweepNumbers {
	return sweepNumbers{s.raw, s.kept, s.types, s.restored, s.easy, s.small,
		s.heightTwo, s.oneMiddle, s.ordinal, s.tall, s.twoChain, s.candidates, s.moment, s.block, s.star, s.flag, s.eight, s.nine, s.hits, s.orientedPrefixes}
}

type sweepRecord struct {
	Version, Manifest                    string
	Job                                  uint64
	Count                                sweepNumbers
	Witnesses                            [][2][16]uint16
	Seconds                              float64
	Rules                                int `json:",omitempty"`
	ComparableMiddle, IncomparableMiddle uint64
}

func TestNineSweep(t *testing.T) {
	started := time.Now()
	workers, capGiB, seconds := *nineWorkers, *sweepCap, *sweepSec
	if *sweepRules != 1 && *sweepRules != 2 {
		t.Fatal("invalid structural rules")
	}
	if workers < 1 || workers > 16 || capGiB < 2 || capGiB > 12 || seconds < 10 || seconds > 86400 || *sweepJobs < 0 || *nineRows < 1000 || *sweepPath == "" || (*sweepOrder != "middle" && *sweepOrder != "small") {
		t.Fatal("invalid sweep limits")
	}
	if uint64(*nineRows)*24*uint64(workers) > uint64(capGiB)<<29 {
		t.Fatal("record buffers exceed half the memory budget")
	}
	protectProcess(workers, capGiB)
	if *sweepAffinity != 0 {
		if bits.OnesCount64(*sweepAffinity) != workers {
			t.Fatal("processor mask and worker count differ")
		}
		callWin("SetProcessAffinityMask", processHandle, uintptr(*sweepAffinity))
	}
	var stop atomic.Bool
	hard := time.AfterFunc(time.Duration(seconds)*time.Second, func() {
		fmt.Println("HARD-CAP completed jobs remain in the synchronized checkpoint")
		os.Exit(75)
	})
	defer hard.Stop()
	soft := time.AfterFunc(time.Duration(seconds-min(10, max(3, seconds/12)))*time.Second, func() { stop.Store(true) })
	defer soft.Stop()
	manifest, hash := sweepManifest()
	f, e := os.OpenFile(*sweepPath, os.O_RDWR|os.O_CREATE, 0644)
	if e != nil {
		t.Fatal(e)
	}
	defer f.Close()
	lockCheckpoint(f)
	seen := make(map[uint64]bool)
	rd := bufio.NewReader(f)
	var offset int64
	var allTypes, hits uint64
	for {
		line, err := rd.ReadString('\n')
		if err == io.EOF {
			if len(line) > 0 {
				if err = f.Truncate(offset); err != nil {
					t.Fatal(err)
				}
			}
			break
		}
		if err != nil {
			t.Fatal(err)
		}
		var c sweepRecord
		if err = json.Unmarshal([]byte(line), &c); err != nil {
			t.Fatal(err)
		}
		if _, ok := manifest[c.Job]; !ok || seen[c.Job] || c.Version != sweepVersion || c.Manifest != hash {
			t.Fatal("incompatible checkpoint")
		}
		seen[c.Job] = true
		allTypes += c.Count.Types
		hits += c.Count.Hits
		offset += int64(len(line))
	}
	if _, e = f.Seek(0, io.SeekEnd); e != nil {
		t.Fatal(e)
	}
	var remaining []sweepUnit
	for id, u := range manifest {
		if !seen[id] && (*sweepOnly == 0 || id == *sweepOnly) {
			remaining = append(remaining, u)
		}
	}
	if *sweepOnly != 0 {
		if _, ok := manifest[*sweepOnly]; !ok {
			t.Fatal("unknown requested job")
		}
	}
	dist := func(v uint64) uint64 {
		if v >= 60000 {
			return v - 60000
		}
		return 60000 - v
	}
	slices.SortFunc(remaining, func(a, b sweepUnit) int {
		if *sweepOrder == "middle" {
			if a.score != b.score {
				return a.score - b.score
			}
			x, y := dist(a.estimate), dist(b.estimate)
			if x < y {
				return -1
			}
			if x > y {
				return 1
			}
		} else {
			if a.estimate < b.estimate {
				return -1
			}
			if a.estimate > b.estimate {
				return 1
			}
		}
		if a.id < b.id {
			return -1
		}
		if a.id > b.id {
			return 1
		}
		return 0
	})
	if *sweepJobs > 0 {
		remaining = remaining[:min(len(remaining), *sweepJobs)]
	}
	fmt.Printf("START version=%s manifest=%s all=%d resumed=%d selected=%d workers=%d rows=%d capGiB=%d hardSeconds=%d\n", sweepVersion, hash, len(manifest), len(seen), len(remaining), workers, *nineRows, capGiB, seconds)
	if len(remaining) == 0 {
		return
	}
	base := pilotCatalogue()
	initWeights(9)
	seedMap := make(map[uint64][]int)
	for i, s := range seeds {
		seedMap[s.degree] = append(seedMap[s.degree], i)
	}
	queue := make(chan sweepUnit, len(remaining))
	for _, u := range remaining {
		queue <- u
	}
	close(queue)
	out := make(chan sweepRecord, workers)
	var wg sync.WaitGroup
	for range min(workers, len(remaining)) {
		wg.Add(1)
		go func() {
			defer wg.Done()
			proj := nineProjector{}
			proj.setup(base, 14)
			rows := make([]pilotRecord, 0, *nineRows)
			for u := range queue {
				if stop.Load() {
					return
				}
				begin := time.Now()
				prefix := u.id & ((uint64(1) << 56) - 1)
				ids, ok := seedMap[prefix&((1<<36)-1)]
				if !ok {
					panic("unknown seed bucket")
				}
				w := pilotJob{n: 14, length: int(u.id >> 56), prefix: prefix, rows: rows[:0], projector: &proj,
					sweep: true, nextShapes: *sweepRules >= 2, stop: &stop, seedIDs: ids}
				s, _ := w.solve()
				if stop.Load() {
					return
				}
				out <- sweepRecord{Version: sweepVersion, Manifest: hash, Job: u.id, Count: numbers(s), Witnesses: w.witnesses, Seconds: time.Since(begin).Seconds(), Rules: *sweepRules, ComparableMiddle: s.comparableMiddle, IncomparableMiddle: s.incomparableMiddle}
			}
		}()
	}
	go func() { wg.Wait(); close(out) }()
	finished := 0
	tick := time.NewTicker(45 * time.Second)
	defer tick.Stop()
	report := func(label string) {
		fmt.Printf("%s completed=%d/%d new=%d types=%d hits=%d seconds=%.2f peakMiB=%d\n", label, len(seen), len(manifest), finished, allTypes, hits, time.Since(started).Seconds(), memNow().peakPagefile>>20)
	}
	for out != nil {
		select {
		case c, ok := <-out:
			if !ok {
				out = nil
				continue
			}
			data, err := json.Marshal(c)
			if err != nil {
				t.Fatal(err)
			}
			if _, err = f.Write(append(data, '\n')); err != nil {
				t.Fatal(err)
			}
			if err = f.Sync(); err != nil {
				t.Fatal(err)
			}
			seen[c.Job] = true
			finished++
			allTypes += c.Count.Types
			hits += c.Count.Hits
			if c.Count.Hits > 0 {
				fmt.Printf("NINE-SWEEP-DISCOVERY job=%d witnesses=%v\n", c.Job, c.Witnesses)
			}
		case <-tick.C:
			report("PROGRESS")
		}
	}
	report("RESULT")
	if len(seen) == len(manifest) && allTypes != 1338193159771 {
		t.Fatal("published fourteen-point total mismatch")
	}
}
