package main

import (
	"bufio"
	"encoding/binary"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"math/bits"
	"os"
	"path/filepath"
	"slices"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

var elevenWorkers = flag.Int("elevenWorkers", 4, "one through four idle workers")
var elevenAffinity = flag.Uint64("elevenAffinity", 0, "optional affinity mask containing exactly elevenWorkers CPUs")
var elevenJobs = flag.Int("elevenJobs", 32, "maximum new complete prefix shards; zero means all")
var elevenSeconds = flag.Int("elevenSeconds", 300, "soft time budget in seconds")
var elevenOnly = flag.Int("elevenOnly", -1, "single exact shard ID for independent replay")
var elevenCheckpoint = flag.String("elevenCheckpoint", "census-v1.jsonl", "simple checkpoint filename under the eleven-class workspace")
var indexedEleven = flag.Bool("indexedEleven", false, "use the complete eleven-core deletion postings")
var useSoleEleven = flag.Bool("soleEleven", false, "use the exhaustive list of sole eleven-deletion parents")
var elevenVerify = flag.Int("elevenVerify", -1, "replay a previously checkpointed shard before the run")

const elevenSearchVersion = "eleven-inverse-weight-1"

type elevenNums struct {
	Cores, Prior, Symbolic, Investigated                                   int64
	Order14, Order15, Compared14, Compared15                               int64
	Extensions, Eligible11, Eligible12, Eligible13, Eligible14, Eligible15 int64
	KeyPairs, MomentPairs, FullPairs                                       int64
	TaggedCandidates                                                       int64
	SoleSkipped, DualPairs                                                 int64
}

type elevenResult struct {
	Version, Manifest string
	Method            string `json:",omitempty"`
	Shard, Count      int
	Numbers           elevenNums
	Seconds           float64
}
type elevenKernel struct {
	f      *fewState
	ten    tenLookup
	eleven *elevenPostings
	sole   *monoLevel
}
type elevenWorker struct {
	library    *elevenKernel
	allowed    []bool
	tenAllowed []bool
}

func (w *elevenWorker) support(p *wideOrder, n int) []int {
	ids := make([]int, 0, 55)
	add := func(j int) {
		if !w.allowed[j] {
			w.allowed[j] = true
			ids = append(ids, j)
		}
	}
	good := goodDeletions(p, n)
	for v := range n {
		var q wideOrder
		k := n - 1
		if good&(1<<v) != 0 {
			q = removeVertex(p, n, v)
		} else {
			q, k = twinQuotient(p, (uint16(1<<n)-1)&^(1<<v))
		}
		switch k {
		case 9:
			j := w.library.f.nine.find(&q, 9, coreFingerprint(&q, 9))
			if j < 0 {
				panic("unknown nine point deletion")
			}
			add(j)
		case 10:
			lev := &w.library.f.level[10]
			j := lev.find(&q, 10, coreFingerprint(&q, 10))
			if j < 0 {
				panic("unknown ten point deletion")
			}
			for _, id := range w.library.f.sets[lev.data[j].anchor] {
				if id == 0 {
					break
				}
				add(int(id) - 1)
			}
		}
	}
	return ids
}

type weightedCore struct {
	p     *wideOrder
	k     int
	group []twinWord
}

func (w *elevenWorker) solve(t *testing.T, p *wideOrder, s *elevenNums) {
	f := w.library.f
	s.Cores++
	rootGroup := wideAut(p, 11)
	s.Order14 += int64(orbitCount(rootGroup, 14, 11))
	s.Order15 += int64(orbitCount(rootGroup, 15, 11))
	ids := w.support(p, 11)
	defer func() {
		for _, j := range ids {
			w.allowed[j] = false
		}
	}()
	prior := len(ids) <= 6
	if !prior && len(ids) <= 10 {
		var set fewSet
		for _, j := range ids {
			set.add(j + 1)
		}
		_, prior = f.id[set]
	}
	if prior {
		s.Prior++
		return
	}
	s.Investigated++
	var levels [16]monoLevel
	var tenIDs []int32
	for _, j := range ids {
		for _, q := range w.library.ten.byRare[j+1] {
			c := &f.level[10].data[q]
			ok := true
			for _, v := range f.sets[c.anchor] {
				if v == 0 {
					break
				}
				if !w.allowed[v-1] {
					ok = false
					break
				}
			}
			if ok {
				levels[10].insert(&c.p, 10, 0)
				tenIDs = append(tenIDs, q)
			}
		}
	}
	start := 11
	if posts := w.library.eleven; posts != nil {
		start = 12
		for _, j := range tenIDs {
			w.tenAllowed[j] = true
		}
		for _, j := range tenIDs {
			for _, entry := range posts.entries[posts.offset[j]:posts.offset[j+1]] {
				if !w.tenAllowed[entry.a] || !w.tenAllowed[entry.b] {
					continue
				}
				s.TaggedCandidates++
				q := elevenDecode(entry.word)
				if eligibleFixed(&q, 11, &levels, &f.nine, w.allowed) {
					levels[11].insert(&q, 11, 0)
				}
			}
		}
		for _, j := range tenIDs {
			w.tenAllowed[j] = false
		}
	}
	for k := start; k <= 15; k++ {
		if k == 12 && w.library.sole != nil && len(levels[11].data) == 1 {
			h := &levels[11].data[0].p
			if w.library.sole.find(h, 11, coreFingerprint(h, 11)) < 0 {
				s.SoleSkipped++
				break
			}
		}
		for _, parent := range levels[k-1].data {
			onePointExtensions(&parent.p, k-1, func(q *wideOrder) {
				s.Extensions++
				if eligibleFixed(q, k, &levels, &f.nine, w.allowed) {
					levels[k].insert(q, k, 0)
				}
			})
		}
	}
	s.Eligible11 += int64(len(levels[11].data))
	s.Eligible12 += int64(len(levels[12].data))
	s.Eligible13 += int64(len(levels[13].data))
	s.Eligible14 += int64(len(levels[14].data))
	s.Eligible15 += int64(len(levels[15].data))
	root := levels[11].find(p, 11, coreFingerprint(p, 11))
	if root < 0 {
		t.Fatal("target missing from inverse search")
	}
	members := []weightedCore{{p, 11, rootGroup}}
	for k := 11; k <= 15; k++ {
		for j := range levels[k].data {
			if k == 11 && j == root {
				continue
			}
			q := &levels[k].data[j].p
			// Every allowed type is in the target set. A strictly smaller
			// support is independently distinguishable before weighting.
			seen := make(map[int]bool, len(ids))
			for sub := 0; sub < 1<<k && len(seen) < len(ids); sub++ {
				if bits.OnesCount(uint(sub)) != 9 || !twinFreeOn(q, uint16(sub)) {
					continue
				}
				h := inducedCore(q, uint16(sub))
				v := f.nine.find(&h, 9, coreFingerprint(&h, 9))
				if v < 0 || !w.allowed[v] {
					t.Fatal("wrong nine-card support among admitted cores")
				}
				seen[v] = true
			}
			if len(seen) == len(ids) {
				members = append(members, weightedCore{q, k, wideAut(q, k)})
			}
		}
	}
	symbolic := len(members) == 1 && len(rootGroup) == 1 && uniqueProductRank(p, 11) == 11
	if symbolic {
		s.Symbolic++
		return
	}
	for b := range 2 {
		n := 14 + b
		table := make(map[monoKey][]monoWeighted)
		var counts monoWeightStats
		for _, m := range members {
			if m.k <= n {
				monoAssignments(t, m.p, m.k, n, m.group, false, table, &counts)
			}
		}
		if b == 0 {
			s.Compared14 += int64(counts.types)
		} else {
			s.Compared15 += int64(counts.types)
		}
		s.KeyPairs += int64(counts.keyTies)
		s.MomentPairs += int64(counts.momentTies)
		s.FullPairs += int64(counts.laterTies)
		s.DualPairs += int64(counts.dualTies)
	}
}

func TestElevenCensus(t *testing.T) {
	n := *elevenWorkers
	if n < 1 || n > 4 || *elevenJobs < 0 || *elevenSeconds < 10 || *elevenSeconds > 86400 || filepath.Base(*elevenCheckpoint) != *elevenCheckpoint || *elevenCheckpoint == "" {
		t.Fatal("invalid census limits")
	}
	protectProcess(n, 4)
	if *elevenAffinity != 0 {
		if bits.OnesCount64(*elevenAffinity) != n {
			t.Fatal("affinity and concurrent worker count differ")
		}
		callWin("SetProcessAffinityMask", processHandle, uintptr(*elevenAffinity))
	}
	start := time.Now()
	m := readElevenManifest(t)
	data, err := os.Open(filepath.Join(elevenDir, "cores.bin"))
	if err != nil {
		t.Fatal(err)
	}
	defer data.Close()
	dest, err := os.OpenFile(filepath.Join(elevenDir, *elevenCheckpoint), os.O_CREATE|os.O_RDWR, 0644)
	if err != nil {
		t.Fatal(err)
	}
	defer dest.Close()
	lockCheckpoint(dest)
	past := make(map[int]bool)
	var reference *elevenResult
	reader := bufio.NewReader(dest)
	var offset int64
	for {
		line, e := reader.ReadBytes('\n')
		if e == io.EOF {
			if len(line) > 0 {
				if e = dest.Truncate(offset); e != nil {
					t.Fatal(e)
				}
			}
			break
		}
		if e != nil {
			t.Fatal(e)
		}
		var r elevenResult
		if e = json.Unmarshal(line, &r); e != nil {
			t.Fatal(e)
		}
		if r.Version != elevenSearchVersion || r.Manifest != m.Digest || r.Shard < 0 || r.Shard >= len(m.Shards) ||
			past[r.Shard] || r.Count != m.Shards[r.Shard].Count || r.Numbers.Cores != int64(r.Count) || r.Numbers.FullPairs != 0 {
			t.Fatal("bad checkpoint", r.Shard)
		}
		past[r.Shard] = true
		if r.Shard == *elevenVerify {
			v := r
			reference = &v
		}
		offset += int64(len(line))
	}
	if _, err = dest.Seek(offset, io.SeekStart); err != nil {
		t.Fatal(err)
	}
	var jobs []int
	for id := range m.Shards {
		if !past[id] && (*elevenOnly < 0 || *elevenOnly == id) {
			jobs = append(jobs, id)
		}
	}
	slices.SortFunc(jobs, func(a, b int) int {
		x, y := mix(uint64(a+20261207)), mix(uint64(b+20261207))
		if x < y {
			return -1
		}
		if x > y {
			return 1
		}
		return a - b
	})
	if *elevenJobs > 0 && len(jobs) > *elevenJobs {
		jobs = jobs[:*elevenJobs]
	}
	fmt.Printf("eleven version=%s manifest=%s scheduled=%d completeBefore=%d allShards=%d workers=%d\n", elevenSearchVersion, m.Digest, len(jobs), len(past), len(m.Shards), n)
	if len(jobs) == 0 {
		return
	}
	*fewCap = 10
	f := fewState{id: make(map[fewSet]int)}
	f.collectTen()
	index := buildTenIndex(&f)
	lib := elevenKernel{f: &f, ten: makeTenLookup(&f, &index)}
	// The worker only reads the order catalog, support identifiers and rare
	// postings. The full superset index can be reclaimed after setup.
	index = tenIndex{}
	method := "extension"
	if *indexedEleven {
		lib.eleven = loadElevenPostings(t, &m, &f)
		method = "deletion-index"
	}
	if *useSoleEleven {
		if !*indexedEleven {
			t.Fatal("sole-deletion mode requires the indexed eleven-catalog")
		}
		js, e := os.ReadFile(filepath.Join(elevenDir, "sole-eleven.json"))
		if os.IsNotExist(e) {
			js, e = os.ReadFile("ElevenSole.json")
		}
		if e != nil || !validSoleData(js) {
			t.Fatal("critical-parent certificate", e)
		}
		var v soleEleven
		if e = json.Unmarshal(js, &v); e != nil {
			t.Fatal(e)
		}
		if v.Version != soleElevenVersion || v.Words != 2098841672 || len(v.Parents) == 0 || len(v.Children) < len(v.Parents) {
			t.Fatal("sole-deletion data controls")
		}
		parents := soleParentLevel(&v)
		lib.sole = &parents
		method = "deletion-index-and-sole-parents"
	}
	if *elevenVerify >= 0 {
		if reference == nil {
			t.Fatal("reference shard missing from checkpoint")
		}
		sh := m.Shards[reference.Shard]
		raw := make([]byte, 8*sh.Count)
		if _, e := data.ReadAt(raw, int64(8*sh.Begin)); e != nil {
			t.Fatal(e)
		}
		w := elevenWorker{library: &lib, allowed: make([]bool, len(f.nine.data)), tenAllowed: make([]bool, len(f.level[10].data))}
		var check elevenNums
		then := time.Now()
		for i := range sh.Count {
			p := elevenDecode(binary.LittleEndian.Uint64(raw[8*i:]))
			w.solve(t, &p, &check)
		}
		old := reference.Numbers
		actual := check
		old.Extensions, old.TaggedCandidates, old.SoleSkipped = 0, 0, 0
		actual.Extensions, actual.TaggedCandidates, actual.SoleSkipped = 0, 0, 0
		if old != actual {
			t.Fatal("independent kernel disagreement", sh.ID, old, actual)
		}
		fmt.Printf("verified prior shard=%d cores=%d priorSeconds=%.3f replaySeconds=%.3f tags=%d extensions=%d soleSkips=%d\n", sh.ID, sh.Count, reference.Seconds, time.Since(then).Seconds(), check.TaggedCandidates, check.Extensions, check.SoleSkipped)
	}
	fmt.Printf("shared tenTypes=%d nineTypes=%d readySeconds=%.2f peakMiB=%d\n", len(f.level[10].data), len(f.nine.data), time.Since(start).Seconds(), memNow().peakPagefile>>20)
	deadline := start.Add(time.Duration(*elevenSeconds) * time.Second)
	var next atomic.Int64
	results := make(chan elevenResult, n)
	var wg sync.WaitGroup
	for range n {
		wg.Add(1)
		go func() {
			defer wg.Done()
			w := elevenWorker{library: &lib, allowed: make([]bool, len(f.nine.data))}
			if lib.eleven != nil {
				w.tenAllowed = make([]bool, len(f.level[10].data))
			}
			for !t.Failed() && time.Now().Before(deadline) {
				at := int(next.Add(1)) - 1
				if at >= len(jobs) {
					return
				}
				sh := m.Shards[jobs[at]]
				raw := make([]byte, 8*sh.Count)
				if _, e := data.ReadAt(raw, int64(8*sh.Begin)); e != nil {
					t.Error(e)
					return
				}
				r := elevenResult{Version: elevenSearchVersion, Manifest: m.Digest, Method: method, Shard: sh.ID, Count: sh.Count}
				then := time.Now()
				var prev uint64
				for i := range sh.Count {
					word := binary.LittleEndian.Uint64(raw[8*i:])
					p := elevenDecode(word)
					if elevenPrefix(&p) != sh.Prefix || i > 0 && word <= prev || i == 0 && word != sh.First || i+1 == sh.Count && word != sh.Last {
						t.Error("shard payload", sh.ID)
						return
					}
					prev = word
					w.solve(t, &p, &r.Numbers)
					if t.Failed() {
						return
					}
				}
				r.Seconds = time.Since(then).Seconds()
				results <- r
			}
		}()
	}
	go func() { wg.Wait(); close(results) }()
	newJobs, cores := 0, int64(0)
	workerSeconds := 0.0
	for r := range results {
		if err = json.NewEncoder(dest).Encode(r); err != nil {
			t.Fatal(err)
		}
		if err = dest.Sync(); err != nil {
			t.Fatal(err)
		}
		newJobs++
		cores += r.Numbers.Cores
		workerSeconds += r.Seconds
		if newJobs == 1 || newJobs%200 == 0 {
			fmt.Printf("eleven progress newJobs=%d cores=%d elapsed=%.1f workerSeconds=%.2f peakMiB=%d\n", newJobs, cores, time.Since(start).Seconds(), workerSeconds, memNow().peakPagefile>>20)
		}
	}
	fmt.Printf("eleven completed newJobs=%d cores=%d completeTotal=%d elapsed=%.2f workerSeconds=%.2f peakMiB=%d\n", newJobs, cores, len(past)+newJobs, time.Since(start).Seconds(), workerSeconds, memNow().peakPagefile>>20)
}
