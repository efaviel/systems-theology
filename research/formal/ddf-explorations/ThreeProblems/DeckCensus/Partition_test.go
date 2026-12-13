// Native Windows executable built by Partition.ps1 with go test -c.
package main

import (
	"bufio"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"math/bits"
	"os"
	"runtime"
	"runtime/debug"
	"slices"
	"sync"
	"syscall"
	"testing"
	"time"
	"unsafe"
)

var partN = flag.Int("partN", 11, "interior size")
var partK = flag.Int("partK", 6, "deck size")
var partDepth = flag.Int("depth", 9, "initial sorted past-degree prefix size")
var partWorkers = flag.Int("threads", 14, "worker count and logical processor limit")
var partRows = flag.Int("rows", 3000000, "maximum records in each worker")
var partRam = flag.Int("ramGiB", 12, "absolute Windows job process commit cap in GiB")
var partDir = flag.String("checkpoint", "", "directory for completed shard summaries")
var partSample = flag.Int("sample", 1, "run one reproducible hash-selected shard in this many")
var partSalt = flag.Int("salt", 0, "sampling salt")
var partWeights = flag.String("parentCounts", "", "completed previous-size degree-prefix census for scheduling")
var partOnly = flag.Uint64("onlyJob", 0, "replay one scheduled degree shard")

var winKernel = syscall.NewLazyDLL("kernel32.dll")
var winMemory = syscall.NewLazyDLL("psapi.dll").NewProc("GetProcessMemoryInfo")
var processHandle, jobHandle uintptr

type basicLimits struct {
	processTime, jobTime int64
	flags                uint32
	minSet, maxSet       uintptr
	active               uint32
	affinity             uintptr
	priority, scheduling uint32
}
type extendedLimits struct {
	basic                                    basicLimits
	io                                       [6]uint64
	processCap, jobCap, peakProcess, peakJob uintptr
}
type processMemory struct {
	size, faults                                                                                 uint32
	peakSet, resident, peakPaged, paged, peakNonpaged, nonpaged, pagefile, peakPagefile, private uintptr
}

func callWin(name string, args ...uintptr) uintptr {
	value, _, err := winKernel.NewProc(name).Call(args...)
	if value == 0 {
		panic(fmt.Sprintf("%s: %v", name, err))
	}
	return value
}
func protectProcess(threads, capGB int) {
	if runtime.GOARCH != "amd64" || runtime.GOOS != "windows" {
		panic("requires native Windows amd64")
	}
	if threads < 1 || threads > 16 || capGB < 1 || capGB > 18 {
		panic("resource setting out of range")
	}
	processHandle = callWin("GetCurrentProcess")
	jobHandle = callWin("CreateJobObjectW", 0, 0)
	lim := extendedLimits{processCap: uintptr(capGB) << 30, jobCap: uintptr(capGB) << 30}
	lim.basic.flags = 0x100 | 0x200
	if unsafe.Sizeof(lim) != 144 {
		panic("unexpected JOBOBJECT_EXTENDED_LIMIT_INFORMATION layout")
	}
	callWin("SetInformationJobObject", jobHandle, 9, uintptr(unsafe.Pointer(&lim)), unsafe.Sizeof(lim))
	callWin("AssignProcessToJobObject", jobHandle, processHandle)
	callWin("SetPriorityClass", processHandle, 0x40)
	var mask uintptr
	for i := range threads {
		mask |= 1 << (2 * i)
	}
	callWin("SetProcessAffinityMask", processHandle, mask)
	runtime.GOMAXPROCS(threads)
	debug.SetMemoryLimit(int64(capGB) * 3 / 4 << 30)
}
func memNow() processMemory {
	var m processMemory
	m.size = uint32(unsafe.Sizeof(m))
	ok, _, err := winMemory.Call(processHandle, uintptr(unsafe.Pointer(&m)), unsafe.Sizeof(m))
	if ok == 0 {
		panic(err)
	}
	return m
}

// Take an exclusive lock outside the data range on the checkpoint
// handle itself. Status readers retain access to the actual records.
func lockCheckpoint(f *os.File) {
	ov := syscall.Overlapped{OffsetHigh: 0x7ffffffe}
	callWin("LockFileEx", f.Fd(), 3, 0, 1, 0, uintptr(unsafe.Pointer(&ov)))
}

const highFlag = uint64(1) << 63
const connectedFlag = uint64(1) << 62

type partNumbers struct {
	Raw, Kept, Types, Connected, Restored, Candidates, Strong, EqualDeck, Dual, Hits uint64
}

func (a *partNumbers) add(b partNumbers) {
	a.Raw += b.Raw
	a.Kept += b.Kept
	a.Types += b.Types
	a.Connected += b.Connected
	a.Restored += b.Restored
	a.Candidates += b.Candidates
	a.Strong += b.Strong
	a.EqualDeck += b.EqualDeck
	a.Dual += b.Dual
	a.Hits += b.Hits
}

var expectedTypes = [14]uint64{1, 1, 2, 5, 16, 63, 318, 2045, 16999, 183231, 2567284, 46749427, 1104891746, 33823827452}
var expectedConnected = [14]uint64{0, 1, 1, 3, 10, 44, 238, 1650, 14512, 163341, 2360719, 43944974, 1055019099, 32664984238}

const seedSize = 9

type seedInfo struct {
	code, degree uint64
	p            order
}

var seeds []seedInfo
var seedLen, seedBits int
var weightCmp, weightInc [14][14][14]uint64
var degreeTerm [14][14]uint64

func initWeights(k int) {
	for a := range 14 {
		for b := range 14 {
			degreeTerm[a][b] = mix(uint64(1 + 16*a + b))
			for c := range 14 {
				pow := func(z uint64) uint64 {
					w := uint64(1)
					for range k - 2 {
						w *= z
					}
					return w
				}
				z := uint64(0x19265afabf766e43) + 0x944bb00ad90fcd1f*uint64(a) +
					0x69bd01f50eac44eb*uint64(b) + 0x2f89326493af71c5*uint64(c)
				// The interval count itself is one of the five required globals.
				weightCmp[a][b][c] = pow(z) + mix(uint64(800+c))
				z = uint64(0x315266aefe91c3b9) + 0x512a5091563ee41b*uint64(a+b) +
					0xf38dc7ecd4756e2d*uint64(c)
				weightInc[a][b][c] = pow(z)
			}
		}
	}
}

type shardGen struct {
	p        order
	downSize [capN]uint8
	ideals   [1 << 12]uint16
}

func (g *shardGen) extendIdeals(i, count int, d uint16) int {
	next := count
	for _, e := range g.ideals[:count] {
		if d&^e == 0 {
			g.ideals[next] = e | (1 << i)
			next++
		}
	}
	return next
}
func nextTwin(i int, tw, prev, d uint16) uint16 {
	tw &^= d ^ (d << 1)
	if i > 0 && d == prev {
		tw |= 1 << i
	}
	return tw
}
func (g *shardGen) makeSeeds(i, count int, tw uint16, code, degree uint64) {
	if i == seedLen {
		seeds = append(seeds, seedInfo{code, degree, g.p})
		return
	}
	var prev uint16
	if i > 0 {
		prev = g.p.down[i-1]
	}
	for _, d := range g.ideals[:count] {
		a := bits.OnesCount16(d)
		b := bits.OnesCount16(prev)
		if a < b || (a == b && d < prev) || d&tw&^(d<<1) != 0 {
			continue
		}
		g.p.add(i, d)
		g.makeSeeds(i+1, g.extendIdeals(i, count, d), nextTwin(i, tw, prev, d),
			code|uint64(d)<<(i*(i-1)/2), degree|uint64(a)<<(4*i))
		g.p.remove(i, d)
	}
}

type partition struct {
	degree uint64
	depth  int
	// Additional subdivisions of the final invariant key, used only
	// if a complete degree sequence still exceeds the record limit.
	group     uint64
	groupBits int
}
type worker struct {
	gen          shardGen
	rows         []record
	numbers      partNumbers
	sh           partition
	findDeck     *exactCards
	scratch      [1 << 13]uint32
	cardA, cardB [1716]uint16
}

// Degrees of old vertices only change in their future coordinate.
// Intervals between old endpoints retain their sizes. Within each old
// pair the past sets remain fixed under adjoining a new maximal point.
func (g *shardGen) appendTerms(i int, d uint16, a int) (uint64, int) {
	score := degreeTerm[a][0]
	skew := a * (a - 1) / 2
	for x := 0; x < i; x++ {
		b := int(g.downSize[x])
		if d&(1<<x) != 0 {
			u := bits.OnesCount16(g.p.up[x])
			skew -= u
			score += degreeTerm[b][u+1] - degreeTerm[b][u] +
				weightCmp[b][a][bits.OnesCount16(g.p.up[x]&d)]
		} else {
			score += weightInc[b][a][bits.OnesCount16(g.p.down[x]&d)]
		}
	}
	return score, skew
}
func (w *worker) walk(i, count int, tw, minimal, maximal uint16, skew int, key, code uint64) bool {
	g := &w.gen
	prev := g.p.down[i-1]
	oldSize := int(g.downSize[i-1])
	want := -1
	if i < w.sh.depth {
		want = int((w.sh.degree >> (4 * i)) & 15)
	}
	shift := seedBits + i*(i-1)/2 - seedLen*(seedLen-1)/2
	tail := i+1 == *partN
	minCount := bits.OnesCount16(minimal)
	// Down-set D must touch each old component to connect the new point.
	var components [capN]uint16
	nc := 0
	if tail {
		rest := uint16(1<<i) - 1
		for rest != 0 {
			seen := rest & -rest
			todo := seen
			for todo != 0 {
				x := bits.TrailingZeros16(todo)
				todo &= todo - 1
				fresh := (g.p.down[x] | g.p.up[x]) &^ seen
				seen |= fresh
				todo |= fresh
			}
			components[nc] = seen
			nc++
			rest &^= seen
		}
	}
	for _, d := range g.ideals[:count] {
		a := bits.OnesCount16(d)
		if a < oldSize || (a == oldSize && d < prev) || (want >= 0 && a != want) || d&tw&^(d<<1) != 0 {
			continue
		}
		nextMin := minimal
		if d == 0 {
			nextMin |= 1 << i
		}
		nextMax := (maximal &^ d) | (1 << i)
		nextCode := code | uint64(d)<<shift
		if tail {
			w.numbers.Raw++
			lo := minCount
			if d == 0 {
				lo++
			}
			hi := bits.OnesCount16(nextMax)
			if lo > hi {
				continue
			}
			delta, addSkew := g.appendTerms(i, d, a)
			diff := skew + addSkew
			if lo == hi && diff < 0 {
				continue
			}
			label := mix(key + delta)
			if w.sh.groupBits > 0 && label>>(64-w.sh.groupBits) != w.sh.group {
				continue
			}
			w.numbers.Kept++
			if lo < hi || diff > 0 {
				nextCode |= highFlag
			}
			connected := d != 0
			if connected && nc > 1 {
				for _, c := range components[:nc] {
					if d&c == 0 {
						connected = false
						break
					}
				}
			}
			if connected {
				nextCode |= connectedFlag
			}
			if len(w.rows) == cap(w.rows) {
				return false
			}
			w.rows = append(w.rows, record{label, nextCode})
			continue
		}
		delta, addSkew := g.appendTerms(i, d, a)
		g.downSize[i] = uint8(a)
		g.p.add(i, d)
		ok := w.walk(i+1, g.extendIdeals(i, count, d), nextTwin(i, tw, prev, d), nextMin, nextMax,
			skew+addSkew, key+delta, nextCode)
		g.p.remove(i, d)
		if !ok {
			return false
		}
	}
	return true
}
func (w *worker) fromSeed(id int) bool {
	g := &w.gen
	g.p = order{}
	count, skew := 1, 0
	var tw, minimal, maximal uint16
	var key uint64
	raw := seeds[id].code
	for i := range seedLen {
		d := uint16(raw>>(i*(i-1)/2)) & ((1 << i) - 1)
		a := bits.OnesCount16(d)
		add, ds := g.appendTerms(i, d, a)
		key += add
		skew += ds
		var prev uint16
		if i > 0 {
			prev = g.p.down[i-1]
		}
		tw = nextTwin(i, tw, prev, d)
		count = g.extendIdeals(i, count, d)
		g.downSize[i] = uint8(a)
		g.p.add(i, d)
		if d == 0 {
			minimal |= 1 << i
		}
		maximal = (maximal &^ d) | (1 << i)
	}
	return w.walk(seedLen, count, tw, minimal, maximal, skew, key, uint64(id))
}
func decodePart(code uint64, n int) (p order) {
	id := code & ((1 << seedBits) - 1)
	p = seeds[id].p
	for i := seedLen; i < n; i++ {
		shift := seedBits + i*(i-1)/2 - seedLen*(seedLen-1)/2
		p.add(i, uint16(code>>shift)&((1<<i)-1))
	}
	return
}

// An independent strong key on the ambiguous group. The arguments use
// the support bound in Census.tex with both past and future marks.
func strongPart(p *order, n, k int) uint64 {
	var lo, hi [capN]uint64
	var result uint64
	for i := range n {
		a, b := uint64(bits.OnesCount16(p.down[i])), uint64(bits.OnesCount16(p.up[i]))
		lo[i] = 0x323c0b31cb48d65d*a + 0xa148402417b9f135*b
		hi[i] = 0x2fab6d33bbb11001*a + 0x4535fd3bc13749b9*b
		for j := 0; j < i; j++ {
			var z uint64
			if p.down[i]&(1<<j) != 0 {
				z = 0x2ac66067d5866c59 + lo[j] + hi[i] + 0x9205137844e46819*uint64(bits.OnesCount16(p.down[i]&p.up[j]))
			} else {
				z = 0x9cd2fbdf6c2c8d33 + lo[i] + lo[j] +
					0x451d49ad74e93a29*uint64(bits.OnesCount16(p.down[i]&p.down[j])) +
					0xe0004159cb73b375*uint64(bits.OnesCount16(p.up[i]&p.up[j]))
			}
			z2 := z * z
			switch k {
			case 4:
				result += z2
			case 5:
				result += z2 * z
			case 6:
				result += z2 * z2
			case 7:
				result += z2 * z2 * z
			case 8:
				result += z2 * z2 * z2
			default:
				panic("k")
			}
		}
	}
	return result
}

// The marked center x and unordered arms y,z use three vertices.
// Each factor of their linear mark introduces at most one more vertex.
// The arm expression is symmetric, including the intersection sizes.
func starPart(p *order, n, k int) uint64 {
	var mark [capN]uint64
	for i := range n {
		mark[i] = 853*uint64(bits.OnesCount16(p.down[i])) + 443*uint64(bits.OnesCount16(p.up[i]))
	}
	var total uint64
	for x := range n {
		for direction, arms := range [2]uint16{p.down[x], p.up[x]} {
			for a := arms; a != 0; a &= a - 1 {
				y := bits.TrailingZeros16(a)
				for b := a & (a - 1); b != 0; b &= b - 1 {
					z := bits.TrailingZeros16(b)
					v := 263 + 6337*uint64(direction) + 37*mark[x] + mark[y] + mark[z] +
						761*uint64(bits.OnesCount16(p.down[y]&p.down[z])) +
						859*uint64(bits.OnesCount16(p.up[y]&p.up[z]))
					t := v * v
					switch k {
					case 4:
						total += v
					case 5:
						total += t
					case 6:
						total += t * v
					case 7:
						total += t * t
					case 8:
						total += t * t * v
					}
				}
			}
		}
	}
	return total
}

// Build the target degree classes once per isomorphism comparison.
func partIso(p, q *order, n int) bool {
	var byDegree [256]uint16
	for j := range n {
		byDegree[16*bits.OnesCount16(q.down[j])+bits.OnesCount16(q.up[j])] |= 1 << j
	}
	var choices, mapping [capN]uint16
	for i := range n {
		choices[i] = byDegree[16*bits.OnesCount16(p.down[i])+bits.OnesCount16(p.up[i])]
		if choices[i] == 0 {
			return false
		}
	}
	var search func(int, uint16) bool
	search = func(i int, used uint16) bool {
		if i == n {
			return true
		}
		var wanted uint16
		for r := p.down[i]; r != 0; r &= r - 1 {
			wanted |= mapping[bits.TrailingZeros16(r)]
		}
		for c := choices[i] &^ used; c != 0; c &= c - 1 {
			if q.down[bits.TrailingZeros16(c)] == wanted {
				mapping[i] = c & -c
				if search(i+1, used|mapping[i]) {
					return true
				}
			}
		}
		return false
	}
	return search(0, 0)
}

// Stable exact class identifiers for the k-cards. Assign only triangular
// words actually encountered. The keys and representatives are compared
// exactly, so neither the interning order nor a hash collision affects
// the resulting equality of histograms.
type exactCards struct {
	mu            sync.Mutex
	id            map[uint32]uint16
	reps          map[uint64][]cardRep
	next          uint16
	index         []uint16
	classes       []uint64
	inside, final []projectStep
	compress      [64][64]uint8
}
type cardRep struct {
	p  order
	id uint16
}

type projectStep struct {
	parent, subset                     uint16
	vertex, shift, low, high, lowCount uint8
}

// Enumerate the topological labellings of each card representative and
// intern its full triangular matrix before starting worker goroutines.
// The prefix list covers every k-type since any such order can be
// extended by a chain of fresh greatest points through the seed size.
func (c *exactCards) makeIndex(n, k int) {
	if seedLen < k {
		return
	}
	width := k * (k - 1) / 2
	c.index = make([]uint16, 1<<width)
	c.classes = make([]uint64, allCounts[k]+1)
	entries := 0
	for _, seed := range seeds {
		word := uint32(seed.code) & ((1 << width) - 1)
		if c.index[word] != 0 {
			continue
		}
		p := unpack(uint64(word), k)
		c.next++
		id := c.next
		if int(id) > allCounts[k] {
			panic("overlapping or missing card class")
		}
		c.classes[id] = mix(uint64(id))
		var mapped [8]uint16
		var extend func(int, uint16, uint32)
		extend = func(t int, used uint16, label uint32) {
			if t == k {
				old := c.index[label]
				if old == 0 {
					c.index[label] = id
					entries++
				} else if old != id {
					panic("card class overlap")
				}
				return
			}
			for x := range k {
				if used&(1<<x) != 0 || p.down[x]&^used != 0 {
					continue
				}
				var row uint16
				for r := p.down[x]; r != 0; r &= r - 1 {
					row |= mapped[bits.TrailingZeros16(r)]
				}
				mapped[x] = 1 << t
				extend(t+1, used|(1<<x), label|uint32(row)<<(t*(t-1)/2))
			}
		}
		extend(0, 0, 0)
	}
	if int(c.next) != allCounts[k] {
		panic("incomplete card orbit catalogue")
	}
	for mask := range 64 {
		for value := range 64 {
			var row uint8
			for s := mask; s != 0; s &= s - 1 {
				pos := bits.TrailingZeros(uint(s))
				row |= uint8((value>>pos)&1) << bits.OnesCount(uint(mask&((1<<pos)-1)))
			}
			c.compress[mask][value] = row
		}
	}
	for s := 1; s < 1<<n; s++ {
		top := bits.Len(uint(s)) - 1
		count := bits.OnesCount(uint(s))
		if count > k || count+n-1-top < k {
			continue
		}
		parent := s &^ (1 << top)
		step := projectStep{uint16(parent), uint16(s), uint8(top), uint8((count - 1) * (count - 2) / 2),
			uint8(parent & 63), uint8(parent >> 6), uint8(bits.OnesCount(uint(parent & 63)))}
		if count == k {
			c.final = append(c.final, step)
		} else {
			c.inside = append(c.inside, step)
		}
	}
	fmt.Printf("CATALOG k=%d classes=%d topologicalMatrices=%d subsets=%d\n", k, c.next, entries, len(c.final))
}
func (w *worker) project(p *order, dst []uint16) uint64 {
	c := w.findDeck
	for _, s := range c.inside {
		row := p.down[s.vertex]
		v := c.compress[s.low][row&63] | c.compress[s.high][row>>6]<<s.lowCount
		w.scratch[s.subset] = w.scratch[s.parent] | uint32(v)<<s.shift
	}
	var score uint64
	for i, s := range c.final {
		row := p.down[s.vertex]
		v := c.compress[s.low][row&63] | c.compress[s.high][row>>6]<<s.lowCount
		id := c.index[w.scratch[s.parent]|uint32(v)<<s.shift]
		if id == 0 {
			panic("unclassified induced card")
		}
		dst[i] = id
		score += c.classes[id]
	}
	return score
}
func (w *worker) sameDeck(p, q *order, n, k int) bool {
	c := w.findDeck
	if c.index == nil {
		return slices.Equal(c.deck(p, n, k), c.deck(q, n, k))
	}
	size := len(c.final)
	a, b := w.cardA[:size], w.cardB[:size]
	if w.project(p, a) != w.project(q, b) {
		return false
	}
	slices.Sort(a)
	slices.Sort(b)
	return slices.Equal(a, b)
}

func (c *exactCards) class(word uint32, k int) uint16 {
	if id, ok := c.id[word]; ok {
		return id
	}
	p := unpack(uint64(word), k)
	var key uint64
	for i := range k {
		key += degreeTerm[bits.OnesCount16(p.down[i])][bits.OnesCount16(p.up[i])]
	}
	for _, r := range c.reps[key] {
		if iso(&p, &r.p, k) {
			c.id[word] = r.id
			return r.id
		}
	}
	c.next++
	if int(c.next) > allCounts[k] {
		panic("too many card classes")
	}
	c.reps[key] = append(c.reps[key], cardRep{p, c.next})
	c.id[word] = c.next
	return c.next
}
func (c *exactCards) deck(p *order, n, k int) []uint16 {
	c.mu.Lock()
	defer c.mu.Unlock()
	hist := make([]uint16, allCounts[k]+1)
	var v [8]int
	var descend func(int, int, uint32)
	descend = func(pos, t int, word uint32) {
		for x := pos; x <= n-k+t; x++ {
			v[t] = x
			var row uint32
			for j := 0; j < t; j++ {
				row |= uint32((p.down[x]>>v[j])&1) << j
			}
			next := word | (row << (t * (t - 1) / 2))
			if t == k-1 {
				hist[c.class(next, k)]++
			} else {
				descend(x+1, t+1, next)
			}
		}
	}
	descend(0, 0, 0)
	return hist
}
func (w *worker) countType(code uint64) {
	amount := uint64(1)
	if code&highFlag != 0 {
		w.numbers.Restored++
		amount++
	}
	w.numbers.Types += amount
	if code&connectedFlag != 0 {
		w.numbers.Connected += amount
	}
}
func (w *worker) checkRows() {
	n, k := *partN, *partK
	v := w.rows
	slices.SortFunc(v, func(a, b record) int {
		if a.key < b.key {
			return -1
		}
		if a.key > b.key {
			return 1
		}
		return 0
	})
	var small [8]order
	var bitsKey [8]uint64
	for i, end := 0, 0; i < len(v); i = end {
		end = i + 1
		for end < len(v) && v[i].key == v[end].key {
			end++
		}
		w.countType(v[i].code)
		if end == i+1 {
			continue
		}
		first := decodePart(v[i].code, n)
		reps := small[:1]
		reps[0] = first
		keys := bitsKey[:1]
		keys[0] = 0
		for _, r := range v[i+1 : end] {
			p := decodePart(r.code, n)
			duplicate := false
			for j := range reps {
				if partIso(&p, &reps[j], n) {
					duplicate = true
					break
				}
			}
			if duplicate {
				continue
			}
			w.countType(r.code)
			if len(reps) == 1 {
				keys[0] = strongPart(&reps[0], n, k)
			}
			key := strongPart(&p, n, k)
			for j := range reps {
				w.numbers.Candidates++
				if keys[j] != key {
					continue
				}
				w.numbers.Strong++
				q := &reps[j]
				if starPart(&p, n, k) != starPart(q, n, k) {
					continue
				}
				if !w.sameDeck(&p, q, n, k) || invariants(&p, n) != invariants(q, n) {
					continue
				}
				w.numbers.EqualDeck++
				rev := order{down: q.up, up: q.down}
				if iso(&p, &rev, n) {
					w.numbers.Dual++
					continue
				}
				w.numbers.Hits++
				fmt.Printf("DISCOVERY m=%d k=%d strict past masks %v and %v\n", n, k, p.down[:n], q.down[:n])
			}
			reps = append(reps, p)
			keys = append(keys, key)
		}
	}
}

type completed struct {
	Version     string
	N, K, Depth int
	Job         uint64
	Count       partNumbers
	Splits      int
	Seconds     float64
	Classifier  string `json:",omitempty"`
}

const checkpointVersion = "degree-prefix-3"

// Pick disjoint suffixes of the nine-degree prefix. The earlier counts
// only select how to split and order work. They never filter a class.
type scheduled struct {
	sh     partition
	weight uint64
}

func planShards(buckets map[uint64][]int, n, depth int) map[uint64]scheduled {
	weights := make(map[uint64]uint64)
	if *partWeights != "" {
		f, e := os.Open(*partWeights)
		if e != nil {
			panic(e)
		}
		defer f.Close()
		scan := bufio.NewScanner(f)
		var calibratedTypes uint64
		for scan.Scan() {
			var c completed
			if e := json.Unmarshal(scan.Bytes(), &c); e != nil {
				panic(e)
			}
			if c.N != n-1 || c.Depth != depth {
				panic("weights from wrong size or root depth")
			}
			root := c.Job & ((uint64(1) << (4 * depth)) - 1)
			weights[root] += c.Count.Raw
			calibratedTypes += c.Count.Types
		}
		if scan.Err() != nil {
			panic(scan.Err())
		}
		if calibratedTypes != expectedTypes[n-1] {
			panic("incomplete scheduling calibration")
		}
	}
	units := make(map[uint64]scheduled)
	var fill func(partition, int, uint64)
	fill = func(sh partition, target int, weight uint64) {
		if sh.depth >= target {
			id := sh.degree | uint64(sh.depth)<<56
			units[id] = scheduled{sh, weight}
			return
		}
		last := int((sh.degree >> (4 * (sh.depth - 1))) & 15)
		for a := last; a <= sh.depth; a++ {
			child := sh
			child.degree |= uint64(a) << (4 * sh.depth)
			child.depth++
			fill(child, target, weight/uint64(1+sh.depth-last))
		}
	}
	for v, ids := range buckets {
		w := uint64(len(ids))
		target := depth
		if len(weights) > 0 {
			x, ok := weights[v]
			if !ok {
				panic("incomplete scheduling weights")
			}
			w = x
			if x >= 300000 {
				target++
			}
			if x >= 4000000 {
				target++
			}
			if x >= 24000000 {
				target++
			}
		}
		fill(partition{degree: v, depth: depth}, min(n, target), w)
	}
	return units
}

func (w *worker) solve(sh partition, items []int) (partNumbers, int) {
	w.sh = sh
	w.rows = w.rows[:0]
	w.numbers = partNumbers{}
	ok := true
	seedMask := uint64(1)<<(4*min(seedLen, sh.depth)) - 1
	for _, id := range items {
		if seeds[id].degree&seedMask != sh.degree&seedMask {
			continue
		}
		if !w.fromSeed(id) {
			ok = false
			break
		}
	}
	if ok {
		w.checkRows()
		// Hash subdivisions each visit all labellings. Count raw visits
		// once, using the all-zero hash prefix.
		if sh.groupBits > 0 && sh.group != 0 {
			w.numbers.Raw = 0
		}
		return w.numbers, 0
	}
	var result partNumbers
	splits := 1
	if sh.depth < *partN {
		last := int((sh.degree >> (4 * (sh.depth - 1))) & 15)
		for a := last; a <= sh.depth; a++ {
			child := sh
			child.degree |= uint64(a) << (4 * sh.depth)
			child.depth++
			s, m := w.solve(child, items)
			result.add(s)
			splits += m
		}
	} else {
		if sh.groupBits >= 63 {
			panic("key multiplicity exceeds shard capacity")
		}
		for bit := range 2 {
			child := sh
			child.group = (sh.group << 1) | uint64(bit)
			child.groupBits++
			s, m := w.solve(child, items)
			result.add(s)
			splits += m
		}
	}
	return result, splits
}
func TestPartitionCensus(t *testing.T) {
	n, k, depth, workers := *partN, *partK, *partDepth, *partWorkers
	if n < 6 || n > 13 || k < 4 || k > 8 || k > n || depth < 3 || depth > min(seedSize, n-1) ||
		*partRows < 1000 || *partSample < 1 || *partDir == "" {
		t.Fatal("invalid arguments")
	}
	protectProcess(workers, *partRam)
	if uint64(*partRows)*16*uint64(workers) > uint64(*partRam)<<29 {
		t.Fatal("worker buffers exceed half of hard budget")
	}
	if err := os.MkdirAll(*partDir, 0755); err != nil {
		t.Fatal(err)
	}
	checkpoint := fmt.Sprintf("%s/m%d-k%d-d%d-%s.jsonl", *partDir, n, k, depth, checkpointVersion)
	f, err := os.OpenFile(checkpoint, os.O_RDWR|os.O_CREATE, 0644)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	lockCheckpoint(f)
	initWeights(k)
	seedLen = min(seedSize, n-1)
	g := shardGen{}
	seeds = nil
	g.makeSeeds(0, 1, 0, 0, 0)
	seedBits = bits.Len(uint(len(seeds) - 1))
	if seedBits+n*(n-1)/2-seedLen*(seedLen-1)/2 > 62 {
		t.Fatal("encoding too large")
	}
	prefix := uint64(1)<<(4*depth) - 1
	buckets := make(map[uint64][]int)
	for i, s := range seeds {
		v := s.degree & prefix
		buckets[v] = append(buckets[v], i)
	}
	units := planShards(buckets, n, depth)
	list := make([]uint64, 0, len(units))
	for v := range units {
		if (*partOnly == 0 || *partOnly == v) && mix(v+0xc6bc279692b5cc83*uint64(*partSalt+1))%uint64(*partSample) == 0 {
			list = append(list, v)
		}
	}
	slices.SortFunc(list, func(a, b uint64) int {
		na, nb := units[a].weight, units[b].weight
		if na > nb {
			return -1
		}
		if na < nb {
			return 1
		}
		if a < b {
			return -1
		}
		if a > b {
			return 1
		}
		return 0
	})
	// Ignore a torn final line following an interruption. All prior
	// completed records are immutable. The coordinator is the only writer.
	finished := make(map[uint64]completed)
	var offset int64
	rd := bufio.NewReader(f)
	for {
		line, e := rd.ReadString('\n')
		if e == io.EOF {
			if len(line) > 0 {
				if err := f.Truncate(offset); err != nil {
					t.Fatal(err)
				}
			}
			break
		}
		if e != nil {
			t.Fatal(e)
		}
		var c completed
		if err := json.Unmarshal([]byte(line), &c); err != nil {
			t.Fatal(err)
		}
		if c.Version != checkpointVersion || c.N != n || c.K != k || c.Depth != depth {
			t.Fatal("checkpoint version mismatch")
		}
		if _, ok := finished[c.Job]; ok {
			t.Fatal("duplicate completed shard")
		}
		if _, ok := units[c.Job]; !ok {
			t.Fatal("unknown shard in checkpoint")
		}
		finished[c.Job] = c
		offset += int64(len(line))
	}
	if _, err := f.Seek(0, io.SeekEnd); err != nil {
		t.Fatal(err)
	}
	jobs := make(chan uint64, len(list))
	out := make(chan completed, workers)
	var total partNumbers
	done := 0
	for _, v := range list {
		if prev, ok := finished[v]; ok {
			total.add(prev.Count)
			done++
		} else {
			jobs <- v
		}
	}
	close(jobs)
	fmt.Printf("START n=%d k=%d jobs=%d selected=%d resumed=%d depth=%d workers=%d limitGiB=%d rows=%d seeds=%d\n",
		n, k, len(units), len(list), done, depth, workers, *partRam, *partRows, len(seeds))
	start := time.Now()
	deck := exactCards{id: make(map[uint32]uint16), reps: make(map[uint64][]cardRep)}
	if done < len(list) {
		deck.makeIndex(n, k)
	}
	var wg sync.WaitGroup
	for range min(workers, len(list)-done) {
		wg.Add(1)
		go func() {
			defer wg.Done()
			w := worker{rows: make([]record, 0, *partRows), findDeck: &deck}
			for v := range jobs {
				began := time.Now()
				sh := units[v].sh
				s, splits := w.solve(sh, buckets[sh.degree&prefix])
				classifier := "lexicographic-orbits"
				if deck.index == nil {
					classifier = "on-demand-isomorphism"
				}
				out <- completed{Version: checkpointVersion, N: n, K: k, Depth: depth, Job: v,
					Count: s, Splits: splits, Seconds: time.Since(began).Seconds(), Classifier: classifier}
			}
		}()
	}
	go func() { wg.Wait(); close(out) }()
	tick := time.NewTicker(20 * time.Second)
	defer tick.Stop()
	status := func(prefix string) {
		m := memNow()
		fmt.Printf("%s done=%d/%d raw=%d kept=%d types=%d connected=%d restored=%d candidates=%d strong=%d equal=%d dual=%d hits=%d seconds=%.2f privateMiB=%d peakMiB=%d\n",
			prefix, done, len(list), total.Raw, total.Kept, total.Types, total.Connected, total.Restored, total.Candidates, total.Strong,
			total.EqualDeck, total.Dual, total.Hits, time.Since(start).Seconds(), m.private>>20, m.peakPagefile>>20)
	}
	for out != nil {
		select {
		case c, ok := <-out:
			if !ok {
				out = nil
				continue
			}
			b, err := json.Marshal(c)
			if err != nil {
				t.Fatal(err)
			}
			if _, err = f.Write(append(b, '\n')); err != nil {
				t.Fatal(err)
			}
			done++
			total.add(c.Count)
			if c.Count.Hits != 0 || done%50 == 0 {
				if err = f.Sync(); err != nil {
					t.Fatal(err)
				}
			}
		case <-tick.C:
			status("PROGRESS")
		}
	}
	if err := f.Sync(); err != nil {
		t.Fatal(err)
	}
	status("RESULT")
	if done != len(list) {
		t.Fatal("missing completed jobs")
	}
	if len(list) == len(units) {
		if total.Types != expectedTypes[n] || total.Connected != expectedConnected[n] {
			t.Fatal("published class count mismatch")
		}
		fmt.Printf("EXHAUSTIVE n=%d k=%d published counts verified.\n", n, k)
	}
	if total.Hits != 0 {
		t.Log("positive witnesses recorded above")
	}
}

// An actual positive case on thirteen interior points exercises the
// primary key, both secondary keys and the full directed card classifier.
func TestPartitionWitness(t *testing.T) {
	const n, k = 13, 7
	initWeights(k)
	p := newWitness([6]uint16{120, 102, 85, 50, 25, 14})
	q := newWitness([6]uint16{120, 102, 85, 50, 41, 7})
	type invariant struct {
		delta uint64
		skew  int
	}
	sum := func(p *order) invariant {
		var g shardGen
		var result invariant
		for i := range n {
			d := p.down[i]
			a := bits.OnesCount16(d)
			v, s := g.appendTerms(i, d, a)
			result.delta += v
			result.skew += s
			g.downSize[i] = uint8(a)
			g.p.add(i, d)
		}
		return result
	}
	cards := exactCards{id: make(map[uint32]uint16), reps: make(map[uint64][]cardRep)}
	rev := order{down: q.up, up: q.down}
	if sum(&p) != sum(&q) || strongPart(&p, n, k) != strongPart(&q, n, k) ||
		starPart(&p, n, k) != starPart(&q, n, k) || invariants(&p, n) != invariants(&q, n) ||
		!slices.Equal(cards.deck(&p, n, k), cards.deck(&q, n, k)) || partIso(&p, &q, n) || partIso(&p, &rev, n) {
		t.Fatal("known positive seven-deck case rejected")
	}
	seedLen = 8
	seeds = nil
	g := shardGen{}
	g.makeSeeds(0, 1, 0, 0, 0)
	for _, size := range []int{7, 8} {
		c := exactCards{}
		c.makeIndex(n, size)
		w := worker{findDeck: &c}
		if !w.sameDeck(&p, &p, n, size) || w.sameDeck(&p, &q, n, size) != (size == 7) {
			t.Fatal("positive example or separating deck disagrees at size", size)
		}
		// Classify a second labelling, whose identity matrix ordering
		// differs, by reversing labels inside the two height-two ranks.
		var relabelled order
		for j := 0; j < 7; j++ {
			var mask uint16
			for i := 0; i < 6; i++ {
				mask |= ((p.down[6+j] >> i) & 1) << (5 - i)
			}
			relabelled.add(6+6-j, mask)
		}
		if !w.sameDeck(&p, &relabelled, n, size) {
			t.Fatal("relabelled positive control failed")
		}
		if size == 8 {
			// DeckGraphs' connected 16-event witness has 14 interior points.
			// Each eight-subset survives exactly six of the 14 one-point
			// deletions. This tests the production thirteen-point projector.
			aggregate := func(rows [6]uint16) []uint32 {
				counts := make([]uint32, len(c.classes))
				for omitted := range 14 {
					var sub order
					var images [14]uint16
					j := 0
					for x := range 14 {
						if x == omitted {
							continue
						}
						var past uint16
						if x >= len(rows) {
							for a, row := range rows {
								if row&(1<<(x-len(rows))) != 0 {
									past |= images[a]
								}
							}
						}
						images[x] = 1 << j
						sub.add(j, past)
						j++
					}
					ids := w.cardA[:len(c.final)]
					w.project(&sub, ids)
					for _, id := range ids {
						counts[id]++
					}
				}
				cardCount := uint32(0)
				for j, count := range counts {
					if count%6 != 0 {
						t.Fatal("eight-subset deletion multiplicity failed")
					}
					counts[j] = count / 6
					cardCount += counts[j]
				}
				if cardCount != 3003 {
					t.Fatal("incorrect eight-card total for fourteen points")
				}
				return counts
			}
			left := aggregate([6]uint16{240, 204, 163, 30, 73, 19})
			right := aggregate([6]uint16{240, 204, 163, 30, 81, 11})
			if !slices.Equal(left, right) {
				t.Fatal("known positive eight-deck case rejected")
			}
		}
	}
	t.Log("known seven- and eight-deck collisions and separating eight-decks retained")
}
