// Run "go test -count=1 -v census.go audit.go AstraBColors_test.go".
// No general order-13 census is built or loaded. Memory is local to one
// possible profile and one feasible block table.
package main

import (
	"math/bits"
	"testing"
)

const points = 13

type colorVector [5]int
type flow [5]colorVector
type colors struct {
	size, in, out colorVector
	edge          flow
}
type measurements struct {
	tables, realized, nodes, words, types, ties, pairs, unresolved int
}

// Classes are ordered as minima by increasing out-degree, interior
// classes by increasing (in-degree,out-degree), then maxima by increasing
// in-degree. The complete table of class comparisons is determined by
// the eight-deck and the class profile for at most five colors. A source
// indicator on at most four source colors needs degree at most three,
// and likewise for targets. Their product costs at most six extra points.
func enumerateTables(k, lower, middle int, emit func(colors)) {
	var c colors
	lastSource := lower + middle - 1
	var rowSums colorVector
	var fill func(int, int, int)
	fill = func(j, i, col int) {
		if i < 0 {
			if col == 0 || col%c.size[j] != 0 {
				return
			}
			d := col / c.size[j]
			if j > lower && j <= lastSource && d < c.in[j-1] {
				return
			}
			if j > lastSource+1 && d <= c.in[j-1] {
				return
			}
			for h := 0; h < j; h++ {
				if c.edge[h][j] > 0 && d <= c.in[h] {
					return
				}
			}
			c.in[j] = d
			if j == k-1 {
				emit(c)
			} else {
				fill(j+1, min(j, lastSource), 0)
			}
			return
		}
		ni, nj := c.size[i], c.size[j]
		initial, step := 0, 1
		if j == k-1 {
			// Complete the row with an integral out-degree.
			initial = (ni - rowSums[i]%ni) % ni
			step = ni
		}
		for f := initial; f <= ni*nj; f += step {
			if i == 0 && (col+f)%nj != 0 {
				continue
			}
			if j == k-1 {
				out := (rowSums[i] + f) / ni
				if out == 0 {
					continue
				}
				if i+1 < lower && out >= c.out[i+1] {
					continue
				}
				if i >= lower && i < lastSource && c.in[i] == c.in[i+1] && out >= c.out[i+1] {
					continue
				}
				ok := true
				for h := i + 1; h <= lastSource; h++ {
					if c.edge[i][h] > 0 && out <= c.out[h] {
						ok = false
						break
					}
				}
				if !ok {
					continue
				}
				c.out[i] = out
			}
			// Add transitivity indicators over all triples of vertices
			// in classes i,h,j. The cells (h,j) have already been set.
			ok := true
			for h := i + 1; h < j; h++ {
				nh := c.size[h]
				if nh*f < nj*c.edge[i][h]+ni*c.edge[h][j]-ni*nh*nj {
					ok = false
					break
				}
			}
			if !ok {
				continue
			}
			c.edge[i][j] = f
			rowSums[i] += f
			fill(j, i-1, col+f)
			rowSums[i] -= f
		}
		c.edge[i][j] = 0
	}
	var compositions func(int, int)
	compositions = func(g, remaining int) {
		if g == k-1 {
			c.size[g] = remaining
			fill(lower, lower-1, 0)
			return
		}
		for v := 1; v <= remaining-(k-1-g); v++ {
			c.size[g] = v
			compositions(g+1, remaining-v)
		}
	}
	compositions(0, points)
}

func TestFiveClasses(t *testing.T) {
	for _, shape := range [][2]int{{1, 1}, {1, 2}, {1, 3}, {2, 1}} {
		var s measurements
		enumerateTables(5, shape[0], shape[1], func(c colors) { checkColors(c, &s, t) })
		t.Logf("five colors (minimum,middle) %v %+v", shape, s)
		if s.unresolved != 0 {
			t.Fatal("unresolved projection tie")
		}
	}
}

// For comparable endpoints the strictly lower one is labelled first.
// Each linear mark below is a sum of one-extra-point indicators.
// Expanding the sixth powers therefore uses at most eight vertices.
func eighthMoment(p *order) uint64 {
	var mark [points]uint64
	var result uint64
	for i := range points {
		mark[i] = 23*uint64(bits.OnesCount16(p.down[i])) + 53*uint64(bits.OnesCount16(p.up[i]))
		for j := 0; j < i; j++ {
			var z uint64
			if p.down[i]&(1<<j) != 0 {
				z = 17 + mark[j] + 71*mark[i] + 199*uint64(bits.OnesCount16(p.down[i]&p.up[j]))
			} else {
				z = 37 + mark[j] + mark[i] + 241*uint64(bits.OnesCount16(p.down[i]&p.down[j])) +
					401*uint64(bits.OnesCount16(p.up[i]&p.up[j]))
			}
			result += z * z * z * z * z * z
		}
	}
	return result
}

// A second key sums one arbitrary relabelling-invariant weight per
// directed eight-card. It uses the joint degrees of each vertex and
// the sums of its neighbors' joint degree codes. Any unexplained tie
// in the two keys makes the run fail, even if it is a hash collision.
func eighthProjection(p *order) uint64 {
	var result uint64
	for set := uint16(0); set < 1<<points; set++ {
		if bits.OnesCount16(set) != 8 {
			continue
		}
		var mark [points]uint64
		for m := set; m != 0; m &= m - 1 {
			i := bits.TrailingZeros16(m)
			mark[i] = uint64(16*bits.OnesCount16(p.down[i]&set) + bits.OnesCount16(p.up[i]&set))
		}
		var card uint64
		for m := set; m != 0; m &= m - 1 {
			i := bits.TrailingZeros16(m)
			z := mark[i]
			for d := p.down[i] & set; d != 0; d &= d - 1 {
				z += mark[bits.TrailingZeros16(d)] << 10
			}
			for u := p.up[i] & set; u != 0; u &= u - 1 {
				z += mark[bits.TrailingZeros16(u)] << 20
			}
			card += mix(z + 1)
		}
		result += mix(card)
	}
	return result
}

type rowOption struct {
	mask   uint16
	counts colorVector
}

func checkColors(c colors, s *measurements, t *testing.T) {
	var labels [points]int
	var start, end colorVector
	var options [5][]rowOption
	var allow [5]uint16
	var need [points]int
	n := 0
	for g := range 5 {
		start[g] = n
		for range c.size[g] {
			labels[n] = g
			need[n] = c.out[g]
			n++
		}
		end[g] = n
		sumIn, sumOut := 0, 0
		for h := range 5 {
			f := c.edge[g][h]
			if f < 0 || f > c.size[g]*c.size[h] {
				return
			}
			if f != 0 && (g >= h || c.in[g] >= c.in[h] || c.out[g] <= c.out[h]) {
				return
			}
			sumIn += c.edge[h][g]
			sumOut += f
		}
		if sumIn != c.in[g]*c.size[g] || sumOut != c.out[g]*c.size[g] {
			t.Fatal("flow margins")
		}
	}
	if n != points {
		t.Fatal("size")
	}
	s.tables++
	for h := range 5 {
		if c.size[h] == 0 {
			continue
		}
		for i := 0; i < start[h]; i++ {
			if c.edge[labels[i]][h] > 0 {
				allow[h] |= 1 << i
			}
		}
		for d := allow[h]; ; d = (d - 1) & allow[h] {
			if bits.OnesCount16(d) == c.in[h] {
				r := rowOption{mask: d}
				for m := d; m != 0; m &= m - 1 {
					r.counts[labels[bits.TrailingZeros16(m)]]++
				}
				ok := true
				for g := 0; g < h; g++ {
					rem := c.edge[g][h] - r.counts[g]
					if rem < 0 || rem > (c.size[h]-1)*c.size[g] {
						ok = false
					}
				}
				if ok {
					options[h] = append(options[h], r)
				}
			}
			if d == 0 {
				break
			}
		}
		if len(options[h]) == 0 {
			return
		}
	}
	left := c.edge
	p := order{}
	groups := make(map[uint64][]order)
	var walk func(int)
	walk = func(i int) {
		s.nodes++
		if i == points {
			if need != [points]int{} || left != (flow{}) {
				t.Fatal("unfinished margins")
			}
			s.words++
			key := eighthMoment(&p)
			reps := groups[key]
			for j := range reps {
				if iso(&p, &reps[j], points) {
					return
				}
			}
			groups[key] = append(reps, p)
			s.types++
			return
		}
		h := labels[i]
		var banned, forced, twins, minimum uint16
		if i > start[h] {
			minimum = p.down[i-1]
		}
		for v := 0; v < start[h]; v++ {
			g := labels[v]
			if need[v] < 0 || need[v] > points-i {
				return
			}
			if need[v] == points-i {
				forced |= 1 << v
			}
			// A predecessor of i must still accommodate i and all
			// of i's future points, all of which have later labels.
			if need[v] <= c.out[h] || left[g][h] == 0 {
				banned |= 1 << v
			}
			if v > start[g] && p.down[v-1] == p.down[v] && p.up[v-1] == p.up[v] {
				twins |= 1 << v
			}
		}
		if forced&banned != 0 {
			return
		}
	candidate:
		for _, r := range options[h] {
			d := r.mask
			if d < minimum || d&banned != 0 || forced&^d != 0 || d&twins&^(d<<1) != 0 {
				continue
			}
			for g := 0; g < h; g++ {
				rem := left[g][h] - r.counts[g]
				if rem < 0 || rem > (end[h]-1-i)*c.size[g] {
					continue candidate
				}
			}
			for m := d; m != 0; m &= m - 1 {
				if p.down[bits.TrailingZeros16(m)]&^d != 0 {
					continue candidate
				}
			}
			p.add(i, d)
			for m := d; m != 0; m &= m - 1 {
				need[bits.TrailingZeros16(m)]--
			}
			for g := 0; g < h; g++ {
				left[g][h] -= r.counts[g]
			}
			walk(i + 1)
			for g := 0; g < h; g++ {
				left[g][h] += r.counts[g]
			}
			for m := d; m != 0; m &= m - 1 {
				need[bits.TrailingZeros16(m)]++
			}
			p.remove(i, d)
		}
	}
	walk(0)
	if len(groups) > 0 {
		s.realized++
	}
	for _, g := range groups {
		if len(g) < 2 {
			continue
		}
		s.ties++
		seen := make(map[uint64]bool)
		for i := range g {
			s.pairs += i
			k := eighthProjection(&g[i])
			if seen[k] {
				s.unresolved++
				if s.unresolved <= 3 {
					t.Logf("unresolved %+v, tied group %+v", c, g)
				}
			}
			seen[k] = true
		}
	}
}

func TestN8Colors(t *testing.T) {
	var three, splitMin, splitMid measurements
	for x := 1; x <= 11; x++ {
		for y := 1; y < points-x; y++ {
			z := points - x - y
			for b := 1; b <= x; b++ {
				for c := 1; c <= z; c++ {
					for ac := b * c; ac <= x*z; ac++ {
						if (y*b+ac)%x != 0 || (y*c+ac)%z != 0 {
							continue
						}
						a, d := (y*b+ac)/x, (y*c+ac)/z
						if x > z || (x == z && b > c) {
							continue
						}
						checkColors(colors{colorVector{x, y, z, 0}, colorVector{0, b, d, 0}, colorVector{a, c, 0, 0},
							flow{{0, y * b, ac, 0}, {0, 0, y * c, 0}}}, &three, t)
					}
				}
			}
		}
	}
	t.Logf("three classes, one orientation per dual profile pair %+v", three)
	for x := 1; x <= 10; x++ {
		for y := 1; y <= 11-x; y++ {
			for w := 1; w < points-x-y; w++ {
				z := points - x - y - w
				// Two lower colors, one middle, one upper.
				for a := 1; a <= w+z; a++ {
					for A := a + 1; A <= w+z; A++ {
						for b := 1; b <= x+y; b++ {
							for c := 1; c <= z; c++ {
								total := x*a + y*A - w*b + w*c
								if total%z != 0 || total/z <= b || A <= c {
									continue
								}
								for u := 0; u <= x*w; u++ {
									checkColors(colors{colorVector{x, y, w, z}, colorVector{0, 0, b, total / z}, colorVector{a, A, c, 0},
										flow{{0, 0, u, x*a - u}, {0, 0, w*b - u, y*A - w*b + u}, {0, 0, 0, w * c}}}, &splitMin, t)
								}
							}
						}
					}
				}
				// One lower, two middle colors, one upper.
				for b := 1; b <= x; b++ {
					for C := 1; C <= z; C++ {
						for B := b; B <= x+y; B++ {
							for c := 1; c <= z+w; c++ {
								if b == B && c >= C {
									continue
								}
								for a := max(c, C) + 1; a <= y+w+z; a++ {
									total := x*a - y*b - w*B + y*c + w*C
									if total%z != 0 || total/z <= B {
										continue
									}
									for u := 0; u <= w*y; u++ {
										checkColors(colors{colorVector{x, y, w, z}, colorVector{0, b, B, total / z}, colorVector{a, c, C, 0},
											flow{{0, y * b, w*B - u, x*a - y*b - w*B + u}, {0, 0, u, y*c - u}, {0, 0, 0, w * C}}}, &splitMid, t)
									}
								}
							}
						}
					}
				}
			}
		}
	}
	t.Logf("two minimum colors %+v", splitMin)
	t.Logf("two middle colors %+v", splitMid)
	if three.unresolved+splitMin.unresolved+splitMid.unresolved != 0 {
		t.Fatal("unresolved projection tie")
	}
	// The separate general flow generator prunes extra impossible tables.
	// Compare every surviving total against the explicit parameter loops.
	cross := func(k, lower, middle int, want measurements) {
		var got measurements
		enumerateTables(k, lower, middle, func(c colors) {
			if k == 3 && (c.size[0] > c.size[2] || (c.size[0] == c.size[2] && c.in[1] > c.out[1])) {
				return
			}
			checkColors(c, &got, t)
		})
		got.tables, got.nodes = 0, 0
		want.tables, want.nodes = 0, 0
		if got != want {
			t.Fatalf("cross-check failed at shape %d %d %d. Got %+v, expected %+v", k, lower, middle, got, want)
		}
	}
	cross(3, 1, 1, three)
	cross(4, 2, 1, splitMin)
	cross(4, 1, 2, splitMid)
	t.Log("matched independent flow enumeration for three and four classes")
}
