#pragma once
// A vertex set is a numeric mask. On seven and eight points families
// are masks of the four-sets in increasing numeric order. The rank below
// is the combinatorial number system on k-subsets, sum_j binom(i_j,j).
// We only rank k <= 9 on seven points and k <= 7 on eight points.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U = uint64_t;
using W = unsigned __int128;
using F = vector<int>;
const int V = 10;
using Vert = array<int, V>;
constexpr int MAXMASK = (1 << V);
static int ix[MAXMASK];
static long long C[211][22];
inline int pc(int x) { return __builtin_popcount(x); }
inline int pc(W x) { return __builtin_popcountll(x) + __builtin_popcountll(x >> 64); }
inline int lsb(W x) { return U(x) ? __builtin_ctzll(x) : 64 + __builtin_ctzll(x >> 64); }
inline int rank8(W x) {
    int r = 0, i = 0;
    while (x) {
        int j = lsb(x);
        r += C[j][++i];
        x &= x - 1;
    }
    return r;
}
inline int strip(int x, int y) {
    while (y) {
        int v = 31 - __builtin_clz(y);
        x = (x & ((1 << v) - 1)) | ((x >> (v + 1)) << v);
        y ^= 1 << v;
    }
    return x;
}
vector<F> read(string path) {
    ifstream in(path);
    if (!in)
        throw runtime_error("no input " + path);
    vector<F> all;
    int m;
    while (in >> m) {
        if (m < 1 || m > 210)
            throw runtime_error("bad block count in " + path);
        F A(m);
        for (int &a : A)
            if (!(in >> a) || a < 0 || a >= MAXMASK || pc(a) != 4)
                throw runtime_error("invalid block in " + path);
        if (set<int>(A.begin(), A.end()).size() != A.size())
            throw runtime_error("duplicate block in " + path);
        all.push_back(A);
    }
    if (!in.eof())
        throw runtime_error("malformed file " + path);
    return all;
}
void write(string path, const set<F> &out) {
    ofstream f(path);
    f.exceptions(ios::failbit | ios::badbit);
    for (auto &A : out) {
        f << A.size();
        for (int a : A)
            f << ' ' << a;
        f << '\n';
    }
}
template <class Emit> void relabel(int n, const vector<F> &in, Emit emit) {
    Vert perm;
    iota(perm.begin(), perm.end(), 0);
    do {
        int map[MAXMASK]{};
        for (int a = 1; a < (1 << n); a++)
            map[a] = map[a & (a - 1)] | (1 << perm[__builtin_ctz(a)]);
        for (const F &A : in) {
            W code = 0;
            for (int a : A)
                code |= W(1) << ix[map[a]];
            emit(code, A.size());
        }
    } while (next_permutation(perm.begin(), perm.begin() + n));
}
// Give every point its degree and ordered list of pairs (codegree, neighbour degree).
// Equal signatures may be permuted. Only their minimum exact block list is retained.
F canon(int n, const F &A, U *labels = nullptr) {
    Vert deg{};
    int c[V][V]{};
    for (int a : A)
        for (int x = a; x; x &= x - 1) {
            int i = __builtin_ctz(x);
            deg[i]++;
            for (int y = a; y; y &= y - 1)
                c[i][__builtin_ctz(y)]++;
        }
    array<array<int, V + 1>, V> sig{};
    Vert p, swapClass{};
    for (int i = 0; i < n; i++) {
        p[i] = i;
        sig[i][0] = deg[i];
        for (int j = 0; j < n; j++)
            sig[i][1 + j] = 32 * c[i][j] + deg[j];
        sort(sig[i].begin() + 1, sig[i].begin() + n + 1);
        for (int j = 0; j < i; j++)
            if (sig[i] == sig[j]) {
                int mask = (1 << i) | (1 << j);
                bool ok = true;
                for (int a : A)
                    if (pc(a & mask) == 1 && find(A.begin(), A.end(), a ^ mask) == A.end()) {
                        ok = false;
                        break;
                    }
                // A verified transposition fixes the family. Keep its indices in
                // increasing order to avoid computing the same relabeling twice.
                if (ok)
                    swapClass[i] |= 1 << j;
            }
    }
    sort(p.begin(), p.begin() + n, [&](int i, int j) { return sig[i] < sig[j]; });
    Vert same{}, q;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (sig[p[i]] == sig[j])
                same[i] |= 1 << j;
    F best;
    auto visit = [&](auto &&self, int k, int used) -> void {
        if (k < n) {
            for (int x = same[k] & ~used; x; x &= x - 1) {
                int i = __builtin_ctz(x);
                if (swapClass[i] & ~used)
                    continue;
                q[i] = 1 << k;
                self(self, k + 1, used | (1 << i));
            }
            return;
        }
        F b;
        b.reserve(A.size());
        for (int a : A) {
            int t = 0;
            for (; a; a &= a - 1)
                t |= q[__builtin_ctz(a)];
            b.push_back(t);
        }
        sort(b.begin(), b.end());
        if (best.empty() || b < best) {
            best.swap(b);
            if (labels) {
                *labels = 0;
                for (int j = 0; j < n; ++j)
                    *labels |= U(__builtin_ctz(q[j])) << (4*j);
            }
        }
    };
    visit(visit, 0, 0);
    assert(!best.empty());
    return best;
}
struct Hash {
    size_t operator()(W w) const {
        U z = U(w) ^ (U(w >> 64) * 0x9e3779b97f4a7c15ULL);
        z ^= z >> 30;
        z *= 0xbf58476d1ce4e5b9ULL;
        z ^= z >> 27;
        z *= 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
};
struct Bits {
    vector<U> a;
    void init(size_t n) { a.resize((n + 63) / 64); }
    void set(int i) { a[i >> 6] |= U(1) << (i & 63); }
    bool has(int i) const { return a[i >> 6] >> (i & 63) & 1; }
};
Bits yes7[10], bad8[8];
unordered_set<W, Hash> yes8[12];
vector<F> bases7, bases8;
void init(int n) {
    int j = 0;
    for (int a = 0; a < MAXMASK; a++)
        if (pc(a) == 4)
            ix[a] = j++;
    for (int a = 0; a <= 70; a++) {
        C[a][0] = 1;
        for (int i = 1; i <= min(9, a); i++)
            C[a][i] = C[a - 1][i] + C[a - 1][i - 1];
    }
    bases7 = read("n7.txt");
    bases8 = read("n8.txt");
    for (int m = 5; m <= 9; m++)
        yes7[m].init(C[35][m]);
    relabel(7, bases7, [](W k, int m) {
        if (m >= 5)
            yes7[m].set(rank8(k));
    });
    if (n >= 9)
        relabel(8, bases8, [](W k, int m) { yes8[m].insert(k); });
    for (int m = 5; m <= 7; m++)
        bad8[m].init(C[70][m]);
    relabel(8, read("c8.txt"), [](W k, int m) { bad8[m].set(rank8(k)); });
}
inline bool test7(W x) {
    int m = pc(x);
    return m <= 4 || (m <= 9 && yes7[m].has(rank8(x)));
}
inline bool test8(W x) {
    int m = pc(x);
    return m <= 4 || (m <= 7 ? !bad8[m].has(rank8(x)) : m == 8 || (m <= 11 && yes8[m].count(x)));
}
// Check all subsets no larger than seven for a pre-certified FC type.
inline bool small(W x, int m, int lim) {
    if (m < 5)
        return true;
    if (m <= 7 && bad8[m].has(rank8(x)))
        return false;
    if (m == 5)
        return true;
    for (W z = x; z; z &= z - 1) {
        int j = lsb(z);
        if (j >= lim)
            break;
        if (!small(x ^ (W(1) << j), m - 1, j))
            return false;
    }
    return true;
}

