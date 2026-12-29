// Exhaustive check of Hart & Rowley (arXiv:2502.00777) Conjectures 1.2 and 1.3.
//
// Reproduces every exhaustively searched row of Tables 2 and 3 of the paper and
// compares each number with the published value. Exits nonzero on any mismatch.
//
//   g++ -O2 -std=c++17 exhaustive.cpp -o exhaustive
//   ./exhaustive            # all groups
//   ./exhaustive E7 H4      # selected groups
//
// E_8 is not searched here; its single witness is checked in check.py.
//
// Method. An element w is stored as the vector w^{-1}(rho) in fundamental-weight
// coordinates, where rho has all coordinates 1. The stabiliser of rho is trivial,
// so this is a faithful label. Right multiplication w -> w s_i becomes the
// reflection s_i applied to the vector, and l(w s_i) < l(w) exactly when
// coordinate i is negative. Types H_3 and H_4 use exact arithmetic in Z[phi].
//
// The involution prefixes of a non-involution w are the union of those of its
// lower covers w s_i, so the set of maximal ones is found by dynamic programming
// in order of length. If the maximum is not unique, Conjecture 1.2 fails.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

using std::size_t;

static void require(bool ok, const char* what) {
    if (!ok) { std::fprintf(stderr, "FAILED: %s\n", what); std::exit(1); }
}

struct Z { int a, b; };                       // a + b*phi, phi^2 = phi + 1
static Z mul(Z x, Z y) { return {x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b}; }
static bool negative(Z x) {                   // exact sign: 2x = (2a+b) + b*sqrt(5)
    long u = 2L * x.a + x.b, v = x.b;
    if (u >= 0 && v >= 0) return false;
    if (u <= 0 && v <= 0) return true;
    return u < 0 ? u * u > 5 * v * v : u * u < 5 * v * v;
}

struct Expected {
    const char* name;
    long order, involutions, fail12, fail13;
    int max_ilen, min_len;                    // min_len = 0 when there is no failure
    long suffix_mismatch, both_fail;
    std::vector<long> hist;                   // ilen = 1, 2, ...; empty if not tabulated
};

static const std::vector<Expected> TABLE = {
    {"A2", 6, 3, 0, 0, 2, 0, 0, 0, {}},
    {"A3", 24, 9, 0, 0, 3, 0, 4, 0, {}},
    {"A4", 120, 25, 0, 0, 4, 0, 44, 0, {}},
    {"A5", 720, 75, 0, 0, 5, 0, 352, 0, {}},
    {"A6", 5040, 231, 0, 0, 6, 0, 3012, 0, {}},
    {"A7", 40320, 763, 0, 0, 7, 0, 27090, 0, {}},
    {"A8", 362880, 2619, 0, 0, 8, 0, 260418, 0, {}},
    {"A9", 3628800, 9495, 0, 0, 9, 0, 2712990, 0, {}},
    {"B3", 48, 19, 0, 0, 3, 0, 8, 0, {}},
    {"B4", 384, 75, 0, 0, 4, 0, 126, 0, {}},
    {"B5", 3840, 311, 0, 0, 5, 0, 1842, 0, {}},
    {"B6", 46080, 1383, 0, 0, 6, 0, 26816, 0, {}},
    {"B7", 645120, 6511, 0, 0, 7, 0, 417360, 0, {}},
    {"D3", 24, 9, 0, 0, 3, 0, 4, 0, {}},      // = A3, cross-check only
    {"D4", 192, 43, 0, 0, 3, 0, 48, 0, {}},
    {"D5", 1920, 155, 0, 0, 5, 0, 1022, 0, {}},
    {"D6", 23040, 751, 0, 0, 5, 0, 13242, 0, {}},
    {"D7", 322560, 3255, 0, 0, 7, 0, 215492, 0, {}},
    {"D8", 5160960, 17039, 0, 0, 7, 0, 3539724, 0, {}},
    {"H3", 120, 31, 0, 3, 4, 7, 44, 0, {31, 52, 33, 3}},
    {"F4", 1152, 139, 0, 50, 5, 7, 624, 0, {139, 374, 396, 192, 50}},
    {"H4", 14400, 571, 0, 1746, 7, 8, 9470, 190, {571, 2854, 5032, 4196, 1567, 173, 6}},
    {"E6", 51840, 891, 0, 160, 8, 11, 36448, 0,
     {891, 6664, 15236, 16850, 9622, 2416, 150, 10}},
    {"E7", 2903040, 10207, 0, 10997, 9, 12, 2118710, 90,
     {10207, 139442, 531987, 919660, 802863, 385355, 102528, 9566, 1431}},
};

struct Group {
    int n;
    bool golden;                              // needs Z[phi] coordinates
    Z c[9][9];                                // s_i: v_j -= c[i][j] * v_i
    using Vec = std::array<Z, 9>;          // entries past n stay 0

    void edge(int i, int j, int m) {
        c[i][j] = c[j][i] = Z{-1, 0};
        if (m == 4) c[i][j] = Z{-2, 0};
        if (m == 5) c[i][j] = c[j][i] = Z{0, -1};
    }
    Group(char type, int rank) : n(rank), golden(type == 'H') {
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) c[i][j] = Z{i == j ? 2 : 0, 0};
        auto path = [&](int from, int to) { for (int i = from; i < to; i++) edge(i, i + 1, 3); };
        switch (type) {                       // labels as in the paper; 0-based here
            case 'A': path(0, n - 1); break;
            case 'B': edge(0, 1, 4); path(1, n - 1); break;
            case 'D': edge(0, 2, 3); edge(1, 2, 3); path(2, n - 1); break;
            case 'H': path(0, n - 2); edge(n - 2, n - 1, 5); break;
            case 'F': edge(0, 1, 3); edge(1, 2, 4); edge(2, 3, 3); break;
            case 'E': edge(0, 2, 3); edge(1, 3, 3); path(2, n - 1); break;
            default: require(false, "unknown Coxeter type");
        }
    }
    Vec reflect(const Vec& v, int i) const {
        Vec r = v;
        for (int j = 0; j < n; j++) { Z p = mul(c[i][j], v[i]); r[j].a -= p.a; r[j].b -= p.b; }
        return r;
    }
    uint64_t key(const Vec& v) const {        // injective: at most nine 7-bit fields
        uint64_t k = 0;
        auto put = [&](int x) { require(x >= -64 && x < 64, "coordinate range"); k = k << 7 | uint64_t(x + 64); };
        for (int i = 0; i < n; i++) { put(v[i].a); if (golden) put(v[i].b); else require(v[i].b == 0, "integrality"); }
        return k + 1;                         // 0 marks an empty hash slot
    }
};

static void check(const Expected& e) {
    const Group g(e.name[0], std::atoi(e.name + 1));
    const int n = g.n;

    // Enumerate W by breadth-first search. right[x*n+i] is the index of x*s_i.
    size_t cap = 16;
    int shift = 60;
    while (cap < 2 * size_t(e.order)) { cap *= 2; shift--; }
    std::vector<uint64_t> slot_key(cap, 0);
    std::vector<int> slot_val(cap), right;
    std::vector<Group::Vec> elem;
    std::vector<int> len;
    auto index = [&](const Group::Vec& v, int l) {
        const uint64_t k = g.key(v);
        size_t h = (k * 0x9E3779B97F4A7C15ull) >> shift;
        while (slot_key[h] && slot_key[h] != k) h = (h + 1) & (cap - 1);
        if (!slot_key[h]) {
            require(elem.size() < size_t(e.order), "group larger than its known order");
            slot_key[h] = k; slot_val[h] = int(elem.size());
            elem.push_back(v); len.push_back(l);
        }
        return slot_val[h];
    };
    Group::Vec rho{};
    std::fill_n(rho.begin(), n, Z{1, 0});
    index(rho, 0);
    for (size_t x = 0; x < elem.size(); x++)
        for (int i = 0; i < n; i++) {
            const Group::Vec v = elem[x];
            const int y = index(g.reflect(v, i), len[x] + 1);
            require((len[y] < len[x]) == negative(v[i]), "descent criterion");
            right.push_back(y);
        }
    const size_t N = elem.size();
    auto step = [&](int x, int i) { return right[size_t(x) * n + i]; };
    auto descent = [&](int x) { int i = 0; while (len[step(x, i)] >= len[x]) i++; return i; };
    // x * u^{-1}: peel letters off the right end of u and append them to x.
    auto times_inverse = [&](int x, int u) {
        while (u) { const int i = descent(u); x = step(x, i); u = step(u, i); }
        return x;
    };

    std::vector<int> inv(N);
    for (size_t x = 0; x < N; x++) inv[x] = times_inverse(0, int(x));

    std::vector<int> anc(N, 0), ilen(N, 0);
    std::vector<long> hist;
    long involutions = 0, fail12 = 0;
    for (size_t x = 1; x < N; x++) {
        if (inv[x] == int(x)) {
            anc[x] = int(x);
            involutions++;
        } else {
            bool tie = false;
            for (int i = 0; i < n; i++) {
                const int y = step(int(x), i);
                if (len[y] >= len[x]) continue;
                const int a = anc[y];
                if (len[a] > len[anc[x]]) { anc[x] = a; tie = false; }
                else if (len[a] == len[anc[x]] && a != anc[x]) tie = true;
            }
            fail12 += tie;
        }
        // a is an involution, so w^{-1} a = (a w)^{-1}.
        const int rest = inv[times_inverse(inv[x], anc[x])];
        require(len[anc[x]] + len[rest] == len[x], "length additivity");
        ilen[x] = 1 + ilen[rest];
        if (hist.size() < size_t(ilen[x])) hist.resize(ilen[x], 0);
        hist[ilen[x] - 1]++;
    }

    long fail13 = 0, mismatch = 0, both = 0;
    int min_len = 0;
    for (size_t x = 1; x < N; x++) {
        const int s = ilen[inv[x]];
        mismatch += s != ilen[x];
        if (ilen[x] > n) {
            if (!fail13++) min_len = len[x];  // elements are in order of length
            both += s > n;
        }
    }
    std::printf("%s: |W|=%zu inv=%ld C1.2fail=%ld C1.3fail=%ld max=%zu minlen=%d sufmis=%ld both=%ld hist=[",
                e.name, N, involutions, fail12, fail13, hist.size(), min_len, mismatch, both);
    for (size_t k = 0; k < hist.size(); k++) std::printf("%s%ld", k ? ", " : "", hist[k]);
    const bool ok = long(N) == e.order && involutions == e.involutions && fail12 == e.fail12 &&
                    fail13 == e.fail13 && int(hist.size()) == e.max_ilen && min_len == e.min_len &&
                    mismatch == e.suffix_mismatch && both == e.both_fail &&
                    (e.hist.empty() || hist == e.hist);
    std::printf("] %s\n", ok ? "MATCH" : "MISMATCH");
    std::fflush(stdout);
    require(ok, "computed values differ from the published table");
}

int main(int argc, char** argv) {
    long total = 0;
    int checked = 0;
    for (const Expected& e : TABLE) {
        if (argc > 1 && std::none_of(argv + 1, argv + argc, [&](const char* s) { return std::string(s) == e.name; }))
            continue;
        check(e);
        checked++;
        if (std::string(e.name) != "D3") total += e.order;
    }
    require(checked == (argc > 1 ? argc - 1 : int(TABLE.size())), "unknown or repeated group name");
    if (argc == 1) require(total == 13212606, "total number of distinct elements");
    std::printf("ALL %d GROUPS MATCH (%ld distinct elements).\n", checked, total);
}
