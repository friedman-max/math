#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

/*
 * Fast floating-point Raney transducer scanner for max_run=2 (ALL primes with a
 * {1,2}-walk, which strictly includes every prime with min L_p <= 2*sqrt(3) = 3.4641016...).
 *
 * Uses double-precision floating-point arithmetic during Algorithm 21 pruning and
 * cycle evaluation (with tolerance tol), and prints full edge/word strings so an
 * exact arbitrary-precision verifier (e.g., check.py) can confirm counterexamples.
 */

typedef int64_t i64;
typedef __int128 i128;

static int is_prime(int n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    for (int d = 3; d * d <= n; d += 2)
        if (n % d == 0) return 0;
    return 1;
}

static i64 mod_pow(i64 a, i64 e, i64 m) {
    i64 r = 1 % m;
    a %= m;
    while (e > 0) {
        if (e & 1) r = (r * a) % m;
        a = (a * a) % m;
        e >>= 1;
    }
    return r;
}

static int is_covered_markoff(int p) {
    if (p % 5 == 0 || p % 5 == 1 || p % 5 == 4) return 1;
    if (p % 8 == 1 || p % 8 == 2 || p % 8 == 7) return 1;
    if (mod_pow(p, 6, 13) == 1 && mod_pow(p, 8, 17) == 1) return 1;
    if (mod_pow(p, 18, 37) == 1 && mod_pow(p, 20, 41) == 1) return 1;
    return 0;
}

static i64 gcd64(i64 a, i64 b) {
    while (b) { i64 t = a % b; a = b; b = t; }
    return a;
}

static i64 mod_inv(i64 a, i64 m) {
    i64 t = 0, nt = 1, r = m, nr = a % m;
    while (nr != 0) {
        i64 q = r / nr;
        i64 tt = t - q * nt; t = nt; nt = tt;
        i64 tr = r - q * nr; r = nr; nr = tr;
    }
    if (t < 0) t += m;
    return t;
}

typedef struct { i64 a, b, c, d; } Mat;

static uint64_t hash_mat(i64 a, i64 b, i64 c, i64 d) {
    uint64_t h = (uint64_t)a * 0x9e3779b97f4a7c15ULL;
    h ^= (uint64_t)b * 0xbf58476d1ce4e5b9ULL + (h >> 27) + (h << 13);
    h ^= (uint64_t)c * 0x94d049bb133111ebULL + (h >> 21) + (h << 17);
    h ^= (uint64_t)d * 0x517cc1b727220a95ULL + (h >> 19) + (h << 23);
    return h;
}

static int enum_db(int p, Mat *nodes) {
    int cnt = 0;
    for (int u = 1; u <= p; u++) {
        int vmax = p / u;
        for (int v = 1; v <= vmax; v++) {
            if (gcd64(u, v) != 1) continue;
            i64 rem = (i64)p - (i64)u * (i64)v;
            i64 m = (i64)u + (i64)v;
            i64 s = ((rem % m + m) % m) * mod_inv(v, m) % m;
            if (s == v) continue;
            if (s > v) s -= m;
            i64 c = (rem - s * v) / m;
            i64 b = c + s;
            if (b >= 0 && c >= 0) {
                nodes[cnt].a = b + u;
                nodes[cnt].b = b;
                nodes[cnt].c = c;
                nodes[cnt].d = c + v;
                cnt++;
            }
        }
    }
    return cnt;
}

static int find_node(const Mat *nodes, const int *ht, int hmask, i64 a, i64 b, i64 c, i64 d) {
    uint64_t h = hash_mat(a, b, c, d) & (uint64_t)hmask;
    while (1) {
        int idx = ht[h];
        if (idx < 0) return -1;
        if (nodes[idx].a == a && nodes[idx].b == b && nodes[idx].c == c && nodes[idx].d == d)
            return idx;
        h = (h + 1) & (uint64_t)hmask;
    }
}

#define MAX_WORD 256

typedef struct {
    i64 a, b, c, d;
    int lv, lrv, lw, lrw;
    uint16_t vlen, wlen;
    char V[MAX_WORD];
    char W[MAX_WORD];
} Frame;

typedef struct {
    int from, to;
    uint16_t vlen, wlen;
    char V[MAX_WORD];
    char W[MAX_WORD];
    uint8_t fv, frv, lv, lrv, v_mono;
    uint8_t fw, frw, lw, lrw, w_mono;
} Edge;

static void analyze_word(const char *s, int len, uint8_t *fc, uint8_t *fr, uint8_t *lc, uint8_t *lr, uint8_t *mono) {
    *fc = (s[0] == 'R') ? 1 : 0;
    int i = 0;
    while (i < len && s[i] == s[0]) i++;
    *fr = (uint8_t)i;
    if (i == len) {
        *lc = *fc;
        *lr = *fr;
        *mono = 1;
        return;
    }
    *mono = 0;
    *lc = (s[len - 1] == 'R') ? 1 : 0;
    int j = len - 1;
    while (j >= 0 && s[j] == s[len - 1]) j--;
    *lr = (uint8_t)(len - 1 - j);
}

// Convert LR string to runs array; returns number of runs
static int lr_to_runs(const char *s, int len, int *runs) {
    if (len == 0) return 0;
    int r = 0, cnt = 1;
    char cur = s[0];
    for (int i = 1; i < len; i++) {
        if (s[i] == cur) cnt++;
        else { runs[r++] = cnt; cur = s[i]; cnt = 1; }
    }
    runs[r++] = cnt;
    return r;
}

// Fast double lower bound underline_lambda for a sequence of runs
// Returns a conservative lower bound (double)
static double underline_lambda_d(const int *runs, int n) {
    double best = 0.0;
    int k = n - 1;
    for (int i = 0; i < n; i++) {
        int a = runs[i];
        int l_start = i & 1;
        int r_end = k - ((k - i) & 1) + 1;
        double x = 0.0;
        for (int j = l_start; j < i; j++) x = 1.0 / (runs[j] + x);
        double y = 0.0;
        for (int j = r_end - 1; j > i; j--) y = 1.0 / (runs[j] + y);
        double val = (double)a + x + y;
        if (val > best) best = val;
    }
    return best;
}

// Evaluate periodic lambda in double (for fast upper bound & ranking;
// exact comparison done in Python on reported results & close ties!)
static double periodic_lambda_d(const char *s, int len, int *runs_buf) {
    int n = lr_to_runs(s, len, runs_buf);
    if (n <= 1) return 1e30;
    if (s[0] == s[len - 1]) { runs_buf[0] += runs_buf[n - 1]; n--; }
    if (n <= 1) return 1e30;
    // Period of length n; double it if needed? No, compute using periodic CF directly (200 iter)
    // Wait: max over all cyclic cuts i = 0..n-1
    // Better: compute forward x_i = [0, b_{i+1}, b_{i+2}, ...] and backward y_i = [0, b_{i-1}, b_{i-2}, ...]
    // Start with 100 steps of periodicity for 1e-15 accuracy!
    double best = 0.0;
    for (int i = 0; i < n; i++) {
        double x = 0.0;
        for (int s = 80; s >= 1; s--) {
            x = 1.0 / (runs_buf[(i + s) % n] + x);
        }
        double y = 0.0;
        for (int s = 80; s >= 1; s--) {
            int idx = (i - s) % n;
            if (idx < 0) idx += n;
            y = 1.0 / (runs_buf[idx] + y);
        }
        double val = runs_buf[i] + x + y;
        if (val > best) best = val;
    }
    return best;
}

// Print canonical minimal primitive CF of LR cycle string
static void print_min_cf(const char *s, int len) {
    int runs[2048];
    int n = lr_to_runs(s, len, runs);
    if (n > 1 && s[0] == s[len - 1]) { runs[0] += runs[n - 1]; n--; }
    // Primitive period
    int per = n;
    for (int d = 1; d <= n / 2; d++) {
        if (n % d != 0) continue;
        int ok = 1;
        for (int i = 0; i < n; i++) {
            if (runs[i] != runs[i % d]) { ok = 0; break; }
        }
        if (ok) { per = d; break; }
    }
    int best = 0;
    for (int i = 1; i < per; i++) {
        for (int j = 0; j < per; j++) {
            int a = runs[(i + j) % per], b = runs[(best + j) % per];
            if (a < b) { best = i; break; }
            if (a > b) break;
        }
    }
    printf("[");
    for (int j = 0; j < per; j++) printf("%d", runs[(best + j) % per]);
    printf("]");
}

static void get_min_cf(const char *s, int len, int *out, int *out_len) {
    int runs[4096];
    int n = lr_to_runs(s, len, runs);
    if (n > 1 && s[0] == s[len - 1]) { runs[0] += runs[n - 1]; n--; }
    int per = n;
    for (int d = 1; d <= n / 2; d++) {
        if (n % d != 0) continue;
        int ok = 1;
        for (int i = 0; i < n; i++) if (runs[i] != runs[i % d]) { ok = 0; break; }
        if (ok) { per = d; break; }
    }
    int best = 0;
    for (int i = 1; i < per; i++) {
        for (int j = 0; j < per; j++) {
            int a = runs[(i + j) % per], b = runs[(best + j) % per];
            if (a < b) { best = i; break; }
            if (a > b) break;
        }
    }
    for (int j = 0; j < per; j++) out[j] = runs[(best + j) % per];
    *out_len = per;
}

static int cf_equal(const int *a, int la, const int *b, int lb) {
    if (la != lb) return 0;
    for (int i = 0; i < la; i++) if (a[i] != b[i]) return 0;
    return 1;
}

static void cf_rev_canon(const int *a, int la, int *out) {
    int rev[4096];
    for (int i = 0; i < la; i++) rev[i] = a[la - 1 - i];
    int best = 0;
    for (int i = 1; i < la; i++) {
        for (int j = 0; j < la; j++) {
            int x = rev[(i + j) % la], y = rev[(best + j) % la];
            if (x < y) { best = i; break; }
            if (x > y) break;
        }
    }
    for (int j = 0; j < la; j++) out[j] = rev[(best + j) % la];
}

// State-graph adjacency for fast iterative Algorithm 6.1
typedef struct {
    int from, to;
    int eid;
} SEdge;

typedef struct {
    int next;
    int eid;
} SAdj;

// Solve min L_p on the max_run=2 graph using Algorithm 6.1 with conservative float tolerance
// to never prune a true optimal or tied cycle!
static void solve_prime(int p, double tol) {
    int max_run = 2;
    Mat *nodes = malloc((size_t)p * sizeof(Mat));
    int n = enum_db(p, nodes);
    if (n != p) { fprintf(stderr, "BAD DB_p for %d\n", p); free(nodes); return; }

    int hsize = 1;
    while (hsize < 2 * p) hsize <<= 1;
    int hmask = hsize - 1;
    int *ht = malloc((size_t)hsize * sizeof(int));
    for (int i = 0; i < hsize; i++) ht[i] = -1;
    for (int i = 0; i < p; i++) {
        uint64_t h = hash_mat(nodes[i].a, nodes[i].b, nodes[i].c, nodes[i].d) & (uint64_t)hmask;
        while (ht[h] >= 0) h = (h + 1) & (uint64_t)hmask;
        ht[h] = i;
    }

    int ecap = p * 16 + 64, ecnt = 0;
    Edge *edges = malloc((size_t)ecap * sizeof(Edge));
    int *ehead = malloc((size_t)p * sizeof(int));
    int *enext = malloc((size_t)ecap * sizeof(int));
    for (int i = 0; i < p; i++) ehead[i] = -1;

    Frame *stk = malloc(1024 * sizeof(Frame));
    int scap = 1024;

    for (int u = 0; u < p; u++) {
        i64 a0 = nodes[u].a, b0 = nodes[u].b, c0 = nodes[u].c, d0 = nodes[u].d;
        int sp = 0;
        Frame f0;
        f0.a = a0 + b0; f0.b = b0; f0.c = c0 + d0; f0.d = d0;
        f0.lv = 0; f0.lrv = 1; f0.lw = 2; f0.lrw = 0; f0.vlen = 1; f0.wlen = 0; f0.V[0] = 'L';
        stk[sp++] = f0;
        f0.a = a0; f0.b = a0 + b0; f0.c = c0; f0.d = c0 + d0;
        f0.lv = 1; f0.lrv = 1; f0.lw = 2; f0.lrw = 0; f0.vlen = 1; f0.wlen = 0; f0.V[0] = 'R';
        stk[sp++] = f0;

        while (sp > 0) {
            Frame f = stk[--sp];
            int ok = 1;
            while (1) {
                if (f.a <= f.c) {
                    f.c -= f.a; f.d -= f.b;
                    if (f.wlen >= MAX_WORD - 1) { fprintf(stderr, "WORD OVERFLOW p=%d\n", p); ok = 0; break; }
                    f.W[f.wlen++] = 'L';
                    if (f.lw == 0) { f.lrw++; if (f.lrw > max_run) { ok = 0; break; } }
                    else { f.lw = 0; f.lrw = 1; }
                } else if (f.b >= f.d) {
                    f.a -= f.c; f.b -= f.d;
                    if (f.wlen >= MAX_WORD - 1) { fprintf(stderr, "WORD OVERFLOW p=%d\n", p); ok = 0; break; }
                    f.W[f.wlen++] = 'R';
                    if (f.lw == 1) { f.lrw++; if (f.lrw > max_run) { ok = 0; break; } }
                    else { f.lw = 1; f.lrw = 1; }
                } else break;
            }
            if (!ok) continue;
            if (f.a > f.b && f.c < f.d) {
                int v = find_node(nodes, ht, hmask, f.a, f.b, f.c, f.d);
                if (v < 0 || f.wlen == 0) { fprintf(stderr, "BAD EDGE p=%d\n", p); continue; }
                if (ecnt >= ecap) {
                    ecap *= 2;
                    edges = realloc(edges, (size_t)ecap * sizeof(Edge));
                    enext = realloc(enext, (size_t)ecap * sizeof(int));
                }
                Edge *e = &edges[ecnt];
                e->from = u; e->to = v;
                e->vlen = f.vlen; e->wlen = f.wlen;
                memcpy(e->V, f.V, f.vlen); e->V[f.vlen] = 0;
                memcpy(e->W, f.W, f.wlen); e->W[f.wlen] = 0;
                analyze_word(e->V, e->vlen, &e->fv, &e->frv, &e->lv, &e->lrv, &e->v_mono);
                analyze_word(e->W, e->wlen, &e->fw, &e->frw, &e->lw, &e->lrw, &e->w_mono);
                enext[ecnt] = ehead[u];
                ehead[u] = ecnt++;
            } else {
                if (f.vlen >= MAX_WORD - 1) { fprintf(stderr, "V OVERFLOW p=%d\n", p); continue; }
                if (sp + 2 >= scap) {
                    scap *= 2;
                    stk = realloc(stk, (size_t)scap * sizeof(Frame));
                }
                if (f.lv == 1 || f.lrv < max_run) {
                    Frame g = f;
                    g.a = f.a + f.b; g.c = f.c + f.d;
                    g.V[g.vlen++] = 'L';
                    if (g.lv == 0) g.lrv++; else { g.lv = 0; g.lrv = 1; }
                    stk[sp++] = g;
                }
                if (f.lv == 0 || f.lrv < max_run) {
                    Frame g = f;
                    g.b = f.a + f.b; g.d = f.c + f.d;
                    g.V[g.vlen++] = 'R';
                    if (g.lv == 1) g.lrv++; else { g.lv = 1; g.lrv = 1; }
                    stk[sp++] = g;
                }
            }
        }
    }

    // Build state graph (K = 4, S = 16*p) and prune dead states (no infinite forward or backward walk)
    int K = 4, S = p * 16;
    int *outdeg = calloc((size_t)S, sizeof(int));
    int *indeg = calloc((size_t)S, sizeof(int));
    int secap = S * 4 + 64, secnt = 0;
    SEdge *sedges = malloc((size_t)secap * sizeof(SEdge));
    int *fhead = malloc((size_t)S * sizeof(int));
    int *rhead = malloc((size_t)S * sizeof(int));
    SAdj *fadj = malloc((size_t)secap * sizeof(SAdj));
    SAdj *radj = malloc((size_t)secap * sizeof(SAdj));
    for (int i = 0; i < S; i++) { fhead[i] = -1; rhead[i] = -1; }

    for (int u = 0; u < p; u++) {
        if (ehead[u] < 0) continue;
        for (int sv = 0; sv < K; sv++) {
            int lv = sv >> 1, lrv = (sv & 1) + 1;
            for (int sw = 0; sw < K; sw++) {
                int lw = sw >> 1, lrw = (sw & 1) + 1;
                int s = (u * K + sv) * K + sw;
                for (int ei = ehead[u]; ei >= 0; ei = enext[ei]) {
                    Edge *e = &edges[ei];
                    if (e->fv == lv && lrv + e->frv > max_run) continue;
                    if (e->fw == lw && lrw + e->frw > max_run) continue;
                    int nlv = e->lv;
                    int nlrv = (e->v_mono && e->fv == lv) ? (lrv + e->lrv) : e->lrv;
                    int nlw = e->lw;
                    int nlrw = (e->w_mono && e->fw == lw) ? (lrw + e->lrw) : e->lrw;
                    int ns = (e->to * K + (nlv * 2 + nlrv - 1)) * K + (nlw * 2 + nlrw - 1);
                    if (secnt >= secap) {
                        secap *= 2;
                        sedges = realloc(sedges, (size_t)secap * sizeof(SEdge));
                        fadj = realloc(fadj, (size_t)secap * sizeof(SAdj));
                        radj = realloc(radj, (size_t)secap * sizeof(SAdj));
                    }
                    sedges[secnt] = (SEdge){s, ns, ei};
                    fadj[secnt] = (SAdj){fhead[s], secnt}; fhead[s] = secnt;
                    radj[secnt] = (SAdj){rhead[ns], secnt}; rhead[ns] = secnt;
                    outdeg[s]++; indeg[ns]++;
                    secnt++;
                }
            }
        }
    }

    // Prune states with outdeg==0 or indeg==0 iteratively
    uint8_t *alive = calloc((size_t)S, 1);
    int *q = malloc((size_t)S * sizeof(int));
    int qh = 0, qt = 0;
    for (int s = 0; s < S; s++) {
        if (outdeg[s] > 0 && indeg[s] > 0) alive[s] = 1;
        else q[qt++] = s;
    }
    while (qh < qt) {
        int s = q[qh++];
        for (int a = rhead[s]; a >= 0; a = radj[a].next) {
            int pr = sedges[radj[a].eid].from;
            if (alive[pr]) {
                outdeg[pr]--;
                if (outdeg[pr] == 0) { alive[pr] = 0; q[qt++] = pr; }
            }
        }
        for (int a = fhead[s]; a >= 0; a = fadj[a].next) {
            int nx = sedges[fadj[a].eid].to;
            if (alive[nx]) {
                indeg[nx]--;
                if (indeg[nx] == 0) { alive[nx] = 0; q[qt++] = nx; }
            }
        }
    }

    int *se_to_idx = NULL, *ae_from = NULL, *ae_to = NULL, *ae_eid = NULL, *afhead = NULL, *afnext = NULL;
    int nalive = 0;
    for (int s = 0; s < S; s++) nalive += alive[s];
    if (nalive == 0) {
        printf("p=%6d  NO_{1,2}_WALK!\n", p);
        fflush(stdout);
        goto cleanup;
    }

    // Algorithm 6.1 on the surviving state-edges (only alive->alive)!
    // Track path as dynamic array of eid's of length k.
    // To avoid huge memory, store paths of length k in flat arrays.
    // Wait: first find a fast upper bound alpha via short cycles (up to length 24) on alive edges!
    double alpha = 2.0 * sqrt(3.0) + 1e-12;
    int best_se_start = -1; (void)best_se_start;

    // Quick DFS / BFS on alive graph to get initial alpha by looking at strongly connected components?
    // Even simpler: just start Algorithm 6.1 with alpha = 2*sqrt(3)!
    // Wait: for Algorithm 6.1, paths of length k that survive pruning shrink quickly once alpha is found.
    // Better: use DFS with random/greedy walk to find a cycle and tighten alpha first!
    {
        int *vis = calloc((size_t)S, sizeof(int));
        int *pos = calloc((size_t)S, sizeof(int));
        int *stk_s = malloc((size_t)(S + 1) * sizeof(int));
        int *stk_se = malloc((size_t)(S + 1) * sizeof(int));
        int rbuf[4096];
        char vbuf[8192], wbuf[8192];
        int trials = 0;
        for (int start = 0; start < S && trials < 200; start++) {
            if (!alive[start] || vis[start]) continue;
            trials++;
            // Walk greedily following alive edges until revisit
            int len = 0;
            int cur = start;
            while (len < 1000) {
                if (vis[cur] == trials) {
                    int cstart = pos[cur];
                    int clen = len - cstart;
                    if (clen >= 1 && clen <= 100) {
                        int vl = 0, wl = 0, ok = 1;
                        for (int j = cstart; j < len; j++) {
                            Edge *e = &edges[sedges[stk_se[j]].eid];
                            if (vl + e->vlen >= 8000 || wl + e->wlen >= 8000) { ok = 0; break; }
                            memcpy(vbuf + vl, e->V, e->vlen); vl += e->vlen;
                            memcpy(wbuf + wl, e->W, e->wlen); wl += e->wlen;
                        }
                        if (ok) {
                            double lv = periodic_lambda_d(vbuf, vl, rbuf);
                            double lw = periodic_lambda_d(wbuf, wl, rbuf);
                            double l = lv > lw ? lv : lw;
                            if (l < alpha) alpha = l;
                        }
                    }
                    break;
                }
                if (vis[cur] != 0) break;
                vis[cur] = trials;
                pos[cur] = len;
                int chosen = -1;
                for (int a = fhead[cur]; a >= 0; a = fadj[a].next) {
                    int se = fadj[a].eid;
                    if (alive[sedges[se].to]) { chosen = se; break; }
                }
                if (chosen < 0) break;
                stk_s[len] = cur;
                stk_se[len] = chosen;
                len++;
                cur = sedges[chosen].to;
            }
        }
        free(vis); free(pos); free(stk_s); free(stk_se);
    }

    // Actually, for Algorithm 6.1: keep alive edge-paths of length k (as list of sedges!)
    // Since we already know alpha <= 2*sqrt(3), we use a fast iterative loop on length k.
    // To keep memory small and speed blazing, store each path's sedge sequence + V, W strings?
    // Wait: just store each path's sedge sequence and reconstruct V, W from sedges (usually small!).
    se_to_idx = malloc((size_t)secnt * sizeof(int));
    int ne = 0;
    for (int i = 0; i < secnt; i++) {
        if (alive[sedges[i].from] && alive[sedges[i].to]) se_to_idx[i] = ne++;
        else se_to_idx[i] = -1;
    }
    ae_from = malloc((size_t)ne * sizeof(int));
    ae_to = malloc((size_t)ne * sizeof(int));
    ae_eid = malloc((size_t)ne * sizeof(int));
    afhead = malloc((size_t)S * sizeof(int));
    afnext = malloc((size_t)ne * sizeof(int));
    for (int i = 0; i < S; i++) afhead[i] = -1;
    for (int i = 0; i < secnt; i++) {
        int idx = se_to_idx[i];
        if (idx < 0) continue;
        ae_from[idx] = sedges[i].from;
        ae_to[idx] = sedges[i].to;
        ae_eid[idx] = sedges[i].eid;
        afnext[idx] = afhead[ae_from[idx]];
        afhead[ae_from[idx]] = idx;
    }

    // Good paths of length k: store flat array of ints (npaths * k)
    // Wait: also avoid allocating huge arrays when p is large:
    // Cap at MAX_PATHS = 2000000
    int max_k = 120;
    int MAX_PATHS = 2000000;
    int npaths = 0;
    int pcap = ne + 16;
    int *paths = malloc((size_t)pcap * sizeof(int));
    int rbuf[8192];
    char vbuf[16384], wbuf[16384];

    // k = 1: all alive edges whose underline_lambda <= alpha + tol
    for (int idx = 0; idx < ne; idx++) {
        Edge *e = &edges[ae_eid[idx]];
        if (ae_from[idx] == ae_to[idx]) {
            double lv = periodic_lambda_d(e->V, e->vlen, rbuf);
            double lw = periodic_lambda_d(e->W, e->wlen, rbuf);
            double l = lv > lw ? lv : lw;
            if (l < alpha) alpha = l;
        }
        int nv = lr_to_runs(e->V, e->vlen, rbuf);
        if (underline_lambda_d(rbuf, nv) > alpha + tol) continue;
        int nw = lr_to_runs(e->W, e->wlen, rbuf);
        if (underline_lambda_d(rbuf, nw) > alpha + tol) continue;
        paths[npaths++] = idx;
    }
    // Re-prune k=1 against updated alpha
    {
        int nn = 0;
        for (int i = 0; i < npaths; i++) {
            int idx = paths[i];
            Edge *e = &edges[ae_eid[idx]];
            int nv = lr_to_runs(e->V, e->vlen, rbuf);
            if (underline_lambda_d(rbuf, nv) > alpha + tol) continue;
            int nw = lr_to_runs(e->W, e->wlen, rbuf);
            if (underline_lambda_d(rbuf, nw) > alpha + tol) continue;
            paths[nn++] = idx;
        }
        npaths = nn;
    }

    int terminated = 0;
    int term_k = 0, term_m = 0, term_t = 0;
    // Note: store a hash of active length-(k-1) paths to do O(1) extension check!
    // Even simpler: we ONLY need to extend path P by outgoing alive edges of ae_to[P[k-1]]
    // AND check the suffix of length k-1? Wait: if we simply index active paths by their
    // prefix of length k-1! Actually, just sort or hash active paths of length k-1!
    // Better yet: maintain active paths grouped by `ae_from[P[0]]`? Even better:
    // Use a simple open-address hash table mapping (k-1)-tuple -> 1 (for suffix check)
    // OR even simpler: a hash table mapping (k-1)-prefix -> list of last edges!
    // That makes Step 1 O(npaths * avg_deg) instead of O(npaths * p)!

    for (int k = 2; k <= max_k; k++) {
        if (npaths == 0) {
            printf("p=%6d  EMPTY at k=%d alpha=%.12f (nalive=%d)\n", p, k, alpha, nalive);
            fflush(stdout);
            break;
        }
        // Build hash map from prefix P[0..k-3] (length k-2) to linked list of path indices
        int km1 = k - 1;
        int km2 = k - 2;
        size_t hsz = 16;
        while (hsz < (size_t)npaths * 2) hsz <<= 1;
        size_t hmk = hsz - 1;
        int *hhead = malloc(hsz * sizeof(int));
        memset(hhead, -1, hsz * sizeof(int));
        int *hnext = malloc((size_t)npaths * sizeof(int));

        for (int i = 0; i < npaths; i++) {
            const int *pt = paths + (size_t)i * km1;
            uint64_t h = 0x9e3779b97f4a7c15ULL;
            for (int j = 0; j < km2; j++) {
                h ^= (uint64_t)pt[j] * 0xbf58476d1ce4e5b9ULL + (h >> 27) + (h << 13);
            }
            size_t slot = h & hmk;
            hnext[i] = hhead[slot];
            hhead[slot] = i;
        }

        int ncap = npaths * 2 + 64;
        if (ncap > MAX_PATHS) ncap = MAX_PATHS;
        int *npaths_arr = malloc((size_t)ncap * (size_t)k * sizeof(int));
        if (!npaths_arr) {
            printf("p=%6d  OOM at k=%d npaths=%d alpha=%.12f\n", p, k, npaths, alpha);
            free(hhead); free(hnext);
            free(paths);
            goto cleanup;
        }
        int nn = 0;
        int new_alpha = 0;
        int overflow = 0;

        for (int i = 0; i < npaths && !overflow; i++) {
            const int *pt = paths + (size_t)i * km1;
            const int *suff = pt + 1;
            uint64_t h = 0x9e3779b97f4a7c15ULL;
            for (int j = 0; j < km2; j++) {
                h ^= (uint64_t)suff[j] * 0xbf58476d1ce4e5b9ULL + (h >> 27) + (h << 13);
            }
            int end_s = ae_to[pt[km1 - 1]];
            for (int j = hhead[h & hmk]; j >= 0; j = hnext[j]) {
                const int *qt = paths + (size_t)j * km1;
                int match = 1;
                for (int t = 0; t < km2; t++) {
                    if (qt[t] != suff[t]) { match = 0; break; }
                }
                if (!match) continue;
                int last_e = qt[km1 - 1];
                if (ae_from[last_e] != end_s) continue;
                // Reconstruct V, W
                int vl = 0, wl = 0, ok = 1;
                for (int t = 0; t < km1; t++) {
                    Edge *e = &edges[ae_eid[pt[t]]];
                    if (vl + e->vlen >= 16000 || wl + e->wlen >= 16000) { ok = 0; break; }
                    memcpy(vbuf + vl, e->V, e->vlen); vl += e->vlen;
                    memcpy(wbuf + wl, e->W, e->wlen); wl += e->wlen;
                }
                Edge *el = &edges[ae_eid[last_e]];
                if (!ok || vl + el->vlen >= 16000 || wl + el->wlen >= 16000) continue;
                memcpy(vbuf + vl, el->V, el->vlen); vl += el->vlen;
                memcpy(wbuf + wl, el->W, el->wlen); wl += el->wlen;

                int nv = lr_to_runs(vbuf, vl, rbuf);
                if (underline_lambda_d(rbuf, nv) > alpha + tol) continue;
                int nw = lr_to_runs(wbuf, wl, rbuf);
                if (underline_lambda_d(rbuf, nw) > alpha + tol) continue;

                // Cycle check
                if (ae_from[pt[0]] == ae_to[last_e]) {
                    double lv = periodic_lambda_d(vbuf, vl, rbuf);
                    double lw = periodic_lambda_d(wbuf, wl, rbuf);
                    double l = lv > lw ? lv : lw;
                    if (l < alpha) { alpha = l; new_alpha = 1; }
                }

                if (nn >= ncap) {
                    if (ncap >= MAX_PATHS) { overflow = 1; break; }
                    ncap *= 2;
                    if (ncap > MAX_PATHS) ncap = MAX_PATHS;
                    npaths_arr = realloc(npaths_arr, (size_t)ncap * (size_t)k * sizeof(int));
                }
                int *dst = npaths_arr + (size_t)nn * k;
                memcpy(dst, pt, (size_t)km1 * sizeof(int));
                dst[km1] = last_e;
                nn++;
            }
        }
        free(hhead); free(hnext);
        free(paths);
        paths = npaths_arr;
        npaths = nn;

        if (overflow) {
            printf("p=%6d  OVERFLOW at k=%d alpha=%.12f (nalive=%d)\n", p, k, alpha, nalive);
            fflush(stdout);
            goto cleanup;
        }

        if (new_alpha) {
            int n2 = 0;
            for (int i = 0; i < npaths; i++) {
                const int *pt = paths + (size_t)i * k;
                int vl = 0, wl = 0;
                for (int t = 0; t < k; t++) {
                    Edge *e = &edges[ae_eid[pt[t]]];
                    memcpy(vbuf + vl, e->V, e->vlen); vl += e->vlen;
                    memcpy(wbuf + wl, e->W, e->wlen); wl += e->wlen;
                }
                int nv = lr_to_runs(vbuf, vl, rbuf);
                if (underline_lambda_d(rbuf, nv) > alpha + tol) continue;
                int nw = lr_to_runs(wbuf, wl, rbuf);
                if (underline_lambda_d(rbuf, nw) > alpha + tol) continue;
                if (n2 != i) memcpy(paths + (size_t)n2 * k, pt, (size_t)k * sizeof(int));
                n2++;
            }
            npaths = n2;
        }

        // Check stopping condition for several t candidates
        if (k >= 4 && npaths > 0 && npaths <= 200000) {
            int ts[3];
            ts[0] = (int)sqrt((double)k); if (ts[0] < 1) ts[0] = 1;
            ts[1] = k / 4; if (ts[1] < 1) ts[1] = 1;
            ts[2] = k / 3; if (ts[2] < 1) ts[2] = 1;
            for (int ti = 0; ti < 3 && !terminated; ti++) {
                int t = ts[ti];
                if (ti > 0 && (t == ts[0] || (ti == 2 && t == ts[1]))) continue;
                int m = k - 2 * t - 1;
                if (m < 1) continue;
                // Check uniqueness of m-segment -> next edge
                size_t sz = 16;
                while (sz < (size_t)npaths * 2) sz <<= 1;
                size_t mk = sz - 1;
                int *tab_i = malloc(sz * sizeof(int));
                int *tab_nx = malloc(sz * sizeof(int));
                memset(tab_i, -1, sz * sizeof(int));
                int ok = 1;
                for (int i = 0; i < npaths && ok; i++) {
                    const int *ms = paths + (size_t)i * k + t;
                    int nx = ms[m];
                    uint64_t h = 0x9e3779b97f4a7c15ULL;
                    for (int j = 0; j < m; j++)
                        h ^= (uint64_t)ms[j] * 0xbf58476d1ce4e5b9ULL + (h >> 27) + (h << 13);
                    size_t slot = h & mk;
                    while (1) {
                        int prev = tab_i[slot];
                        if (prev < 0) {
                            tab_i[slot] = i;
                            tab_nx[slot] = nx;
                            break;
                        }
                        const int *pms = paths + (size_t)prev * k + t;
                        int eq = 1;
                        for (int j = 0; j < m; j++) if (pms[j] != ms[j]) { eq = 0; break; }
                        if (eq) {
                            if (tab_nx[slot] != nx) ok = 0;
                            break;
                        }
                        slot = (slot + 1) & mk;
                    }
                }
                if (ok) {
                    // Extract cycles of functional graph on m-segments!
                    // Map each m-segment index to next m-segment index (-1 if absent)
                    int *slot_of_i = malloc((size_t)npaths * sizeof(int));
                    int *nxt_path = malloc((size_t)npaths * sizeof(int));
                    int *vis = calloc((size_t)npaths, sizeof(int));
                    for (int i = 0; i < npaths; i++) {
                        const int *ms = paths + (size_t)i * k + t;
                        uint64_t h = 0x9e3779b97f4a7c15ULL;
                        for (int j = 0; j < m; j++)
                            h ^= (uint64_t)ms[j] * 0xbf58476d1ce4e5b9ULL + (h >> 27) + (h << 13);
                        size_t slot = h & mk;
                        while (1) {
                            int prev = tab_i[slot];
                            const int *pms = paths + (size_t)prev * k + t;
                            int eq = 1;
                            for (int j = 0; j < m; j++) if (pms[j] != ms[j]) { eq = 0; break; }
                            if (eq) { slot_of_i[i] = prev; break; }
                            slot = (slot + 1) & mk;
                        }
                    }
                    // For each unique representative `i` (where slot_of_i[i] == i), find target of ms[1..m]
                    for (int i = 0; i < npaths; i++) {
                        nxt_path[i] = -1;
                        if (slot_of_i[i] != i) continue;
                        const int *ms1 = paths + (size_t)i * k + t + 1;
                        uint64_t h = 0x9e3779b97f4a7c15ULL;
                        for (int j = 0; j < m; j++)
                            h ^= (uint64_t)ms1[j] * 0xbf58476d1ce4e5b9ULL + (h >> 27) + (h << 13);
                        size_t slot = h & mk;
                        while (1) {
                            int prev = tab_i[slot];
                            if (prev < 0) break;
                            const int *pms = paths + (size_t)prev * k + t;
                            int eq = 1;
                            for (int j = 0; j < m; j++) if (pms[j] != ms1[j]) { eq = 0; break; }
                            if (eq) { nxt_path[i] = prev; break; }
                            slot = (slot + 1) & mk;
                        }
                    }

                    // Extract cycles
                    int max_cyc = 256, ncyc = 0;
                    double cyc_lam[256], cyc_lv[256], cyc_lw[256];
                    int cyc_len[256];
                    int cyc_cflen_v[256], cyc_cflen_w[256];
                    char *cyc_V[256], *cyc_W[256];
                    int *cyc_cfV[256], *cyc_cfW[256];
                    double best_lam = 1e30;
                    int *pos = malloc((size_t)npaths * sizeof(int));
                    int *seq = malloc((size_t)npaths * sizeof(int));

                    for (int i = 0; i < npaths; i++) {
                        if (slot_of_i[i] != i || vis[i]) continue;
                        int len = 0, cur = i;
                        int tag = i + 1;
                        while (cur >= 0 && vis[cur] == 0) {
                            vis[cur] = tag;
                            pos[cur] = len;
                            seq[len++] = cur;
                            cur = nxt_path[cur];
                        }
                        if (cur >= 0 && vis[cur] == tag) {
                            int cs = pos[cur];
                            int cl = len - cs;
                            int vl = 0, wl = 0;
                            for (int j = cs; j < len; j++) {
                                int eidx = paths[(size_t)seq[j] * k + t + m];
                                Edge *e = &edges[ae_eid[eidx]];
                                memcpy(vbuf + vl, e->V, e->vlen); vl += e->vlen;
                                memcpy(wbuf + wl, e->W, e->wlen); wl += e->wlen;
                            }
                            vbuf[vl] = 0; wbuf[wl] = 0;
                            double lv = periodic_lambda_d(vbuf, vl, rbuf);
                            double lw = periodic_lambda_d(wbuf, wl, rbuf);
                            double l = lv > lw ? lv : lw;
                            if (l < best_lam) best_lam = l;
                            if (ncyc < max_cyc) {
                                cyc_lam[ncyc] = l;
                                cyc_lv[ncyc] = lv;
                                cyc_lw[ncyc] = lw;
                                cyc_len[ncyc] = cl;
                                cyc_V[ncyc] = strdup(vbuf);
                                cyc_W[ncyc] = strdup(wbuf);
                                cyc_cfV[ncyc] = malloc((size_t)(vl + 4) * sizeof(int));
                                cyc_cfW[ncyc] = malloc((size_t)(wl + 4) * sizeof(int));
                                get_min_cf(vbuf, vl, cyc_cfV[ncyc], &cyc_cflen_v[ncyc]);
                                get_min_cf(wbuf, wl, cyc_cfW[ncyc], &cyc_cflen_w[ncyc]);
                                ncyc++;
                            }
                        }
                    }

                    if (ncyc > 0) {
                        terminated = 1;
                        term_k = k; term_m = m; term_t = t;
                        // Inspect ALL cycles within 1e-8 of best_lam!
                        int nmin = 0;
                        int anomalies = 0;
                        int first_min = -1;
                        char sym_flag = '?';
                        int n_uniq_cf = 0;
                        int uniq_len[64];
                        int *uniq_cf[64];

                        for (int c = 0; c < ncyc; c++) {
                            if (cyc_lam[c] > best_lam + 1e-8) continue;
                            nmin++;
                            if (first_min < 0) first_min = c;
                            int eq = cf_equal(cyc_cfV[c], cyc_cflen_v[c], cyc_cfW[c], cyc_cflen_w[c]);
                            int revV[4096], revW[4096];
                            cf_rev_canon(cyc_cfV[c], cyc_cflen_v[c], revV);
                            cf_rev_canon(cyc_cfW[c], cyc_cflen_w[c], revW);
                            int rev = cf_equal(revV, cyc_cflen_v[c], cyc_cfW[c], cyc_cflen_w[c]);
                            int sym = cf_equal(cyc_cfV[c], cyc_cflen_v[c], revV, cyc_cflen_v[c]);
                            double diff_vw = fabs(cyc_lv[c] - cyc_lw[c]);
                            if (!eq && !rev) anomalies |= 1; // NOT equal AND NOT reversal!
                            if (diff_vw > 1e-9) anomalies |= 2; // lambda(xi) != lambda(p*xi)!
                            if (eq && sym) sym_flag = 'S';
                            else if (eq && !sym) sym_flag = 'A';
                            else if (!eq && rev) sym_flag = 'R';
                            else sym_flag = 'X';

                            // Add canonical up-to-reversal CFs to uniq list
                            for (int side = 0; side < 2; side++) {
                                const int *cf = side == 0 ? cyc_cfV[c] : cyc_cfW[c];
                                const int *rcf = side == 0 ? revV : revW;
                                int clen = side == 0 ? cyc_cflen_v[c] : cyc_cflen_w[c];
                                // pick lex smaller of cf, rcf
                                int use_rev = 0;
                                for (int j = 0; j < clen; j++) {
                                    if (rcf[j] < cf[j]) { use_rev = 1; break; }
                                    if (rcf[j] > cf[j]) break;
                                }
                                const int *canon = use_rev ? rcf : cf;
                                int found = 0;
                                for (int u = 0; u < n_uniq_cf; u++) {
                                    if (cf_equal(canon, clen, uniq_cf[u], uniq_len[u])) { found = 1; break; }
                                }
                                if (!found && n_uniq_cf < 64) {
                                    uniq_len[n_uniq_cf] = clen;
                                    uniq_cf[n_uniq_cf] = malloc((size_t)clen * sizeof(int));
                                    memcpy(uniq_cf[n_uniq_cf], canon, (size_t)clen * sizeof(int));
                                    n_uniq_cf++;
                                }
                            }
                        }
                        if (n_uniq_cf > 1) anomalies |= 4; // NON-UNIQUE CF up to reversal!

                        printf("p=%6d k=%2d(%d,%d) alpha=%.12f sym=%c nmin=%d uniq=%d anom=%d ",
                               p, term_k, term_m, term_t, best_lam, sym_flag, nmin, n_uniq_cf, anomalies);
                        if (first_min >= 0) {
                            printf("lV=%.12f lW=%.12f per=%d ", cyc_lv[first_min], cyc_lw[first_min], cyc_cflen_v[first_min]);
                            if (anomalies || best_lam > 3.40 || term_k >= 35 || cyc_cflen_v[first_min] >= 40) {
                                printf("\n  *** V=%s\n  *** W=%s\n", cyc_V[first_min], cyc_W[first_min]);
                            } else {
                                printf("V=");
                                print_min_cf(cyc_V[first_min], (int)strlen(cyc_V[first_min]));
                            }
                        }
                        printf("\n");
                        if (anomalies) {
                            for (int c = 0; c < ncyc; c++) {
                                if (cyc_lam[c] > best_lam + 1e-8) continue;
                                printf("  [ANOM cyc %d] lV=%.14f lW=%.14f V=%s W=%s\n",
                                       c, cyc_lv[c], cyc_lw[c], cyc_V[c], cyc_W[c]);
                            }
                        }
                        fflush(stdout);
                        for (int u = 0; u < n_uniq_cf; u++) free(uniq_cf[u]);
                    }
                    for (int c = 0; c < ncyc; c++) {
                        free(cyc_V[c]); free(cyc_W[c]);
                        free(cyc_cfV[c]); free(cyc_cfW[c]);
                    }
                    free(pos); free(seq);
                    free(slot_of_i); free(nxt_path); free(vis);
                }
                free(tab_i); free(tab_nx);
            }
            if (terminated) break;
        }
    }

    if (!terminated && npaths > 0) {
        printf("p=%6d  MAX_K=%d npaths=%d alpha=%.12f (nalive=%d)\n", p, max_k, npaths, alpha, nalive);
        fflush(stdout);
    }

    free(paths);
cleanup:
    free(se_to_idx); free(ae_from); free(ae_to); free(ae_eid); free(afhead); free(afnext);
    free(nodes); free(ht); free(edges); free(ehead); free(enext); free(stk);
    free(outdeg); free(indeg); free(sedges); free(fhead); free(rhead); free(fadj); free(radj);
    free(alive); free(q);
}

int main(int argc, char **argv) {
    int p_lo = 2, p_hi = 10000;
    double tol = 1e-6;
    if (argc >= 3) { p_lo = atoi(argv[1]); p_hi = atoi(argv[2]); }
    if (argc >= 4) { tol = atof(argv[3]); }

    clock_t t0 = clock();
    int cnt = 0;
    for (int p = p_lo; p <= p_hi; p++) {
        if (!is_prime(p)) continue;
        if (p == 2 || p == 3 || p == 67) continue;
        if (is_covered_markoff(p)) continue;
        cnt++;
        solve_prime(p, tol);
    }
    double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("Done: solved %d uncovered primes in [%d, %d] in %.2fs.\n", cnt, p_lo, p_hi, dt);
    return 0;
}
