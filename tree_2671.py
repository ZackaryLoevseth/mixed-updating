"""tree_2671.py - one more mutant lowers the fixation probability on a tree with 2671 vertices (Example 4.4 of the paper).

Tree: a path whose vertices have degrees 2,35,9,4, repeated 58 times, and then one of degree 2, with leaves added to reach
these degrees.  lambda = 1/7, r = 1 + s with s = 2e-9.  v = the leaf at the last vertex of the path, S' = all leaves, S = S' without v.

What is computed (notation of Lemma 4.3)
  pi    neutral fixation probabilities, exact rational numbers
  R(X)  derivative of the fixation probability at r = 1
  L_w   >= the largest change of R(X) when w enters or leaves X, over all X   (omega_w in the paper)
  B, g  >= the neutral means of the sums over t of Q(S_t) and of V(S_t), for all starting sets.
Then  fp(S') - fp(S)  lies within  2 s^2 B / (1 - s g)  of  pi(v) + s (R(S') - R(S)).

Method.  With the clock of rate N, let q(x,y) = lambda/d_y + delta/d_x be the rate of an ancestral line from x to its neighbour y, and let
A be minus the generator of two independent lines that are stopped when they meet, a matrix on the pairs of different vertices.  If
D_X(x,y) = 1 when exactly one of x, y is in X, and 0 otherwise, then the neutral mean of sum_t D_{S_t}(x,y) is N (A^-1 D_X)(x,y).  Now
  N Delta(X) = sum over pairs alpha(x,y) D_X(x,y)   (coefficients in the function alpha below),   so
  R(X) = sum alpha(x,y) (A^-1 D_X)(x,y) = sum xi(x,y) D_X(x,y),   xi = (A^T)^-1 alpha,   and   L_w = sum_y |xi(w,y)|  will do.
With the mean meeting times H = A^-1 1 one can take
  g = (lambda/N) sum_{pairs} H + delta sum_w d_w^-2 sum_{pairs of neighbours of w} H,
  B = sum over all updates x -> w of (lambda/d_x + delta/d_w) (pi(w) + L_w) H(x,w).
Leaves at the same vertex are exchangeable, so the unknowns are pairs of classes.

Rigour.  A^-1 has no negative entries, and A^-1 1 = H.  So an approximate solution h of A h = f whose residual is at most e in absolute value
differs from the exact one by at most e H, and for f = 1 with e < 1 this gives H <= h/(1-e).  For A^T the error in the sum norm is at most
max H times the sum norm of the residual.  All residuals and all bounds are computed with integers and fractions; floating point is used only
to find the approximate solutions.  The tests compare everything with a computation over all 2^N states on three small trees.

needs numpy and scipy; about 20 seconds.   usage: python3 tree_2671.py [periods [s as p/q]]
"""
import sys, itertools, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spla
from fractions import Fraction as F
from math import lcm
from decimal import Decimal, Context, ROUND_CEILING, ROUND_FLOOR
K = 90                                                            # approximate solutions are integers times 2^-K

class Tree:
    def __init__(self, deg, lam):
        self.lam, self.dl = lam, 1 - lam; p = self.p = len(deg); self.d = list(deg); self.n = [1] * p; self.leaf = {}; self.nb = [[] for _ in range(p)]
        for j in range(p - 1): self.nb[j].append(j + 1); self.nb[j + 1].append(j)
        for j in range(p):
            k = deg[j] - len(self.nb[j])
            if k: self.leaf[j] = len(self.d); self.nb[j].append(len(self.d)); self.nb.append([j]); self.d.append(1); self.n.append(k)
        self.m = len(self.d); self.N = sum(self.n)
        w = [F(1)] * self.m
        for j in range(1, p): w[j] = w[j - 1] * self.q(j - 1, j) / self.q(j, j - 1)
        for j, l in self.leaf.items(): w[l] = w[j] * self.q(j, l) / self.q(l, j)
        W = sum(a * b for a, b in zip(w, self.n)); self.pi = [a / W for a in w]
        for x in range(self.m):                                   # stationarity, exactly
            assert self.pi[x] * sum(self.n[y] * self.q(x, y) for y in self.nb[x]) == sum(self.n[y] * self.pi[y] * self.q(y, x) for y in self.nb[x])
        self.pairs = [(x, y) for x in range(self.m) for y in range(x, self.m) if x < y or self.n[x] > 1]
        self.ix = {o: i for i, o in enumerate(self.pairs)}
        self.size = [self.n[x] * self.n[y] if x < y else self.n[x] * (self.n[x] - 1) // 2 for x, y in self.pairs]
        self.c = lcm(self.lam.denominator, self.dl.denominator) * lcm(*self.d)            # c * A is an integer matrix
        I, J, V = [], [], []
        for i, (x, y) in enumerate(self.pairs):
            for a, b in ((x, y), (y, x)):                         # the line in class a moves, the other one, in class b, stays
                for t in self.nb[a]:
                    r = self.c * self.q(a, t); assert r.denominator == 1; r = int(r)
                    I.append(i); J.append(i); V.append(self.n[t] * r)
                    k = self.n[t] - (t == b)                      # vertices of class t that are not the position of the other line
                    if k: I.append(i); J.append(self.ix[min(t, b), max(t, b)]); V.append(-k * r)
        self.A = sp.csr_matrix((np.array(V, dtype=np.int64), (I, J)), shape=(len(self.pairs),) * 2); self.A.sum_duplicates()
        self.lu = spla.splu(self.A.astype(float).tocsc())
    def q(self, x, y): return self.lam / self.d[y] + self.dl / self.d[x]
    def solve(self, f, trans=False):
        """integers h with (c A) h ~ 2^K f, f a list of integers (for the transpose: any integers); returns h and the exact residual"""
        M = (self.A.T.tocsr() if trans else self.A); data = M.data.astype(object); idx = M.indices; ptr = M.indptr[:-1]; h = np.zeros(len(f), dtype=object); f = np.array(f, dtype=object)
        for it in range(8):
            res = f - np.add.reduceat(data * h[idx], ptr)
            big = max(abs(z) for z in res); shift = max(0, int(big).bit_length() - 60)
            if it == 7 or (it and big >= old): return h, res
            old = big; u = np.array([float(int(z) >> shift) for z in res]); w = self.lu.solve(u, 'T' if trans else 'N')
            h = h + np.array([int(round(z * 2.0 ** 20)) << shift >> 20 for z in w], dtype=object)
    def alpha(self):
        """coefficients of N Delta, one per pair of vertices (rational)"""
        lam, dl, pi, d, n, N = self.lam, self.dl, self.pi, self.d, self.n, self.N
        b = [lam / (2 * N) * sum(n[w] * (pi[w] / d[i] - pi[i] / d[w]) for w in self.nb[i]) for i in range(self.m)]; al = [b[x] + b[y] for x, y in self.pairs]
        for x in range(self.m):
            for y in self.nb[x]:
                if x < y: al[self.ix[x, y]] += lam * (pi[y] / d[x] + pi[x] / d[y]) / 2
        for w in range(self.m):
            for x, y in self.around(w): al[self.ix[x, y]] += dl * pi[w] / d[w] ** 2
        return al
    def around(self, w):
        """classes of the pairs of different neighbours of w"""
        nb = sorted(self.nb[w]); return [(x, y) for x, y in itertools.combinations_with_replacement(nb, 2) if x < y or self.n[x] > 1]
    def bounds(self, S1, v):
        """S1 = 0/1 per class, v = a class with one vertex in S1.  Returns pi(v), an interval for R(S1)-R(S1 minus v), and B, g"""
        lam, dl, pi, d, n, N, c = self.lam, self.dl, self.pi, self.d, self.n, self.N, self.c; m = len(self.pairs); one = 1 << K
        assert n[v] == 1 and S1[v]
        h, res = self.solve([c * one] * m); e = F(max(abs(z) for z in res), c * one); assert e < 1; H = [F(int(z), one) / (1 - e) for z in h]; Hmax = max(H)
        # difference of D for the two sets: only pairs with v change
        f = [0] * m
        for y in range(self.m):
            if y != v: f[self.ix[min(v, y), max(v, y)]] = -1 if S1[y] else 1
        h, res = self.solve([c * one * z for z in f]); e = F(max(abs(z) for z in res), c * one); al = self.alpha(); s = self.size
        mid = sum(al[i] * s[i] * int(h[i]) for i in range(m)) / one; err = sum(abs(al[i]) * s[i] for i in range(m)) * e * Hmax
        # xi: y = (sum of xi over the class of pairs) solves A^T y = (sum of alpha over the class of pairs)
        U = 1 << 2 * K; rhs = [al[i] * s[i] * c * one for i in range(m)]; r0 = [int(z) for z in rhs]; y, res = self.solve(r0, True)
        e1 = sum(abs(int(res[i]) + rhs[i] - r0[i]) for i in range(m)) / (c * one) * Hmax; L = [F(2) * e1] * self.m
        for i, (x, z) in enumerate(self.pairs):
            t = F(abs(int(y[i])), one)
            if x < z: L[x] += t / n[x]; L[z] += t / n[z]
            else: L[x] += 2 * t / n[x]
        g = lam / N * sum(H[i] * s[i] for i in range(m))
        for w in range(self.m):
            for x, z in self.around(w): g += dl * n[w] / F(d[w] ** 2) * H[self.ix[x, z]] * (n[x] * n[z] if x < z else F(n[x] * (n[x] - 1), 2))
        B = sum(n[x] * n[w] * (lam / d[x] + dl / d[w]) * (pi[w] + L[w]) * H[self.ix[min(x, w), max(x, w)]] for w in range(self.m) for x in self.nb[w])
        # second way to R(S1)-R(S1 minus v): sum of xi(v,y) (1 if y is not in S1, -1 if it is)
        mid2 = sum(F(int(y[i]), one) * f[i] for i in range(m)); assert abs(mid2 - mid) <= err + 2 * e1
        self.L = L; return pi[v], mid - err, mid + err, B, g, Hmax

def up(x, k):
    """x rounded up to a decimal with k significant digits, as text"""
    return str(Context(prec=k, rounding=ROUND_CEILING).divide(Decimal(x.numerator), Decimal(x.denominator)))
def down(x, k):
    """x rounded down to a decimal with k significant digits, as text"""
    return str(Context(prec=k, rounding=ROUND_FLOOR).divide(Decimal(x.numerator), Decimal(x.denominator)))

def brute(tr, S1, v, s):
    """values from all 2^N states of a small tree (floating point): fp at r = 1 + s, R, largest changes of R, largest means of the sums of V (here a) and Q (here d)"""
    vs = [(c, i) for c in range(tr.m) for i in range(tr.n[c])]; n = tr.N; ix = {u: k for k, u in enumerate(vs)}; lam, dl = float(tr.lam), float(tr.dl)
    nb = [[ix[e, j] for e in tr.nb[c] for j in range(tr.n[e])] for c, i in vs]; d = [len(x) for x in nb]; pi = [float(tr.pi[c]) for c, _ in vs]; M = 1 << n
    P0 = np.zeros((M, M)); P1 = np.zeros((M, M)); a = np.zeros(M); De = np.zeros(M); dd = np.zeros(M); Lw = [float(tr.L[c]) for c, _ in vs]
    for X in range(M):
        k = bin(X).count('1'); z = k / n; a[X] = lam * z * (1 - z)
        for w in range(n):
            aw = sum(X >> x & 1 for x in nb[w]) / d[w]; a[X] += dl / n * aw * (1 - aw)
            for x in nb[w]:
                J = X >> x & 1; Y = X | 1 << w if J else X & ~(1 << w); pB = lam / (n * d[x]); pD = dl / (n * d[w])
                P0[X, Y] += pB + pD; P1[X, Y] += pB * (1 + s * J) / (1 + s * z) + pD * (1 + s * J) / (1 + s * aw)
                if Y != X: De[X] += (pB * (J - z) + pD * (J - aw)) * (pi[w] if J else -pi[w]); dd[X] += (pB + pD) * (pi[w] + Lw[w])
    T = range(1, M - 1); Q0 = np.eye(M - 2) - P0[1:-1, 1:-1]; Q1 = np.eye(M - 2) - P1[1:-1, 1:-1]; z = lambda y: np.concatenate([[0], y, [0]])
    fp = np.concatenate([[0], np.linalg.solve(Q1, P1[1:-1, -1]), [1]]); R, Va, Vd = (z(np.linalg.solve(Q0, y[1:-1])) for y in (De, a, dd))
    p0 = np.array([sum(pi[w] for w in range(n) if X >> w & 1) for X in range(M)])
    chg = [max(abs(R[X] - R[X ^ 1 << w]) for X in range(M)) for w in range(n)]; X1 = sum(1 << ix[c, i] for c in range(tr.m) if S1[c] for i in range(tr.n[c])); X0 = X1 ^ 1 << ix[v, 0]
    return dict(maxerr=abs(fp - p0 - s * R).max(), R=R[X1] - R[X0], Lok=all(c <= l + 1e-12 for c, l in zip(chg, Lw)), L=max(Lw), chg=max(chg), a=Va.max(), d=Vd.max(), fp=fp[X1] - fp[X0])

def run(deg, lam, s, small=False):
    tr = Tree(deg, lam); v = tr.leaf[len(deg) - 1]; S1 = [1 if c >= tr.p else 0 for c in range(tr.m)]; p, lo, hi, B, g, Hm = tr.bounds(S1, v); e = 2 * s * s * B / (1 - s * g)
    if small:
        b = brute(tr, S1, v, float(s)); print('test: degrees', deg, 'N', tr.N, 's', s, '| R change %.12g, all states %.12g | L %.6g >= %.6g (%s) | B %.6g >= %.6g | g %.6g >= %.6g | bound %.6g >= largest error %.6g'
              % (float(lo + hi) / 2, b['R'], b['L'], b['chg'], b['Lok'], float(B), b['d'], float(g), b['a'], float(e / 2), b['maxerr'])); return
    print('N', tr.N, ' leaves', sum(tr.n[tr.p:]), ' pairs of classes', len(tr.pairs), ' largest degree', max(deg), ' lambda', lam, ' s', s)
    print('pi(v)        in [%s, %s]' % (down(p, 13), up(p, 13))); print("R(S')-R(S)   in [%s, %s]" % (down(lo, 13), up(hi, 13)))
    print('B          <= %s' % up(B, 7)); print('g          <= %s' % up(g, 9)); print('L_v        <= %s   largest mean meeting time <= %s (clock of rate N)' % (up(tr.L[v], 9), up(Hm, 9)))
    print("fp(S')-fp(S) in [%s, %s]" % (down(p + s * lo - e, 6), up(p + s * hi + e, 6)))
    return p, lo, hi, B, g, tr

if __name__ == '__main__':
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 58; s = F(sys.argv[2]) if len(sys.argv) > 2 else F(2, 10 ** 9)
    for deg, lam, t in (((2, 4, 2), F(1, 7), F(1, 20)), ((3, 2, 4, 2), F(1, 7), F(1, 50)), ((2, 5, 2), F(6, 7), F(1, 50))): run(deg, lam, t, True)
    run((2, 35, 9, 4) * k + (2,), F(1, 7), s)
