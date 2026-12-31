"""monotone_small_graphs.py - is the fixation probability monotone in the mutant set and in r on small graphs?

For every connected graph with n vertices (nauty-geng), every lambda and r of a grid and every mutant set S we solve
the linear system for fp_r(S), and look at
   D_set = min over S, v not in S, r, lambda of fp_r(S + v) - fp_r(S)
   D_r   = min over S (not empty, not everything), lambda and successive r < r' of the grid of fp_r'(S) - fp_r(S).
Error estimate: if A x = b is the system (A = minus the generator on the transient states, an M-matrix), then
|x - x_computed| <= max|b - A x_computed| * max_S E_S[T], since the row sums of A^-1 are the mean absorption times.
The residual is itself computed in double precision, so this is an estimate and not a rigorous bound.
Values of r below 1 need no check: fp_{1/r}(S) = 1 - fp_r(V minus S).

usage: python3 monotone_small_graphs.py n "l1,l2,..." "r1,r2,..." [part parts]
"""
import sys, subprocess, numpy as np

def graph6(line):
    b = [c - 63 for c in line]; n = b[0]; bits = []
    for c in b[1:]:
        bits += [(c >> k) & 1 for k in range(5, -1, -1)]
    nb = [0] * n; k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: nb[i] |= 1 << j; nb[j] |= 1 << i
            k += 1
    return n, nb

def fixation(n, nb, lams, rs):
    """array x[l, r, S] of fixation probabilities, and the largest error estimate"""
    M = 1 << n; S = np.arange(M)
    pop = np.array([bin(s).count('1') for s in range(M)])
    deg = [bin(m).count('1') for m in nb]
    L = np.asarray(lams, float)[:, None, None]; R = np.asarray(rs, float)[None, :, None]
    A = np.zeros((len(lams), len(rs), M, M))
    w = R * pop + (n - pop)                                   # total fitness, [1, r, S]
    wv = [R * pop[S & nb[v]] + deg[v] - pop[S & nb[v]] for v in range(n)]
    for u in range(n):
        mu = (S >> u) & 1; fu = np.where(mu, R, 1.0)
        for v in range(n):
            if not (nb[u] >> v) & 1: continue
            mv = (S >> v) & 1
            p = (L * fu / w / deg[u] + (1 - L) / n * fu / wv[v]) * (mu != mv)
            T = np.where(mu, S | (1 << v), S & ~(1 << v))
            A[:, :, S, T] -= p; A[:, :, S, S] += p
    b = -A[:, :, 1:M-1, M-1]; A = A[:, :, 1:M-1, 1:M-1]
    rhs = np.stack([b, np.ones_like(b)], -1)
    sol = np.linalg.solve(A, rhs)
    res = np.abs(rhs - A @ sol)
    maxT = sol[..., 1].max(-1)
    err = (res[..., 0].max(-1) + 1e-15) * maxT * (1 + 1e-6)
    x = np.zeros((len(lams), len(rs), M)); x[:, :, 1:M-1] = sol[..., 0]; x[:, :, M-1] = 1
    return x, err.max()

def main():
    n = int(sys.argv[1]); lams = [float(z) for z in sys.argv[2].split(',')]; rs = [float(z) for z in sys.argv[3].split(',')]
    part, parts = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 4 else (0, 1)
    G = subprocess.run(['nauty-geng', '-c', '-q', str(n)], capture_output=True, check=True).stdout.split()[part::parts]
    M = 1 << n; S = np.arange(M); best = {'set': (9., ), 'r': (9., )}; err = 0.; bad = 0
    for g in G:
        m, nb = graph6(g); assert m == n
        x, e = fixation(n, nb, lams, rs); err = max(err, e)
        for v in range(n):
            T = S[(S >> v) & 1 == 0]; D = x[:, :, T | (1 << v)] - x[:, :, T]
            i = np.unravel_index(D.argmin(), D.shape); bad += int((D <= 2 * e).sum())
            if D[i] < best['set'][0]: best['set'] = (float(D[i]), g.decode(), 'lambda', lams[i[0]], 'r', rs[i[1]], 'S', int(T[i[2]]), 'v', v)
        if len(rs) > 1:
            D = (x[:, 1:] - x[:, :-1])[:, :, 1:M-1]; i = np.unravel_index(D.argmin(), D.shape); bad += int((D <= 2 * e).sum())
            if D[i] < best['r'][0]: best['r'] = (float(D[i]), g.decode(), 'lambda', lams[i[0]], 'r', rs[i[1]], rs[i[1]+1], 'S', int(i[2]) + 1)
    print('n', n, 'graphs', len(G), 'lambdas', lams, 'r', rs, 'part', part, parts)
    print('  smallest gain from one more mutant', best['set']); print('  smallest gain from the next r', best['r'])
    print('  largest error estimate %.3g' % err, ' differences not above twice the error estimate:', bad, flush=True)

if __name__ == '__main__': main()
