"""random_graph_checks.py - exact checks on small random connected graphs (3 to 9 vertices) of (1) the drift bound of Lemma 2.2, with h supported on a random vertex set A and the boundary term I(S),
(2) the two drift inequalities behind Proposition 10.1, (3) the bound E[T] <= N(N-1)/(8 pi_min^2) at r = 1 used for Theorem 1.6 (graphs with at most 5 vertices, exact absorption times).
usage: python3 random_graph_checks.py   (Python 3, no packages)"""
from fractions import Fraction as F
import random, itertools
def rgraph(n,p,rng):
    while True:
        A=[set() for _ in range(n)]
        for i in range(n):
            for j in range(i):
                if rng.random()<p: A[i].add(j); A[j].add(i)
        seen={0}; st=[0]
        while st:
            x=st.pop()
            for y in A[x]-seen: seen.add(y); st.append(y)
        if len(seen)==n: return A
def rates(A,S,lam,r):
    """dict (x,w) -> rate of the update x->w in the rate-N clock"""
    n=len(A); dl=1-lam; c=F(n)/(n+(r-1)*len(S)); R={}
    for w in range(n):
        m=len(A[w]&S)
        for x in A[w]:
            f=r if x in S else 1
            R[x,w]=lam*c*f/len(A[x])+dl*f/(len(A[w])+(r-1)*m)
    return R,c
def solve(M,b):
    """exact Gaussian elimination"""
    n=len(M); M=[row[:]+[v] for row,v in zip(M,b)]
    for i in range(n):
        p=next(j for j in range(i,n) if M[j][i]!=0); M[i],M[p]=M[p],M[i]; iv=1/M[i][i]; M[i]=[v*iv for v in M[i]]
        for j in range(n):
            if j!=i and M[j][i]!=0:
                f=M[j][i]; M[j]=[a-f*b_ for a,b_ in zip(M[j],M[i])]
    return [row[-1] for row in M]
def neutral_bound(seed=2,trials=60):
    """largest value of E[T] / (N(N-1)/(8 pi_min^2)) over random graphs, all starting sets, exact"""
    rng=random.Random(seed); worst=F(0)
    for t in range(trials):
        n=rng.randint(3,5); A=rgraph(n,rng.choice([.3,.6]),rng); lam=F(rng.randint(0,20),20); dl=1-lam; d=[len(a) for a in A]
        P=lambda y,x: (lam/d[x]+dl/d[y])                               # line y -> x
        M=[[ (P(y,x) if y in A[x] else F(0)) if y!=x else -sum(P(x,z) for z in A[x]) for y in range(n)] for x in range(n)]; M[0]=[F(1)]*n
        pi=solve(M,[F(1)]+[F(0)]*(n-1)); assert min(pi)>0
        states=[set(c) for k in range(1,n) for c in itertools.combinations(range(n),k)]; idx={frozenset(S):i for i,S in enumerate(states)}
        B=[[F(0)]*len(states) for _ in states]
        for i,S in enumerate(states):
            R,_=rates(A,S,lam,F(1))
            for (x,w),v in R.items():
                S2=S|{w} if x in S else S-{w}
                if S2!=S:
                    B[i][i]+=v/n; j=idx.get(frozenset(S2))
                    if j is not None: B[i][j]-=v/n
        ET=solve(B,[F(1)]*len(states)); worst=max(worst,max(ET)/(F(n*(n-1))/(8*min(pi)**2)))
    return float(worst)
def main(seed=1,trials=400):
    rng=random.Random(seed); worst1=None; cnt=0; worst7a=None; worst7b=None
    for t in range(trials):
        n=rng.randint(3,9); A=rgraph(n,rng.choice([.3,.5,.7]),rng); d=[len(a) for a in A]; lam=F(rng.randint(1,19),20); dl=1-lam; r=F(rng.randint(10,60),10)
        S=set(rng.sample(range(n),rng.randint(1,n-1))); Aset=set(rng.sample(range(n),rng.randint(1,n))); h=[F(rng.randint(0,20),rng.randint(1,9)) if v in Aset else F(0) for v in range(n)]
        R,c=rates(A,S,lam,r)
        assert sum(R.values())==n                                   # total rate N
        drift=sum(v*h[w] for (x,w),v in R.items() if x in S and w not in S)-sum(v*h[w] for (x,w),v in R.items() if x not in S and w in S)
        bound=sum(r*sum((lam*c/d[x]+dl/d[w])*h[w] for w in A[x])-(lam*c*sum(F(1,d[y]) for y in A[x])+dl)*h[x] for x in S&Aset)
        bound+=r*sum(h[w]*sum(lam/d[x]+dl/d[w] for x in A[w]&S-Aset) for w in Aset)          # I(S)
        assert drift<=bound; cnt+=1
        rho=max(F(d[x],d[y]) for x in range(n) for y in A[x])
        for kind in 'ab':
            if kind=='a': rr=rho**2+F(rng.randint(0,3),10); g=d
            else:
                if lam<F(1,2): continue
                rr=1+(rho-1)*(2*lam-1)/lam; g=[1]*n
            for _ in range(20):
                S2=set(rng.sample(range(n),rng.randint(1,n-1))); R2,_c=rates(A,S2,lam,rr)
                dr=sum(v*g[w] for (x,w),v in R2.items() if x in S2 and w not in S2)-sum(v*g[w] for (x,w),v in R2.items() if x not in S2 and w in S2)
                assert dr>=0
                if kind=='a': worst7a=dr if worst7a is None else min(worst7a,dr)
                else: worst7b=dr if worst7b is None else min(worst7b,dr)
    return cnt,float(worst7a),float(worst7b)
if __name__=='__main__':
    print('drift bound of Lemma 2.2: cases checked; smallest drift in Proposition 10.1(a), (b):',main(1,1000)); print('largest E[T] divided by the bound N(N-1)/(8 pi_min^2):',neutral_bound())
