"""strip_inequalities.py - exact rational checks of the inequalities (S1), (S2), (S3) of Section 5 on complete strips of the kind used in Section 9.
A layer is described by a[i] = D_i/D_{i+1} (its degree divided by the degree of the next layer up) and p[i] = share of its neighbours in the next layer up;
e = 1-p; e = 0 in the first layer of a strip, p = 0 in the last one.  The functions of (S1), (S2), (S3) are used with their square roots and sines rounded to
rationals (any positive function that satisfies the inequalities will do).
Names: T(r) = beta(r); o = type of a period; omega = its widening factor; oB, oL, oG = core, launcher, guard types; par = (l,R,e*) for lambda < 1/2 and
(l,m,R,e*,rho') for lambda > 1/2.  Printed: for (S1) and (S2) the largest value of (drift)/(function), which must be negative, and the factor by which the function
falls per period; for (S3) the smallest value, which must be positive.
usage: python3 strip_inequalities.py   (Python 3, no packages, about 15 seconds)"""
from fractions import Fraction as F
import math, itertools, random

def T(r): r=float(r); return (r+math.sqrt(max(r*r-1,0)))**2
def rat(x,k=10**9): return F(round(float(x)*k),k)
def down2(x): return math.floor(100*x)/100                       # rounded down to two decimals

class Strip:
    """periods = list of (type o, omega) from bottom to top; par = (l,R,es) for lam<1/2, (l,m,R,es,wd) for lam>1/2"""
    def __init__(self,lam,periods,par):
        self.lam=lam; self.q=q=(1-lam)/lam; self.par=par; self.periods=periods
        a=[];p=[];self.start=[];self.kind=[]            # kind[i] = (period index, position inside the period)
        for t,(o,om) in enumerate(periods):
            w=o/q; self.start.append(len(a)); es=par[2] if lam<F(1,2) else par[3]; e0=F(0) if t==0 else es
            if lam<F(1,2):
                l,R,_=par; assert w<1
                pp=[1-e0]
                for j in range(1,l): pp.append(1-pp[-1]/(w*R))
                x=om*es*w**(-(l-1))*F(R)**(1-l)/pp[-1]; pp.append(x/(1+x)); aa=[F(1,R)]*l+[F(R)**l]
            else:
                l,m,R,_,wd=par; Rm=F(R)**m; assert w>1
                pp=[1-e0]
                for j in range(1,l): pp.append(1-pp[-1]/(w*Rm))
                kap=w**(l-1)*pp[-1]*(wd/(1-wd/R))**(m*l-1)/(om*es); self.kappa=kap
                x=F(R)**(m-1)/kap; pp.append(x/(1+x)); pp+=[wd/R]*(m*l-1); aa=[1/Rm]*l+[F(R)]*(m*l)
            self.kind+=[(t,j) for j in range(len(aa))]; a+=aa; p+=pp
        p[-1]=F(0); self.a=a; self.p=p; self.L=len(a)
    def widths(self):
        """exact sizes of the first layers of the periods, relative to the first one, from the edge count n_i p_i D_i = n_{i+1} e_{i+1} D_{i+1}"""
        n=F(1); out=[n]; st=set(self.start[1:])
        for i in range(self.start[-1]):
            n*=self.p[i]*self.a[i]/(1-self.p[i+1])
            if i+1 in st: out.append(n)
        return out
    def hsteps(self,r,cs,ct):
        l=self.par[0]; q=self.q; s=[]
        for t,j in self.kind:
            o=self.periods[t][0]
            if j<l: s.append(rat(float(q)/math.sqrt(float(o*ct))))
            else: s.append(1/(4*r*r*q) if self.lam<F(1,2) else rat(math.sqrt(float(cs/q))))
        return s
    def ksteps(self):
        l=self.par[0]; q=self.q
        return [rat(1/math.sqrt(float(self.periods[t][0]))) if j<l else (F(1,4) if self.lam<F(1,2) else rat(math.sqrt(float(q)))) for t,j in self.kind]
    def Lh(self,i,s,r,c):
        """(L_c h)_i / h_i"""
        lam=self.lam; dl=1-lam; p=self.p[i]; e=1-p; a=self.a[i]; v=-dl
        if p: v+=r*p*(lam*c+dl*a)*s[i]-lam*c*p*a
        if e:
            b=1/self.a[i-1]; v+=r*e*(lam*c+dl*b)/s[i-1]-lam*c*e*b
        return v
    def kdrift(self,i,s):
        lam=self.lam; dl=1-lam; p=self.p[i]; e=1-p; v=F(0)
        if p: v+=p*(lam*self.a[i]+dl)*(s[i]-1)
        if e: v+=e*(lam/self.a[i-1]+dl)*(1/s[i-1]-1)
        return v
    def S1(self,r,cs,ct,types):
        s=self.hsteps(r,cs,ct); worst=None
        for i,(t,j) in enumerate(self.kind):
            if t==len(self.periods)-1 or self.periods[t][0] not in types: continue
            for c in (cs,ct):
                v=self.Lh(i,s,r,c)
                if worst is None or v>worst[0]: worst=(v,t,j,c)
        th=[]
        for t in range(len(self.periods)-1):
            x=F(1)
            for i in range(self.start[t],self.start[t+1]): x*=s[i]
            if self.periods[t][0] in types: th.append(math.log(x.numerator)-math.log(x.denominator))
        return worst,min(th)
    def S2(self):
        s=self.ksteps(); worst=max((self.kdrift(i,s),t,j) for i,(t,j) in enumerate(self.kind) if t<len(self.periods)-1)
        fall=min(sum(-math.log(s[i]) for i in range(self.start[t],self.start[t+1])) for t in range(len(self.periods)-1))
        return worst,fall
    def S3(self,r,o,eps):
        """min over the inner layers 1..l-1 of every period of type o of (Lambda psi)/psi"""
        lam=self.lam; dl=1-lam; l=self.par[0]; w=o/self.q; nu=math.sqrt(float(lam*(1-eps)/(w*dl))); worst=None
        sn=[math.sin(math.pi*j/l) for j in range(l+1)]; rho=[None]+[F(nu*sn[j+1]/sn[j]).limit_denominator(10**12) for j in range(1,l-1)]   # rho[j] = psi_{j+1}/psi_j
        for t,(oo,om) in enumerate(self.periods):
            if oo!=o: continue
            for j in range(1,l):
                i=self.start[t]+j; p=self.p[i]; e=1-p; a=self.a[i]; b=1/self.a[i-1]
                up=rho[j] if j+1<l else F(0); dn=1/rho[j-1] if j>1 else F(0)
                v=lam*r*(1-eps)*(p*a*up+e*b*dn)+dl*r*(p*up+e*dn)-(lam*(p*a+e*b)+dl)
                if worst is None or v<worst: worst=v
        return worst

def case(lam,r1,r2,oB,oL,oG,par,eps,cstar):
    q=(1-lam)/lam; adm=(T(r2)<float(q)) if lam<F(1,2) else (float(r2)*T(r2)<float(1/q))
    order=T(r2)/float(r2)<float(oB)<T(r1)<float(oL)<T(r2)<float(oG) and (lam>F(1,2) or oG<q)
    H=F(1,2); one=F(1)
    A=Strip(lam,[(oG,H),(oG,H),(oG,H),(oG,one),(oG,one),(oL,one),(oL,one),(oL,one)],par)       # cone, buffer, launcher
    B=Strip(lam,[(oG,one),(oG,one),(oG,one),(oB,one),(oB,one),(oB,one)],par)                     # guard, core
    out=dict(lam=lam,r=(r1,r2),types=(oB,oL,oG),admissible=adm,types_in_order=order,
             widths_A=[str(x) for x in A.widths()],widths_B=[str(x) for x in B.widths()])
    sc={'0  r=1':(one,one,one,(oB,oL,oG)),'I  r1, all c':(r1,1/r1,one,(oL,oG)),'II  r2, c<=c*':(r2,1/r2,cstar,(oB,oG)),'III r2, all c':(r2,1/r2,one,(oG,))}
    for nm,(r,cs,ct,ty) in sc.items():
        res=[S.S1(r,cs,ct,ty) for S in (A,B)]; out['S1 '+nm]=(float(max(x[0][0] for x in res)),'log10 of the factor per period >= %.2f'%down2(min(x[1] for x in res)/math.log(10)))
    res=[S.S2() for S in (A,B)]; out['S2']=(float(max(x[0][0] for x in res)),'log10 of the factor per period >= %.2f'%down2(min(x[1] for x in res)/math.log(10)))
    out['S3 (r1,core)']=float(B.S3(r1,oB,eps)); out['S3 (r2,core)']=float(B.S3(r2,oB,eps)); out['S3 (r2,launcher)']=float(A.S3(r2,oL,eps))
    out['layers']=(A.L,B.L)
    return out

if __name__=='__main__':
    for args in ((F(1,50),F(5,2),F(3),F(16),F(28),F(42),(112,10**5,F(4,10**4)),F(1,1000),F(1,3)+F(1,1000)),
                 (F(99,100),F(21,10),F(5,2),F(12),F(19),F(30),(10,140,10**6,F(17,10**5),F(92,100)),F(1,1000),F(2,5)+F(1,1000))):
        for k,v in case(*args).items(): print(k,':',tuple(map(str,v)) if k in('r','types') else v)
        print()
