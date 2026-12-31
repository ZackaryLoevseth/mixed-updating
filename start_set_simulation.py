"""start_set_simulation.py - the simulation quoted under "Small examples" in the introduction.
Event-by-event simulation of the lambda-mixed Moran process on one layered graph with weighted edges, from two starting sets S and S' that contain each other.
Layers from bottom to top: a wide guard, a narrow buffer of 60 layers, the core (its layers get smaller upwards) and two top layers.  S = the lowest layer of
the core; S' = S and every layer below it.  Consecutive layers are completely joined, and the edge weight per vertex grows by the factor R = 10^6 from each
layer to the next one up, except in the last step, into the top layer.  Here lambda = 1/(1 + 1.2 beta(4)), and r = 4.
usage: gcc -O3 -march=native -shared -fPIC layered_simulation.c -o layered_simulation.so
       python3 start_set_simulation.py            (numpy; about four minutes on four cores)"""
import ctypes, json, os, time, numpy as np, multiprocessing as mp
_l=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'layered_simulation.so'))
def beta(r): return (r+(r*r-1)**.5)**2
def shares(n,R):
    """share of the edge weight of a vertex that goes to the next layer up, when the weight per vertex grows by the factor R per layer"""
    L=len(n); e=np.zeros(L); p=np.ones(L)
    for i in range(L-1): e[i+1]=n[i]*p[i]/(n[i+1]*R); p[i+1]=1-e[i+1]
    p[-1]=0.0; return p
def sizes(dcore,G,ng,nres,ntop,w,wr=.85):
    core=[]; x=ntop
    for i in range(dcore): x=x/w; core.append(round(x))
    res=[]; x=ng
    while x<nres: x/=wr; res.append(round(x))
    return res[::-1]+[ng]*G+core[::-1]+[ntop,ntop]
def design(r,fq,fo,d,nt,nres,G=60,ng=12,wr=.85,R=1e6):
    q=fq*beta(r); lam=1/(1+q); n=np.array(sizes(d+1,G,ng,nres,nt,fo/fq,wr)); p=shares(np.asarray(n,float),R); L=len(n); j=L-2-(d+1)
    S=np.zeros(L,int); S[j]=n[j]; S2=S.copy(); S2[:j]=n[:j]; return lam,n,p,S,S2,j
def one(a):
    n,p,k0,lam,r,cap,seed=a; n=np.asarray(n,np.int32); p=np.asarray(p,float); k0=np.asarray(k0,np.int32); s=ctypes.c_int64(); v=ctypes.c_void_p
    o=_l.run(len(n),n.ctypes.data_as(v),p.ctypes.data_as(v),k0.ctypes.data_as(v),ctypes.c_double(lam),ctypes.c_double(r),ctypes.c_int64(int(cap)),ctypes.c_uint64(int(seed)),ctypes.byref(s),0,ctypes.c_int64(1),None,None)
    return o,s.value
if __name__=='__main__':
    r=4.; lam,n,p,S,S2,j=design(r,1.2,.25,3,20,60000); N=int(n.sum()); t0=time.time(); reps=200; cap=2e10; seed=2026
    J=[(n,p,k0,lam,r,cap,seed+100003*i+k) for i,k0 in enumerate((S,S2)) for k in range(reps)]
    with mp.Pool(4) as P: o=P.map(one,J,chunksize=1)
    a,b=np.array(o[:reps]),np.array(o[reps:]); c=lambda x,v: int((x[:,0]==v).sum())
    print(json.dumps(dict(lam=lam,r=r,N=N,layers=len(n),core=[int(x) for x in n[j:]],size_S=int(S.sum()),size_S2=int(S2.sum()),runs=reps,S_took_over=c(a,1),S_died_out=c(a,0),
        S2_took_over=c(b,1),S2_died_out=c(b,0),unfinished=c(a,2)+c(b,2),mean_steps_over_N_S=a[:,1].mean()/N,mean_steps_over_N_S2=b[:,1].mean()/N),indent=1))
