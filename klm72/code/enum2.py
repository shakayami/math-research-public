"""Enumeration of the admissible sets U (no frame) of the 12 lines, up to W(F4).

Recomputes the 35 orbits (including the empty set) and checks |A| = 2 det T numerically.
"""
import numpy as np, itertools, pickle, sys
from scipy.spatial import ConvexHull
from scipy.linalg import null_space
# Geometry constants (the 12 lines D spanned by the minimal vectors V of D4*, the roots of D4)
# are read from adm2.pkl; the admissible sets are recomputed from scratch and compared with it.
allreps,D,roots,V=pickle.load(open("adm2.pkl","rb"))
# group on 12 lines
def idx(v):
    for k,d in enumerate(D):
        if np.allclose(v,d) or np.allclose(v,-d): return k
gens=set()
for a in list(roots)+list(V):
    M=np.eye(4)-2*np.outer(a,a)/(a@a); gens.add(tuple(idx(M@d) for d in D))
G={tuple(range(12))}; fr=list(G)
while fr:
    new=[]
    for p in fr:
        for g in gens:
            q=tuple(g[p[i]] for i in range(12))
            if q not in G: G.add(q); new.append(q)
    fr=new
print("group order on lines",len(G))
def canon(S): return min(tuple(sorted(p[i] for i in S)) for p in G)
# volume criterion per independent subset S: vol_{4-k}(proj_{S^perp} P)*sqrt(det Gram)=2 det Gram
def passes(S):
    M=D[list(S)]; k=len(S)
    g=np.linalg.det(M@M.T)
    if g<1e-9: return None  # dependent
    if k==4: pv=1.0
    else:
        B=null_space(M)  # 4 x (4-k)
        pr=V@B
        pv=ConvexHull(pr).volume if 4-k>1 else pr.max()-pr.min()
    return (pv*np.sqrt(g), 2*g)
good={}
for k in range(1,5):
    for S in itertools.combinations(range(12),k):
        r=passes(S)
        if r is None: continue
        good[S]=abs(r[0]-r[1])<1e-9
    vals=sorted(set((round(passes(S)[0],6),round(passes(S)[1],6)) for S in itertools.combinations(range(12),k) if passes(S)))
    print(k,"(coef of vol A, coef of 2detT) values:",vals)
def adm(U):
    for k in range(1,5):
        for S in itertools.combinations(U,k):
            if S in good and not good[S]: return False
    return True
reps=set()
for k in range(0,13):
    c=0
    for U in itertools.combinations(range(12),k):
        if adm(U):
            reps.add(canon(U))
    print(k,len([r for r in reps if len(r)==k]))
reps=sorted(reps,key=lambda s:(len(s),s))
print("orbits incl empty:",len(reps))
old=set(allreps)
print("stored adm2.pkl not recomputed:",[s for s in old if s not in reps]); print("recomputed not stored:",[s for s in reps if s not in old])
# direct volume check
rng=np.random.default_rng(0)
for U in reps+[(0,1,2,3),(0,1,2,3,4)]:
    om=rng.uniform(.3,2,len(U)); P=V.copy()
    for o,i in zip(om,U):
        P=np.vstack([P+o*D[i]/2,P-o*D[i]/2]); P=P[ConvexHull(P).vertices]
    T=np.eye(4)+sum(o*np.outer(D[i],D[i]) for o,i in zip(om,U)) if U else np.eye(4)
    v=ConvexHull(P).volume
    print(U,"vol",round(v,6),"2detT",round(2*np.linalg.det(T),6),"nverts",len(P), "OK" if abs(v-2*np.linalg.det(T))<1e-7 else "MISMATCH")
# (adm2.pkl is not overwritten)
