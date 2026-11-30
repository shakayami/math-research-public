# parametric (all omega) enumeration of the arithmetic bad set in (t,x)-space, x_d=omega_d<t,d>
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, itertools, time
from fractions import Fraction as Fr
from scipy.optimize import linprog
from forms import *
def vec(U,f):
    base,co,o=f
    u=[Fr(int(round(2*b)),2) for b in base]+[Fr(int(round(2*co.get(i,0))),2) for i in U]
    return u,Fr(int(round(2*o)),2)
class Piece:
    """affine subspace {u: E u = b} in reduced row echelon form (exact)"""
    def __init__(s,n,rows=None,piv=None): s.n=n; s.rows=rows or []; s.piv=piv or []
    def reduce(s,f):
        f=list(f); c=Fr(0)
        for (row,rhs),p in zip(s.rows,s.piv):
            if f[p]!=0:
                m=f[p]; f=[a-m*b for a,b in zip(f,row)]; c+=m*rhs
        return f,c   # <f_orig,u> = <f,u> + c on piece
    def add(s,f,val):
        f,c=s.reduce(f); val=val-c
        p=next((i for i,a in enumerate(f) if a!=0),None)
        if p is None: return None if val!=0 else s
        m=f[p]; f=[a/m for a in f]; val=val/m
        rows=[]; 
        for (row,rhs) in s.rows:
            if row[p]!=0:
                k=row[p]; row=[a-k*b for a,b in zip(row,f)]; rhs=rhs-k*val
            rows.append((row,rhs))
        return Piece(s.n,rows+[(f,val)],s.piv+[p])
    def dim(s): return s.n-len(s.rows)
    def eqs(s):
        if not s.rows: return None,None
        return np.array([[float(a) for a in row] for row,_ in s.rows]),np.array([float(r) for _,r in s.rows])
def region(U):
    n=4+len(U); A=[]; b=[]
    for j in range(12):
        v=list(D[j])+[0]*len(U); A.append(v); b.append(1); A.append([-a for a in v]); b.append(1)
    for k,i in enumerate(U):
        for s1 in (1,-1):
            for s2 in (1,-1):
                v=list(s1*D[i])+[0]*len(U); v[4+k]=s2; A.append(v); b.append(1)
    return np.array(A,float),np.array(b,float)
def lp_range(P,f,A,b):
    """(min,max) of <f,u> over closure of region ∩ piece; None if infeasible"""
    Ae,be=P.eqs(); c=np.array([float(a) for a in f]); out=[]
    for sg in (1,-1):
        r=linprog(sg*c,A_ub=A,b_ub=b,A_eq=Ae,b_eq=be,bounds=[(None,None)]*P.n,method="highs")
        if r.status!=0: return None
        out.append(sg*r.fun)
    return out
def interior(P,A,b):
    """max slack point of open region on piece; returns (slack,u) """
    Ae,be=P.eqs(); n=P.n
    r=linprog(np.r_[np.zeros(n),-1],A_ub=np.hstack([A,np.ones((len(A),1))]),b_ub=b,
              A_eq=None if Ae is None else np.hstack([Ae,np.zeros((len(Ae),1))]),b_eq=be,bounds=[(None,None)]*n+[(None,1)],method="highs")
    if r.status!=0: return -1,None
    return r.x[-1],r.x[:n]
def enumerate_bad(U,verbose=False,maxdim_report=99):
    n=4+len(U); A,b=region(U)
    cls=[]
    for r in R:
        rf,forms=facet_data(U,r)
        cls.append((vec(U,rf),[vec(U,f) for f in forms],r))
    # order: fewer alternatives first: facets whose forms list is long are more constraining; put rigid first
    res=[]; stats={"nodes":0}
    def impose(P,forms,cont):
        if not forms: return cont(P)
        (f,o)=forms[0]
        g,c=P.reduce(f)
        if all(a==0 for a in g):
            if (c-o).denominator==1: impose(P,forms[1:],cont)
            return
        rg=lp_range(P,f,A,b)
        if rg is None: return
        lo,hi=rg
        k=int(np.ceil(lo-float(o)-1e-7))
        while k+float(o)<=hi+1e-7:
            val=Fr(k)+o
            if lo+1e-9<float(val)<hi-1e-9 or (abs(lo-hi)<1e-9 and abs(float(val)-lo)<1e-7):
                Q=P.add(f,val)
                if Q is not None:
                    stats["nodes"]+=1
                    sl,u=interior(Q,A,b)
                    if sl>1e-9: impose(Q,forms[1:],cont)
            k+=1
    def rec(i,P):
        if i==len(cls):
            res.append(P); return
        rf,forms,r=cls[i]
        impose(P,[rf],lambda Q:rec(i+1,Q))
        impose(P,forms,lambda Q:rec(i+1,Q))
    rec(0,Piece(n))
    return res,stats,(A,b)
def canon(P):
    return tuple(sorted((tuple(row),rhs) for row,rhs in P.rows))
def signcheck(P,U,A,b):
    """is there a point of piece in region with x_d*<t,d> >0 or both =0 for each d, and t!=0? (LP over orthants)"""
    n=P.n; Ae,be=P.eqs(); wit=None
    for pat in itertools.product((1,-1,0),repeat=len(U)):
        A2=[list(a) for a in A]; b2=list(b); Q=P; ok=True
        extra=[]  # strict inequalities: rows a.u < 0  -> a.u + e <= 0
        for k,(i,p) in enumerate(zip(U,pat)):
            dv=[Fr(int(round(2*a)),2) for a in D[i]]+[Fr(0)]*len(U); xv=[Fr(0)]*n; xv[4+k]=Fr(1)
            if p==0:
                Q=Q.add(dv,Fr(0)) if Q is not None else None
                Q=Q.add(xv,Fr(0)) if Q is not None else None
            else:
                extra.append([-p*float(a) for a in dv]); extra.append([-p*float(a) for a in xv])
        if Q is None: continue
        Ae,be=Q.eqs()
        AA=np.vstack([A]+([np.array(extra)] if extra else [])); bb=np.r_[b,np.zeros(len(extra))]
        r=linprog(np.r_[np.zeros(n),-1],A_ub=np.hstack([AA,np.ones((len(AA),1))]),b_ub=bb,
              A_eq=None if Ae is None else np.hstack([Ae,np.zeros((len(Ae),1))]),b_eq=be,bounds=[(None,None)]*n+[(None,1)],method="highs")
        if r.status==0 and r.x[-1]>1e-9:
            u=r.x[:n]
            if np.abs(u[:4]).max()>1e-9 or Q.dim()>0:
                # need t != 0: if piece forces t=0 skip
                tfree=False
                for j in range(4):
                    e=[Fr(0)]*n; e[j]=Fr(1); g,c=Q.reduce(e)
                    if any(a!=0 for a in g) or c!=0: tfree=True
                if tfree: return pat,u,Q
    return None
if __name__=="__main__":
    todo=[U for U in reps if not {0,1,2}<=set(U) and len(U)>=2]
    if len(sys.argv)>1: todo=[todo[int(x)] for x in sys.argv[1].split(",")]
    for U in todo:
        t0=time.time()
        res,stats,(A,b)=enumerate_bad(U)
        uniq={canon(P):P for P in res}
        good=[]
        for P in uniq.values():
            w=signcheck(P,U,A,b)
            if w: good.append((P,w))
        print(U,"pieces",len(uniq),"sign-feasible with t!=0:",len(good),"dims",sorted(set(w[2].dim() for P,w in good)),"nodes",stats["nodes"],"time",round(time.time()-t0,1)); sys.stdout.flush()
        for P,(pat,u,Q) in good[:6]:
            om=[u[4+k]/(D[i]@u[:4]) if abs(D[i]@u[:4])>1e-12 else None for k,i in enumerate(U)]
            print("   dim",Q.dim(),"pat",pat,"t",np.round(u[:4],4),"x",np.round(u[4:],4),"omega",[None if o is None else round(o,4) for o in om])
