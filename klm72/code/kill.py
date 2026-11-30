# exact certificates to kill residual pieces: W2_S quadratic (q_{z,S} <= 0 on whole affine piece)
import sys,os,pickle,itertools; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fractions import Fraction as Fr
from forms import D,V,roots
F2=lambda a: Fr(int(round(2*a)),2)
Dq=[[F2(a) for a in d] for d in D]
def param(rows,piv,n):
    """exact parametrization u = u0 + sum_j w_j N_j of {rows} (rref)"""
    free=[j for j in range(n) if j not in piv]
    u0=[Fr(0)]*n
    for (row,rhs),p in zip(rows,piv): u0[p]=rhs
    N=[]
    for j in free:
        v=[Fr(0)]*n; v[j]=Fr(1)
        for (row,rhs),p in zip(rows,piv): v[p]=-row[j]
        N.append(v)
    return u0,N
def quad_on_piece(z,S,U,u0,N):
    """q(u)=|w|^2-<t,w>, w=z-sum_{k in S} x_k d_k ; returns (M,l,c) in piece coords"""
    k=len(N)
    # w_i and t_i as affine functions of params: lists [const, coefs...]
    def aff(vec):  # vec: n-vector of Fractions -> affine function of params
        return [sum(a*b for a,b in zip(vec,u0))]+[sum(a*b for a,b in zip(vec,Nj)) for Nj in N]
    n=len(u0); W=[]; Tt=[]
    for i in range(4):
        e=[Fr(0)]*n; e[i]=Fr(1); Tt.append(aff(e))
        wv=[Fr(0)]*n
        for kk in S: wv[4+kk]=-Dq[U[kk]][i]
        a=aff(wv); a[0]+=z[i]; W.append(a)
    # q = sum_i W_i*(W_i - T_i)
    Q=[[Fr(0)]*(k+1) for _ in range(k+1)]
    for i in range(4):
        d=[a-b for a,b in zip(W[i],Tt[i])]
        for a in range(k+1):
            for b in range(k+1): Q[a][b]+=W[i][a]*d[b]
    # symmetrize
    Q=[[ (Q[a][b]+Q[b][a])/2 for b in range(k+1)] for a in range(k+1)]
    return Q   # q(w)= [1,w]^T Q [1,w]
def nsd_max_le0(Q):
    """is [1,w]Q[1,w]^T <= 0 for all w?  i.e. -Q restricted is PSD in homogeneous sense: -Q PSD (as (k+1)x(k+1)) is equivalent for affine quadratics"""
    # q(w)<=0 for all w  <=>  matrix -Q is PSD (homogenization argument: holds iff PSD on {first coord=1}, closure gives all)
    M=[[-a for a in row] for row in Q]; n=len(M)
    # exact PSD test by symmetric elimination
    M=[row[:] for row in M]
    for i in range(n):
        if M[i][i]<0: return False
        if M[i][i]==0:
            if any(M[i][j]!=0 for j in range(n)): return False
            continue
        for j in range(i+1,n):
            f=M[j][i]/M[i][i]
            if f!=0:
                for k2 in range(n): M[j][k2]-=f*M[i][k2]
        for j in range(i+1,n): M[i][j]=Fr(0) if False else M[i][j]
        # zero column i below
        for j in range(i+1,n): M[j][i]=Fr(0)
        # also row i right part is irrelevant after elimination
        for j in range(i+1,n): M[i][j]=Fr(0)
    return True
ZC=None
def zcands():
    global ZC
    if ZC is None:
        out=[]
        for h in (0,1):
            for c in itertools.product(range(-2,3),repeat=4):
                z=[Fr(a)+Fr(h,2) for a in c]
                if 0<sum(a*a for a in z)<=4: out.append(z)
        ZC=sorted(out,key=lambda z:sum(a*a for a in z))
    return ZC
def find_w2(rows,piv,U,maxS=None):
    n=4+len(U); u0,N=param(rows,piv,n)
    for z in zcands():
        for m in range(0,len(U)+1):
            for S in itertools.combinations(range(len(U)),m):
                Q=quad_on_piece(z,S,U,u0,N)
                if nsd_max_le0(Q): return z,S
    return None
if __name__=="__main__":
    U,good=pickle.load(open(sys.argv[1],"rb"))
    nk=0
    for k,(rows,piv,pat,uu,qrows,qpiv,s) in enumerate(good):
        r=find_w2(qrows,qpiv,U)
        if r: nk+=1
        if k<40 or not r: print(k,"dim",4+len(U)-len(qrows),"pat",pat,"W2 cert:",None if r is None else ([str(a) for a in r[0]],[U[i] for i in r[1]]))
    print("killed",nk,"of",len(good))
