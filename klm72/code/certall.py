# [k4d: certificate-emitting version of k4c/certall.py; writes certs/certs_<idx>.jsonl]
# Certified (exact rational) verification that the arithmetic bad set of A=P+Z(U) is empty for ALL omega>0.
# Variables u=(t1..t4, x_d (d in U)), x_d = omega_d <t,d>.   Usage: python certall.py <type index list>
import sys,os,pickle,itertools,time,json; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from forms import facet_data,R,D,V,roots,reps
from par import Piece,vec,canon
from kill import find_w2,param,quad_on_piece
F2=lambda a: Fr(int(round(2*a)),2)
Dq=[[F2(a) for a in d] for d in D]
STAT={}
def region_rows(U):
    n=4+len(U); rows=[]
    for j in range(12):
        for sg in (1,-1):
            rows.append(([sg*a for a in Dq[j]]+[Fr(0)]*len(U),Fr(1),True))
    for k,i in enumerate(U):
        for s1 in (1,-1):
            for s2 in (1,-1):
                a=[s1*c for c in Dq[i]]+[Fr(0)]*len(U); a[4+k]=Fr(s2); rows.append((a,Fr(1),True))
    return rows
def fl(rows):
    return np.array([[float(c) for c in a] for a,b,s in rows]),np.array([float(b) for a,b,s in rows]),np.array([s for a,b,s in rows])
def feasible_float(P,rows,cache=None):
    """float test: exists u on piece with strict rows strictly satisfied (slack>1e-9) and nonstrict satisfied"""
    A,b,st=cache if cache is not None else fl(rows); n=P.n
    Ae,be=P.eqs()
    col=st.astype(float)[:,None]
    r=linprog(np.r_[np.zeros(n),-1],A_ub=np.hstack([A,col]),b_ub=b,
              A_eq=None if Ae is None else np.hstack([Ae,np.zeros((len(Ae),1))]),b_eq=be,bounds=[(None,None)]*n+[(None,1)],method="highs")
    if r.status==2: return False
    if r.status!=0: return True   # unknown -> treat as feasible (sound)
    return r.x[-1]>1e-9
def solve_exact(eqs,nv,guess):
    """solve linear system (list of (coefs,rhs)) exactly; free vars set from guess (rationalized). returns list or None"""
    M=[list(c)+[r] for c,r in eqs]; piv=[]; row=0
    for col in range(nv):
        p=next((i for i in range(row,len(M)) if M[i][col]!=0),None)
        if p is None: continue
        M[row],M[p]=M[p],M[row]; m=M[row][col]; M[row]=[a/m for a in M[row]]
        for i in range(len(M)):
            if i!=row and M[i][col]!=0:
                k=M[i][col]; M[i]=[a-k*b for a,b in zip(M[i],M[row])]
        piv.append(col); row+=1
    for i in range(row,len(M)):
        if M[i][nv]!=0: return None
    y=[None]*nv
    for j in range(nv):
        if j not in piv: y[j]=Fr(guess[j]).limit_denominator(10**6)
    for i,col in enumerate(piv):
        y[col]=M[i][nv]-sum(M[i][j]*y[j] for j in range(nv) if j not in piv and M[i][j]!=0)
    return y
def certify_infeasible(P,rows):
    """exact Farkas certificate for infeasibility of {u in piece: a.u<b (strict rows), a.u<=b (others)}"""
    red=[]; idx=[]
    for i0,(a,b,s) in enumerate(rows):
        g,c=P.reduce(a); bb=b-c
        if all(x==0 for x in g):
            if (s and bb<=0) or ((not s) and bb<0): return [(i0,Fr(1))]
            continue
        red.append((g,bb,s)); idx.append(i0)
    if not red: return False
    cols=[j for j in range(P.n) if any(g[j]!=0 for g,_,_ in red)]
    G=np.array([[float(g[j]) for j in cols] for g,_,_ in red]); bb=np.array([float(b) for _,b,_ in red])
    m=len(red)
    r=linprog(bb,A_eq=np.vstack([G.T,np.ones((1,m))]),b_eq=np.r_[np.zeros(len(cols)),1],bounds=[(0,None)]*m,method="highs-ds")
    if r.status!=0 or r.fun>1e-7: return False
    S=[i for i in range(m) if r.x[i]>1e-10]
    eqs=[([red[i][0][j] for i in S],Fr(0)) for j in cols]+[([Fr(1)]*len(S),Fr(1))]
    y=solve_exact(eqs,len(S),[r.x[i] for i in S])
    if y is None or any(v<0 for v in y): return False
    # verify exactly: y>=0, sum y_i g_i = 0, sum y_i b_i <= 0 (strictness handled below)
    for j in cols:
        if sum(v*red[i][0][j] for v,i in zip(y,S))!=0: return False
    val=sum(v*red[i][1] for v,i in zip(y,S))
    cert=[(idx[i],v) for v,i in zip(y,S) if v!=0]
    if val<0: return cert
    if val==0 and any(v>0 and red[i][2] for v,i in zip(y,S)): return cert
    return False
def infeasible(P,rows,cache=None):
    """rigorous: returns Farkas multipliers (truthy) only with exact certificate"""
    if feasible_float(P,rows,cache): return False
    ok=certify_infeasible(P,rows)
    k="cert_ok" if ok else "cert_fail"
    STAT[k]=STAT.get(k,0)+1
    return ok
def crude_bound(f,U):
    """rigorous bound B with |<f,u>|<B on region: |t_i|<1 (v=e_i), |x_d|<1"""
    return sum(abs(c) for c in f)
def pkey(P):
    """canonical text of the piece's linear system (RREF rows sorted by pivot): 'c1,..,cn|rhs;...'"""
    return ";".join(",".join(str(a) for a in row)+"|"+str(rhs) for p,(row,rhs) in sorted(zip(P.piv,P.rows)))
def cj(cert,N,names):
    """Farkas multipliers -> json: row id = index into header domain rows, or name of an extra row"""
    return [[i if i<N else names[i-N],str(y)] for i,y in cert]
def dump(out,rec): out.write(json.dumps(rec,separators=(",",":"))+"\n")
def enumerate_cert(U,out):
    n=4+len(U); rows=region_rows(U); cache=fl(rows); N=len(rows)
    cls=[]; hdr=[]
    for r in R:
        rf,forms=facet_data(U,r)
        cls.append((vec(U,rf),[vec(U,f) for f in forms]))
        hdr.append({"r":[int(a) for a in r],"rform":[str(a) for a in cls[-1][0][0]],"forms":[[str(a) for a in f]+[str(o)] for f,o in cls[-1][1]]})
    dump(out,{"k":"header","U":list(U),"Uvec":[[str(a) for a in Dq[i]] for i in U],"n":n,
              "vars":"u=(t1..t4,x_d for d in U), x_d=omega_d<t,d>",
              "domain":[[str(c) for c in a]+[str(b)] for a,b,s in rows],
              "domain_note":"each row: sum coef*u < rhs (strict), implied by t in 2W",
              "facets":hdr,
              "facets_note":"failure at facet r: rform.u in Z, or every form satisfies form.u in Z+offset (last entry of each form)"})
    leaves={}; seen=set(); chseen=set(); stepcache={}
    def step(P,f,o,path):
        key=(canon(P),tuple(f),o)
        if key in stepcache: return stepcache[key]
        rec={"k":"step","piece":pkey(P),"form":[str(a) for a in f],"off":str(o),"hi":None,"lo":None,"vals":{},"path":path}
        B=crude_bound(f,U)
        ks=[]
        k=int(np.floor(float(-B-o)))-1
        while Fr(k)+o<=B:
            if Fr(k)+o>=-B: ks.append(Fr(k)+o)
            k+=1
        A,b,st=cache; Ae,be=P.eqs(); cf=np.array([float(a) for a in f]); rg=[]
        for sg in (1,-1):
            rr=linprog(sg*cf,A_ub=A,b_ub=b,A_eq=Ae,b_eq=be,bounds=[(None,None)]*n,method="highs")
            rg.append(sg*rr.fun if rr.status==0 else None)
        lo,hi=rg
        todo=list(ks)
        if lo is not None and hi is not None:
            above=[v for v in ks if float(v)>hi+1e-6]; below=[v for v in ks if float(v)<lo-1e-6]
            if above:
                v0=min(above)
                c=certify_infeasible(P,rows+[([-a for a in f],-v0,False)])
                if c:
                    todo=[v for v in todo if v<v0]; STAT["tail_ok"]=STAT.get("tail_ok",0)+1; rec["hi"]=[str(v0),cj(c,N,["q"])]
                else: STAT["tail_fail"]=STAT.get("tail_fail",0)+1
            if below:
                v0=max(below)
                c=certify_infeasible(P,rows+[(list(f),v0,False)])
                if c:
                    todo=[v for v in todo if v>v0]; STAT["tail_ok"]=STAT.get("tail_ok",0)+1; rec["lo"]=[str(v0),cj(c,N,["q"])]
                else: STAT["tail_fail"]=STAT.get("tail_fail",0)+1
        res=[]
        for val in todo:
            Q=P.add(f,val)
            if Q is None: continue
            STAT["nodes"]=STAT.get("nodes",0)+1
            c=infeasible(Q,rows,cache)
            if c: rec["vals"][str(val)]=cj(c,N,[])
            else: rec["vals"][str(val)]=0; res.append((val,Q))
        dump(out,rec); stepcache[key]=res; return res
    def impose(P,forms,j,i,tag,pre,vals):
        if j==len(forms): return rec(i+1,P,pre+[[i,tag,vals]])
        ck=(i,tag,j,canon(P))
        if ck in chseen: return
        chseen.add(ck)
        (f,o)=forms[j]
        g,c=P.reduce(f)
        if all(a==0 for a in g):
            if (c-o).denominator==1: impose(P,forms,j+1,i,tag,pre,vals+[str(c)])
            return
        for val,Q in step(P,f,o,pre+[[i,tag,vals]]): impose(Q,forms,j+1,i,tag,pre,vals+[str(val)])
    def rec(i,P,path):
        key=(i,canon(P))
        if key in seen: return
        seen.add(key)
        if i==len(cls):
            leaves[canon(P)]=(P,path); return
        rf,forms=cls[i]
        impose(P,[rf],0,i,"r",path,[])
        impose(P,forms,0,i,"F",path,[])
    rec(0,Piece(n),[])
    return list(leaves.values()),rows
def const_on(P,f):
    g,c=P.reduce(f)
    return c if all(a==0 for a in g) else None
def s_value(P,U):
    out=[]
    for j in range(4):
        f=[Fr(0)]*P.n; f[j]=Fr(1)
        for k,i in enumerate(U): f[4+k]=Dq[i][j]
        c=const_on(P,f)
        if c is None: return None
        out.append(c)
    return out
def inD4s(s):
    return all(c.denominator==1 for c in s) or all(c.denominator==2 for c in s)
def s_rule(P,U):
    """s constant = lambda*z0, z0 in D4*, lambda>=1  (then t in 2W is impossible unless t=0=s)"""
    s=s_value(P,U)
    if s is None: return False
    for l in (Fr(1),Fr(3,2),Fr(2),Fr(5,2),Fr(3),Fr(7,2),Fr(4)):
        if inD4s([c/l for c in s]): return (l,s)
    return False
def t_zero(P):
    for j in range(4):
        f=[Fr(0)]*P.n; f[j]=Fr(1)
        if const_on(P,f)!=0: return False
    return True
def slab_kill(Q,rows,U,pat,N,names):
    """exists root r with <s,r> constant non-integer on Q and h_{F_r}<1/2 on Q cap region (certified); or h_A<1/2"""
    def hrow(a,idx):
        f=[F2(c) for c in a]+[Fr(0)]*len(U)
        for k in idx: f[4+k]=Fr(pat[k],2)
        return f
    def allcert(vs,idx):
        certs={}
        for v in vs:
            c=certify_infeasible(Q,rows+[([-a for a in hrow(v,idx)],Fr(-1,2),False)])
            if not c: return None
            certs[",".join(str(F2(a)) for a in v)]=cj(c,N,names+["q"])
        return certs
    for r in R:
        rf=[F2(c) for c in r]+[F2(D[i]@r) for i in U]
        c=const_on(Q,rf)
        if c is None or c.denominator==1: continue
        vs=V[np.abs(V@r-1)<1e-9]-r/2
        Ur=[k for k,i in enumerate(U) if abs(D[i]@r)<1e-9]
        certs=allcert(vs,Ur)
        if certs: return {"what":"facet","r":[int(a) for a in r],"sr":str(c),"certs":certs}
    certs=allcert(V,range(len(U)))
    if certs: return {"what":"A","certs":certs}
    return None
def process_leaf(P,rows,U,log,out,path):
    N=len(rows)
    def emit(pat,Q,why,**kw):
        d={"k":"leaf","piece":pkey(P),"pat":list(pat),"why":why}; d.update(kw)
        if Q is not P: d["sub"]=pkey(Q)
        d["path"]=path; dump(out,d)
    sr=s_rule(P,U)
    if sr: log["lattice/s-rule"]+=1; emit((),P,"srule",lam=str(sr[0]),s=[str(a) for a in sr[1]]); return []
    unresolved=[]
    n=P.n
    def rec(k,Q,extra,names,pat):
        if Q is None: return
        if k==len(U):
            if t_zero(Q): log["t=0"]+=1; emit(pat,Q,"t0"); return
            sr=s_rule(Q,U)
            if sr: log["s-rule(pattern)"]+=1; emit(pat,Q,"srule",lam=str(sr[0]),s=[str(a) for a in sr[1]]); return
            sk=slab_kill(Q,rows+extra,U,pat,N,names)
            if sk: log["slab"]+=1; emit(pat,Q,"slab",**sk); return
            w=find_w2(Q.rows,Q.piv,U)
            if w:
                log["W2"]+=1; u0,NN=param(Q.rows,Q.piv,n); M=quad_on_piece(w[0],w[1],U,u0,NN)
                emit(pat,Q,"W2",z=[str(a) for a in w[0]],S=list(w[1]),negQ=[[str(-a) for a in row] for row in M]); return
            log["UNRESOLVED"]+=1; unresolved.append((Q.rows,Q.piv,pat)); emit(pat,Q,"UNRESOLVED"); return
        i=U[k]
        dv=list(Dq[i])+[Fr(0)]*len(U); xv=[Fr(0)]*n; xv[4+k]=Fr(1)
        for p in (1,-1):
            ex=extra+[([-p*a for a in dv],Fr(0),True),([-p*a for a in xv],Fr(0),True)]; nm=names+["d%d"%k,"x%d"%k]
            c=infeasible(Q,rows+ex)
            if c: log["sign-pruned"]+=1; emit(pat+(p,),Q,"sign",cert=cj(c,N,nm)); continue
            rec(k+1,Q,ex,nm,pat+(p,))
        Q0=Q.add(dv,Fr(0)); Q0=Q0.add(xv,Fr(0)) if Q0 is not None else None
        if Q0 is not None:
            c=infeasible(Q0,rows+extra)
            if c: log["sign-pruned"]+=1; emit(pat+(0,),Q0,"sign",cert=cj(c,N,names))
            else: rec(k+1,Q0,extra,names,pat+(0,))
    rec(0,P,[],[],())
    return unresolved
if __name__=="__main__":
    from collections import Counter
    todo=[U for U in reps if not {0,1,2}<=set(U) and len(U)>=2]
    os.makedirs("certs",exist_ok=True)
    for idx in sys.argv[1].split(","):
        U=todo[int(idx)]; STAT.clear(); t0=time.time()
        out=open("certs/certs_%s.jsonl"%idx,"w")
        leaves,rows=enumerate_cert(U,out)
        t1=time.time()
        log=Counter(); unres=[]
        for P,path in leaves: unres+=process_leaf(P,rows,U,log,out,path)
        dump(out,{"k":"end","leaves":len(leaves),"stat":dict(STAT),"leaflog":dict(log),"unresolved":len(unres)}); out.close()
        print("TYPE",U,"leaves",len(leaves),"enum stats",dict(STAT),"leaf log",dict(log),"UNRESOLVED",len(unres),"time enum %.0fs leaf %.0fs"%(t1-t0,time.time()-t1)); sys.stdout.flush()
