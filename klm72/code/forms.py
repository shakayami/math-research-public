# symbolic (affine in omega) forms of generalized arithmetic chains
import numpy as np,pickle,itertools
reps,D,roots,V=pickle.load(open("adm2.pkl","rb"))
R=[r for r in roots if tuple(r)>tuple(-r)]
def facet_data(U,r):
    """returns (rform, forms). Each form is (base(4), {d_index: coef}, offset): value = <t,base> + sum coef*x_d,  x_d=omega_d<t,D[d]>.
    rform: <s,r> = <t,r>+sum <d,r> x_d  (offset 0)."""
    U=list(U)
    rform=(r.copy(),{i:float(D[i]@r) for i in U if abs(D[i]@r)>1e-9},0.0)
    Ur=[i for i in U if abs(D[i]@r)<1e-9]
    lines=[j for j in range(12) if abs(D[j]@r)<1e-9]   # 6 lines of V in r^perp
    assert len(lines)==6
    forms=[]
    for j in lines:
        v=D[j]
        partner=[k for k in lines if k!=j and abs(D[k]@v)<1e-9]; assert len(partner)==1
        if partner[0] in Ur: continue
        co={}
        if j in Ur: co[j]=1.0
        for i in Ur:
            c=D[i]@v
            if abs(abs(c)-0.5)<1e-9: co[i]=float(np.sign(c))
        forms.append((v.copy(),co,0.5))
    for a,b in itertools.combinations(Ur,2):
        if abs(D[a]@D[b])<1e-9:
            rho=[q for q in roots if abs(q@r)<1e-9 and abs(q@D[a])<1e-9 and abs(q@D[b])<1e-9][0]
            co={i:float(D[i]@rho) for i in Ur if abs(D[i]@rho)>1e-9}
            forms.append((rho.copy(),co,0.0))
    return rform,forms
def numform(f,U,om):
    base,co,o=f
    w=dict(zip(U,om))
    return base+sum(c*w[i]*D[i] for i,c in co.items()),o
if __name__=="__main__":
    # verify against geometric computation
    import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
    from geom import make
    from gch import clauses2
    rng=np.random.default_rng(3)
    todo=[U for U in reps[1:] if not {0,1,2}<=set(U)]
    for U in todo:
        om=rng.uniform(0.3,2.5,len(U)); A,T,cache=make(U,om)
        cl=clauses2(A,T); ok=True
        for tau,r,fs in cl:
            rr=r if tuple(r)>tuple(-r) else -r
            rf,forms=facet_data(U,rr)
            nf=[numform(f,U,om) for f in forms]
            assert np.allclose(numform(rf,U,om)[0],T@rr)
            gs=fs if fs is not None else []
            def same(a,b): return a[1]==b[1] and (np.allclose(a[0],b[0],atol=1e-6) or np.allclose(a[0],-b[0],atol=1e-6))
            m1=all(any(same(a,b) for b in nf) for a in gs); m2=all(any(same(a,b) for a in gs) for b in nf)
            if fs is None:
                # pure oct: formula gives 6 forms (valid chains too); geometric code skipped them
                continue
            if not (m1 and m2): ok=False; print("MISMATCH",U,rr,len(gs),len(nf))
        print(U,"forms match:",ok)
