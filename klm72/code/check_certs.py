#!/usr/bin/env python3
"""check_certs.py -- independent exact checker for the k4d certificate files (KLM Problem 7.2, n=4).
Standard library only; all arithmetic in fractions.Fraction; nothing imported from the generator.

Claim checked, per type U (A = Vor(D4) + sum_{d in U} w_d [-d/2,d/2], T = I + sum w_d d d^T, w_d > 0):
no u = (t, x), x_d = w_d <t,d>, with t in 2W \\ {0} satisfies, for every root facet F_r,
    <Tt,r> in Z   or   (every 2-step arithmetic chain through F_r fails, i.e. all forms(r) hold).
What this program does itself (certificates are only hints):
 (a) builds the domain rows implied by t in 2W and re-derives rform / (Rect) / (E) forms from the face
     structure of F_r - c = Oct_r + sum_{d in U, d perp r} [-w_d d/2, w_d d/2]; compares with the header;
 (b) walks the whole case tree (facet by facet: 'r' alternative or 'F' alternative, every admissible value
     of every non-constant form in the open range (-B,B), B = sum|coef| since |t_i|<1, |x_d|<1);
 (c) closes every branch by an exactly verified certificate (Farkas / s-rule / t=0 / slab / W2).
Usage: python check_certs.py certs_0.jsonl [certs_1.jsonl ...]"""
import sys, json, time, math, itertools
from fractions import Fraction as Fr
from collections import Counter

HALF = Fr(1, 2)
dot = lambda a, b: sum(x * y for x, y in zip(a, b))
sgn = lambda x: (x > 0) - (x < 0)
ROOTS = [tuple(s1 * (k == i) + s2 * (k == j) for k in range(4))            # D4 roots: 24-cell facet normals
         for i, j in itertools.combinations(range(4), 2) for s1 in (1, -1) for s2 in (1, -1)]
VMIN = [tuple(Fr(s * (k == i)) for k in range(4)) for i in range(4) for s in (1, -1)] + \
       [tuple(Fr(s, 2) for s in sg) for sg in itertools.product((1, -1), repeat=4)]   # minimal vectors of D4*
inD4s = lambda s: all(c.denominator == 1 for c in s) or all(c.denominator == 2 for c in s)
class Bad(Exception): pass
def need(cond, msg):
    if not cond: raise Bad(msg)

class Piece:
    """affine subspace {u : rows} kept in reduced row echelon form (pivot -> (row, rhs)); canonical"""
    def __init__(s, n, rows=None): s.n = n; s.rows = rows or {}
    def reduce(s, f):
        f = list(f); c = Fr(0)
        for p, (row, rhs) in s.rows.items():
            m = f[p]
            if m: f = [a - m * b for a, b in zip(f, row)]; c += m * rhs
        return f, c                                    # <f_orig,u> = <f,u> + c on the piece
    def const(s, f):
        g, c = s.reduce(f); return None if any(g) else c
    def add(s, f, val):                                # new Piece; s if redundant; None if inconsistent
        f, c = s.reduce(f); val = val - c
        p = next((i for i, a in enumerate(f) if a), None)
        if p is None: return s if val == 0 else None
        m = f[p]; f = [a / m for a in f]; val = val / m; rows = {}
        for q, (row, rhs) in s.rows.items():
            k = row[p]
            rows[q] = ([a - k * b for a, b in zip(row, f)], rhs - k * val) if k else (row, rhs)
        rows[p] = (f, val); return Piece(s.n, rows)
    def key(s):
        return ";".join(",".join(map(str, s.rows[p][0])) + "|" + str(s.rows[p][1]) for p in sorted(s.rows))

def rank(vs):
    P = Piece(4)
    for v in vs: P = P.add(v, Fr(0))
    return len(P.rows)
def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
def cross4(a, b, c):                                   # vector orthogonal to a, b, c in R^4
    return [(-1) ** i * det3([[x[j] for j in range(4) if j != i] for x in (a, b, c)]) for i in range(4)]
def canon(f, o):                                       # form up to sign (f.u in Z+o is sign invariant)
    s = sgn(next(a for a in f if a)); return tuple(s * a for a in f) + (o,)

def facet_forms(r, U):
    """rform and failure forms of facet F_r, from the geometry.  A face of Oct + sum of segments is stored as
    (top octahedron vertices, free segment indices, {fixed segment index: sign}); points of A are identified
    with linear forms in u:  p + sum_d c_d w_d d  ->  <t,p> + sum_d c_d x_d."""
    K = len(U)
    rform = list(r) + [sgn(dot(d, r)) for d in U]      # tau_r = c(F_r)-c(F_-r) = r + sum sgn<d,r> w_d d = Tr
    octv = [tuple(a - Fr(b, 2) for a, b in zip(v, r)) for v in VMIN if dot(v, r) == 1]
    need(len(octv) == 6, "octahedron")
    F0 = (octv, [j for j in range(K) if dot(U[j], r) == 0], {})
    def sub(F, m):                                     # face of F in direction m
        top, free, fix = F; mx = max(dot(m, p) for p in top); fix = dict(fix)
        fix.update({j: sgn(dot(U[j], m)) for j in free if dot(U[j], m)})
        return [p for p in top if dot(m, p) == mx], [j for j in free if dot(U[j], m) == 0], fix
    def dirs(F):
        return [[a - b for a, b in zip(p, q)] for p, q in itertools.combinations(F[0], 2)] + [list(U[j]) for j in F[1]]
    def center(F):
        top, free, fix = F
        return [sum(p[i] for p in top) / len(top) for i in range(4)] + [Fr(fix.get(j, 0), 2) for j in range(K)]
    def points(F):                                     # all candidate vertices, relative to the centre
        top, free, fix = F; c = center(F); out = set()
        for p in top:
            for sg in itertools.product((1, -1), repeat=len(free)):
                x = [Fr(fix.get(j, 0), 2) for j in range(K)]
                for j, s in zip(free, sg): x[j] = Fr(s, 2)
                out.add(tuple(a - b for a, b in zip(list(p) + x, c)))
        return out
    forms = set()
    for e1, e2 in itertools.combinations(dirs(F0), 2):  # every 2-face normal is orthogonal to r and two edges
        n0 = cross4(r, e1, e2)
        if not any(n0): continue
        for s1 in (1, -1):
            nn = [s1 * a for a in n0]; Hf = sub(F0, nn)
            if rank(dirs(Hf)) != 2: continue
            Hop = sub(F0, [-a for a in nn])
            if points(Hf) == points(Hop):              # opposite 2-face is a translate: (Rect), <t,tau_G> in Z
                need(len(points(Hf)) == 4 and len(Hf[0]) == 1, "translated 2-face is not a parallelogram")
                forms.add(canon([a - b for a, b in zip(center(Hf), center(Hop))], Fr(0)))
                continue
            for e in dirs(Hf):                         # (E): edges of H without a parallel partner edge in H
                m0 = cross4(r, nn, e)
                if not any(m0): continue
                for s2 in (1, -1):
                    m = [s2 * a for a in m0]
                    E1 = sub(Hf, m); E2 = sub(Hf, [-a for a in m])
                    if rank(dirs(E1)) == 1 and rank(dirs(E2)) == 0:
                        forms.add(canon([2 * a for a in center(E1)], HALF))   # <t,2(c_E-c_F)> in Z+1/2
    return rform, forms

def farkas(P, cert, row):
    """y >= 0, sum y_i a_i constant (= c) on P, and c > sum y_i b_i (or = with a strict row): then
    {u in P : a_i.u < b_i (strict rows), a_i.u <= b_i (others)} is empty."""
    A = [Fr(0)] * P.n; beta = Fr(0); strict = False
    for rid, y in cert:
        y = Fr(y); a, b, s = row(rid)
        if y < 0: return False
        if y > 0: A = [x + y * c for x, c in zip(A, a)]; beta += y * b; strict |= s
    c = P.const(A)
    return c is not None and (c > beta or (c == beta and strict))
def psd(M):                                            # exact PSD test by symmetric elimination
    M = [r[:] for r in M]; n = len(M)
    for i in range(n):
        if M[i][i] < 0 or (M[i][i] == 0 and any(M[i][i:])): return False
        for j in range(i + 1, n):
            if M[i][i] and M[j][i]:
                f = M[j][i] / M[i][i]; M[j] = [a - f * b for a, b in zip(M[j], M[i])]
    return True
def w2_matrix(Q, z, S, U):
    """-q restricted to the piece, q(u) = |w|^2 - <t,w>, w = z - sum_{k in S} x_k d_k, in coordinates (1, free vars).
    q <= 0 on the piece contradicts t in 2W:  <t,z> < z^T T^-1 z <= |w|^2 + sum_S x_k <t,d_k>  (z in D4*\\0)."""
    n = Q.n; free = [j for j in range(n) if j not in Q.rows]
    def coord(i):                                      # u_i as affine function [const, coefficient per free var]
        if i in Q.rows: row, rhs = Q.rows[i]; return [rhs] + [-row[j] for j in free]
        return [Fr(0)] + [Fr(int(j == i)) for j in free]
    m = len(free) + 1; M = [[Fr(0)] * m for _ in range(m)]
    for i in range(4):
        t = coord(i); w = [Fr(0)] * m; w[0] = z[i]
        for k in S: w = [a - U[k][i] * b for a, b in zip(w, coord(4 + k))]
        d = [a - b for a, b in zip(w, t)]
        for a in range(m):
            for b in range(m): M[a][b] -= (w[a] * d[b] + w[b] * d[a]) / 2
    return M

def check_file(path):
    with open(path) as fh:
        hdr = json.loads(fh.readline()); steps = {}; leafs = {}; recs = []
        for line in fh:
            r = json.loads(line)
            if r["k"] == "step": steps[(r["piece"], ",".join(r["form"]), r["off"])] = r; recs.append(r)
            elif r["k"] == "leaf": leafs[(r["piece"], tuple(r["pat"]))] = r; recs.append(r)
    U = [tuple(Fr(a) for a in d) for d in hdr["Uvec"]]; K = len(U); n = 4 + K; stat = Counter()
    # ---- (a) header: type, domain, forms ----
    need(hdr["n"] == n and all(d in VMIN for d in U) and all(abs(dot(a, b)) < 1 for a, b in itertools.combinations(U, 2)), "U")
    need(not any(dot(a, b) == dot(a, c) == dot(b, c) == 0 for a, b, c in itertools.combinations(U, 3)), "orthogonal triple in U")
    mine = {tuple(v) + (Fr(0),) * K + (Fr(1),) for v in VMIN}          # <t,v> < z^T T^-1 z <= |v|^2 = 1
    for j, d in enumerate(U):                                         # |<t,d>|(1+w_d) < 1, i.e. |<t,d>|+|x_d| < 1
        for s1, s2 in itertools.product((1, -1), repeat=2):
            mine.add(tuple(s1 * a for a in d) + tuple(Fr(s2 * (i == j)) for i in range(K)) + (Fr(1),))
    DOM = [tuple(Fr(a) for a in row) for row in hdr["domain"]]
    need(set(DOM) == mine and len(DOM) == len(mine), "domain rows differ from recomputation")
    need(len(hdr["facets"]) == 12 and {tuple(s * a for a in f["r"]) for f in hdr["facets"] for s in (1, -1)} == set(ROOTS),
         "facet list is not the 24 roots")
    FAC = []
    for f in hdr["facets"]:
        rf = [Fr(a) for a in f["rform"]]; fs = [([Fr(a) for a in g[:-1]], Fr(g[-1])) for g in f["forms"]]
        myrf, myforms = facet_forms(tuple(f["r"]), U)
        need(rf == myrf, "rform mismatch at r=%s" % f["r"])
        need({canon(g, o) for g, o in fs} == myforms and len(fs) == len(myforms), "forms mismatch at r=%s" % f["r"])
        FAC.append(((rf, Fr(0)), fs)); stat["forms"] += len(fs)
    def rows(extra):
        return lambda rid: (DOM[rid][:-1], DOM[rid][-1], True) if isinstance(rid, int) else extra[rid]
    unit = lambda i: [Fr(int(j == i)) for j in range(n)]
    sform = lambda i: [Fr(int(j == i)) for j in range(4)] + [d[i] for d in U]      # (Tt)_i = t_i + sum_d x_d d_i
    # ---- every record's piece must be the piece of the branch it names ----
    for r in recs:
        P = Piece(n)
        for i, tag, vals in r["path"]:
            for (f, o), v in zip([FAC[i][0]] if tag == "r" else FAC[i][1], vals):
                need((Fr(v) - o).denominator == 1, "path value not in Z+offset"); P = P.add(f, Fr(v))
                need(P is not None, "path inconsistent")
        need(P.key() == r["piece"], "path does not reproduce the piece")
    # ---- (c) leaves ----
    def leaf(P0):
        k0 = P0.key(); stat["leaves"] += 1
        def go(Q, pat, ex):
            rec = leafs.get((k0, pat))
            if rec is None:                            # split on the sign of (<t,d_j>, x_j): (+,+), (-,-), (0,0)
                j = len(pat); need(j < K, "open leaf %s pat %s" % (k0, pat))
                dv = list(U[j]) + [Fr(0)] * K; xv = unit(4 + j)
                for p in (1, -1):
                    go(Q, pat + (p,), dict(ex, **{"d%d" % j: ([-p * a for a in dv], Fr(0), True), "x%d" % j: ([-p * a for a in xv], Fr(0), True)}))
                Q0 = Q.add(dv, Fr(0)); Q0 = Q0.add(xv, Fr(0)) if Q0 is not None else None
                if Q0 is not None: go(Q0, pat + (0,), ex)
                return
            rec["used"] = 1; w = rec["why"]; stat["leaf:" + w] += 1
            need("sub" not in rec or rec["sub"] == Q.key(), "sub-piece mismatch")
            if w == "sign": need(farkas(Q, rec["cert"], rows(ex)), "sign Farkas")
            elif w == "t0": need(all(Q.const(unit(i)) == 0 for i in range(4)), "t=0")
            elif w == "srule":                         # Tt = lam*z0, z0 in D4*, lam >= 1  =>  t = 0 or t not in 2W
                s = [Q.const(sform(i)) for i in range(4)]; lam = Fr(rec["lam"])
                need(None not in s and lam >= 1 and inD4s([c / lam for c in s]), "s-rule")
            elif w == "slab":                          # Lemma S: max |<t,x-c>| < 1/2 on K = F_r (with <Tt,r> not in Z) or K = A
                need(len(pat) == K, "slab needs a full sign pattern")
                if rec["what"] == "A": verts = VMIN; idx = range(K)
                else:
                    r = tuple(rec["r"]); need(r in ROOTS, "slab root")
                    c = Q.const(list(r) + [dot(d, r) for d in U]); need(c is not None and c.denominator != 1, "slab <Tt,r>")
                    verts = [tuple(a - Fr(b, 2) for a, b in zip(v, r)) for v in VMIN if dot(v, r) == 1]
                    idx = [j for j in range(K) if dot(U[j], r) == 0]
                for v in verts:                        # h = <t,v> + sum |x_j|/2, |x_j| = pat_j x_j;  refute h >= 1/2
                    h = list(v) + [Fr(pat[j], 2) if j in idx else Fr(0) for j in range(K)]
                    cert = rec["certs"].get(",".join(map(str, v))); need(cert is not None, "slab cert missing")
                    need(farkas(Q, cert, rows(dict(ex, q=([-a for a in h], -HALF, False)))), "slab Farkas"); stat["farkas"] += 1
            elif w == "W2":
                z = [Fr(a) for a in rec["z"]]; S = rec["S"]
                need(any(z) and inD4s(z) and all(isinstance(k, int) and 0 <= k < K for k in S), "W2 data")
                M = w2_matrix(Q, z, S, U); need(psd(M), "W2: -q not PSD")
                need(M == [[Fr(a) for a in row] for row in rec["negQ"]], "W2: recorded matrix differs")
            else: need(False, "leaf reason %s" % w)
        go(P0, (), {})
    # ---- (b) exhaustive walk of the case tree ----
    memo = set()
    def chain(P, fs, j, i, tag):
        if j == len(fs): return node(i + 1, P)
        mk = (i, tag, j, P.key())
        if mk in memo: return
        memo.add(mk); f, o = fs[j]; c = P.const(f)
        if c is not None:
            if (c - o).denominator == 1: chain(P, fs, j + 1, i, tag)
            return
        rec = steps.get((P.key(), ",".join(map(str, f)), str(o)))
        need(rec is not None, "missing step record: piece %s facet %d%s form %d" % (P.key(), i, tag, j))
        rec["used"] = 1; stat["steps"] += 1; hi = lo = None
        if rec["hi"]:
            hi = Fr(rec["hi"][0]); stat["farkas"] += 1
            need(farkas(P, rec["hi"][1], rows({"q": ([-a for a in f], -hi, False)})), "upper tail Farkas")
        if rec["lo"]:
            lo = Fr(rec["lo"][0]); stat["farkas"] += 1
            need(farkas(P, rec["lo"][1], rows({"q": (f, lo, False)})), "lower tail Farkas")
        B = sum(abs(a) for a in f); v = o + math.floor(-B - o)
        while v < B:
            if v > -B and not (hi is not None and v >= hi) and not (lo is not None and v <= lo):
                st = rec["vals"].get(str(v)); need(st is not None, "value %s not covered at piece %s" % (v, P.key()))
                Q = P.add(f, v); stat["nodes"] += 1
                if st == 0: chain(Q, fs, j + 1, i, tag)
                else: need(farkas(Q, st, rows({})), "node Farkas"); stat["farkas"] += 1
            v += 1
    def node(i, P):
        mk = (i, P.key())
        if mk in memo: return
        memo.add(mk)
        if i == len(FAC): return leaf(P)
        chain(P, [FAC[i][0]], 0, i, "r"); chain(P, FAC[i][1], 0, i, "F")
    node(0, Piece(n))
    stat["records"] = len(recs); stat["unused"] = sum(1 for r in recs if "used" not in r)
    return hdr["U"], stat

if __name__ == "__main__":
    sys.setrecursionlimit(10000); ok = True
    if len(sys.argv) < 2:
        print("usage: check_certs.py certs/certs_*.jsonl (no files given)"); sys.exit(2)
    for path in sys.argv[1:]:
        t0 = time.time()
        try:
            U, stat = check_file(path)
            print("PASS %s U=%s %s time %.1fs" % (path, U, dict(sorted(stat.items())), time.time() - t0))
        except Bad as e:
            ok = False; print("FAIL %s: %s (%.1fs)" % (path, e, time.time() - t0))
        sys.stdout.flush()
    print("ALL PASS" if ok else "SOME FAILED"); sys.exit(0 if ok else 1)
