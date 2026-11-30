# negative controls for check_certs.py: each mutation of a certificate file must be rejected
import json, sys, os, random, copy
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_certs
src = sys.argv[1]; L = [json.loads(x) for x in open(src)]; rng = random.Random(1)
def run(name, recs):
    tmp = src + ".mut"; open(tmp, "w").write("\n".join(json.dumps(r) for r in recs) + "\n")
    try: check_certs.check_file(tmp); print("NOT DETECTED:", name); res = False
    except check_certs.Bad as e: print("detected  %-28s -> %s" % (name, str(e)[:70])); res = True
    os.remove(tmp); return res
def pick(pred): return rng.choice([i for i, r in enumerate(L) if pred(r)])
ok = True; M = lambda: copy.deepcopy(L)
m = M(); m[0]["facets"][3]["forms"][0][-1] = "0"; ok &= run("form offset changed", m)
m = M(); m[0]["facets"][5]["forms"].pop(); ok &= run("form dropped", m)
m = M(); m[0]["facets"][2]["rform"][4] = "0"; ok &= run("rform changed", m)
m = M(); m[0]["domain"][0][-1] = "1/2"; ok &= run("domain row tightened", m)
m = M(); m[0]["domain"].pop(); ok &= run("domain row dropped", m)
m = M(); del m[pick(lambda r: r["k"] == "step")]; ok &= run("step record removed", m)
m = M(); del m[pick(lambda r: r["k"] == "leaf")]; ok &= run("leaf record removed", m)
m = M(); i = pick(lambda r: r["k"] == "step" and any(v == 0 for v in r["vals"].values()))
k = [a for a, v in m[i]["vals"].items() if v == 0][0]; del m[i]["vals"][k]; ok &= run("open value removed", m)
m = M(); i = pick(lambda r: r["k"] == "step" and any(v == 0 for v in r["vals"].values()))
k = [a for a, v in m[i]["vals"].items() if v == 0][0]; m[i]["vals"][k] = [[0, "1"]]; ok &= run("open value falsely pruned", m)
m = M(); i = pick(lambda r: r["k"] == "step" and r["hi"] and any(v == 0 for v in r["vals"].values()))
m[i]["hi"][0] = str(max(Fr(a) for a, v in m[i]["vals"].items() if v == 0)); ok &= run("upper tail widened over open value", m)
m = M(); i = pick(lambda r: r["k"] == "step" and r["lo"]); m[i]["lo"][1][0][1] = "-1"; ok &= run("negative multiplier", m)
m = M(); i = pick(lambda r: r["k"] == "step" and any(v for v in r["vals"].values()))
k = [a for a, v in m[i]["vals"].items() if v][0]; m[i]["vals"][k][0][1] = str(Fr(m[i]["vals"][k][0][1]) + Fr(1, 7)); ok &= run("node multiplier perturbed", m)
m = M(); i = pick(lambda r: r["k"] == "leaf" and r["why"] == "srule"); m[i]["lam"] = "1/2"; ok &= run("s-rule lambda < 1", m)
m = M(); i = pick(lambda r: r["k"] == "leaf" and r["why"] == "sign"); m[i]["cert"] = m[i]["cert"][:-1]; ok &= run("sign cert truncated", m)
def tnz(r):  # piece does not force t=0 (otherwise "t0" would be a legitimate alternative certificate)
    rows = r.get("sub", r["piece"]).split(";"); n = L[0]["n"]
    return not all(",".join("1" if j == i else "0" for j in range(n)) + "|0" in rows for i in range(4))
m = M(); i = pick(lambda r: r["k"] == "leaf" and tnz(r)); m[i]["why"] = "t0"; ok &= run("leaf (t!=0) relabelled t=0", m)
m = M(); i = pick(lambda r: r["k"] == "leaf" and r["why"] == "sign"); m[i]["why"] = "srule"; m[i]["lam"] = "1"; ok &= run("sign leaf relabelled s-rule", m)
m = M(); i = pick(lambda r: r["k"] == "leaf"); m[i]["path"][-1][2][-1] = str(Fr(m[i]["path"][-1][2][-1]) + 1); ok &= run("path value changed", m)
if any(r["k"] == "leaf" and r["why"] == "W2" for r in L):
    m = M(); i = pick(lambda r: r["k"] == "leaf" and r["why"] == "W2"); m[i]["z"] = ["0", "0", "0", "0"]; ok &= run("W2 z=0", m)
    m = M(); i = pick(lambda r: r["k"] == "leaf" and r["why"] == "W2"); m[i]["z"][0] = str(Fr(m[i]["z"][0]) + 1); ok &= run("W2 z changed", m)
    m = M(); i = pick(lambda r: r["k"] == "leaf" and r["why"] == "W2"); m[i]["S"] = [k for k in range(m[0]["n"] - 4) if k not in m[i]["S"]]; ok &= run("W2 S complemented", m)
if any(r["k"] == "leaf" and r["why"] == "slab" for r in L):
    m = M(); i = pick(lambda r: r["k"] == "leaf" and r["why"] == "slab"); k = sorted(m[i]["certs"])[0]; m[i]["certs"][k] = m[i]["certs"][k][:-1]; ok &= run("slab cert truncated", m)
    m = M(); i = pick(lambda r: r["k"] == "leaf" and r["why"] == "slab"); k = sorted(m[i]["certs"])[0]; del m[i]["certs"][k]; ok &= run("slab cert removed", m)
print("ALL MUTATIONS DETECTED" if ok else "SOME MUTATION NOT DETECTED")
