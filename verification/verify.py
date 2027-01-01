"""Check both saved runs and the article's finite examples using Python 3.9+."""
from ast import literal_eval
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from math import isqrt
import json
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parent
decode = runpy.run_path(str(ROOT / 'decode.py'))['decode']


def require(test, message):
    if not test:
        raise ValueError(message)


def check_run(folder, names, report=None):
    d = ROOT / folder
    project = d / "project"
    entries = [line.split() for line in (d / "input.sha256").read_text().splitlines()]
    require(set(n for h,n in entries) == {f.name for f in project.iterdir()
            if f.name != ".lake"}, "unexpected source files")
    for h,n in entries:
        p = project / n
        require(p.is_file() and p.parent == project and not p.is_symlink(), n)
        require(sha256(p.read_bytes()).hexdigest() == h, "input changed: " + n)
    data = json.loads((Path(report) if report else d/"report.json").read_bytes())
    require(data["judgement"] == "accepted" and data["sandboxed"] is True, folder)
    r = data["report"]
    cfg = json.loads((project/"comparator.json").read_bytes())
    require(all(r["config"][k] == v for k,v in cfg.items()), "config mismatch")
    require(cfg["challenge_module"] == "Challenge" and cfg["solution_module"] == "Solution"
            and not r["config"].get("definition_names"), "wrong module or definition holes")
    require(set(cfg["theorem_names"]) == set(names), "unexpected targets")
    require(set(cfg["permitted_axioms"]) == {"propext","Classical.choice","Quot.sound"},
            "unexpected axioms")
    for field in ("resolve_dependencies","build_solution","build_challenge","export_solution",
                  "export_challenge","compare_statements","check_axioms"):
        require(r[field]["judgement"] == "success", "skipped or failed: " + field)
    kernels = r["kernel_reports"]
    require(set(kernels) == {"Lean default","Lean paranoid","lean4lean","con-ron",
                            "con-leche","nanoda"}, "wrong kernel list")
    require(all(v["judgement"] == "success" for v in kernels.values()), "kernel failure")
    print(folder, len(entries), "source hashes OK. Sandboxed verdict accepted by 6 kernels.")


def witness():
    text = (ROOT / 'one/project/Solution.lean').read_text(encoding='utf8')
    def block(name):
        body = text.split('def ' + name + ' : Fin 10 → ℤ × ℤ :=')[1]
        return literal_eval(re.match(r'\s*!(\[[^]]+\])',body).group(1))
    return block("xCoeff"), block("yCoeff")


def sq(p,q):
    u,v = (p[0]-q[0],p[1]-q[1])
    return u*u+u*v+v*v


def matrix(points):
    return [[sq(p,q) for q in points] for p in points]


def rows(a):
    return [tuple(sorted(row)) for row in a]


def records(a,i):
    return sorted((d,row) for d,row in zip(a[i],rows(a)))


def exercise(points):
    a = matrix(points)
    m = len(points)
    n = 0
    for i,p in enumerate(points):
        if all(m*p[k] == sum(q[k] for q in points) for k in (0,1)):
            continue
        decode(records(a,i))
        n += 1
    return n


def perfect(graph):
    # Reachable subsets of matched columns, adding one row at a time.
    used = {0}
    for options in sorted(graph, key=len):
        used = {mask | (1 << i) for mask in used for i in options if not (mask >> i) & 1}
        if not used:
            return False
    return bool(used)


def compare(a, b):
    # Sign of |sqrt(a)-sqrt(b)| - (sqrt(13)-sqrt(7)).
    hi, lo = max(a, b), min(a, b)
    if (hi, lo) == (13, 7):
        return 0
    scale = 10**12
    root = lambda n: isqrt(n*scale**2)
    diff = root(hi)-root(lo)-root(13)+root(7)
    # Each discarded remainder lies in [0,1), two of each sign.
    require(abs(diff) > 2, ("inconclusive radical comparison", hi, lo, diff))
    return 1 if diff > 0 else -1


def feasible(x, y, strict):
    def allowed(a, b):
        return compare(a, b) < (0 if strict else 1)
    rows = [[j for j, right in enumerate(y)
             if all(allowed(a, b) for a, b in zip(sorted(left), sorted(right)))]
            for left in x]
    def inner(left, right):
        return perfect([[j for j in cols if allowed(left[i], right[j])]
                        for i, cols in enumerate(rows)])
    graph = [[b for b, right in enumerate(y) if inner(left, right)] for left in x]
    return perfect(graph)


def check_stability(x, y):
    # Verify the upper-bound certificate, then the exclusions for anchor X_1.
    indices = range(10)
    changes = [
        [(4, 5), (8, 9)], [(3, 5), (6, 7)], [(3, 4), (6, 7), (8, 9)],
        [(1, 2)], [(0, 2)], [(0, 1)], [(1, 2)], [(1, 2)], [(0, 2)], [(0, 2)]
    ]
    costs = [[max(compare(a, b) for a, b in zip(u, v))
              for v in rows(y)] for u in rows(x)]
    for a, swaps in enumerate(changes):
        perm = list(indices)
        for i, j in swaps:
            perm[i], perm[j] = perm[j], perm[i]
        require(all(x[a][i] == y[a][perm[i]] and costs[i][perm[i]] <= 0
                    for i in indices), ("upper bound", a))

    def targets(i):
        return {j for j in indices if costs[i][j] < 0}
    require(targets(6) == {6} and x[1][6] == 1, "forced match of row 6")
    require({b for b in indices if 0 < y[b][6] < 4} == {2, 9}, "candidate anchors")
    blocked = (0, 2, 8, 9)
    require(set.union(*(targets(i) for i in blocked)) <= {0, 1, 2, 8, 9}
            and all(compare(x[1][i], y[2][j]) >= 0 for i in blocked for j in (2, 9)),
            "four rows competing for three places at anchor 2")
    require(targets(8) == {0, 2, 8}
            and all(compare(x[1][8], y[9][j]) >= 0 for j in targets(8)),
            "row 8 blocked at anchor 9")
    # Independent matching test. No fixed anchor assignment or manual exclusions.
    require(not feasible(x, y, True) and feasible(x, y, False), "bottleneck thresholds")
    print("Proposition 5. Both bounds verified. Strict matching fails at sqrt(13)-sqrt(7).")


def check_witness():
    x,y = witness()
    require(len(set(x)) == len(set(y)) == len(x) == len(y) == 10, "cardinality")
    a,b = matrix(x),matrix(y)
    require(rows(a) == rows(b) and len(set(rows(a))) == 10, "distance rows")
    require((a[1][3],b[1][3]) == (3,21), "forced edge")
    require(sum(a[i][j]!=b[i][j] for i,j in combinations(range(10),2)) == 14, "discrepancies")
    require(records(a,1)!=records(b,1), "second color")
    print("Table 1. Index, lattice coefficients, sorted row without self.")
    for i,r in enumerate(rows(a)):
        print(i, x[i], y[i], *r[1:])
    for mat,edges in [(a,{(0,9),(1,6),(2,7),(2,8),(4,8)}),
                      (b,{(0,8),(1,7),(2,6),(2,9),(4,8)})]:
        require({(i,j) for i,j in combinations(range(10),2) if mat[i][j]==1} == edges,
                "Figure 1")
    print("10 distinct matching rows. Forced edge has squared lengths 3 and 21.")
    check_stability(a, b)
    return exercise(x)+exercise(y)


def family(m):
    k, odd = divmod(m-10,2)
    E = [(1,-2),(1,1),(-2,1)]
    rest = [(3,0),(-3,3),(0,-3),(1,0),(-1,0),(-2,2),(2,-2)]
    rest += [(s*r,0) for r in range(4,4+k) for s in (1,-1)]
    if odd:
        rest.append((0,0))
    return E+rest, E+[(-a,-b) for a,b in rest]


def check_family():
    require(family(10)==witness(), "different base case")
    for m in range(10,101):
        x,y = family(m)
        require(len(set(x)) == len(set(y)) == m, "family cardinality")
        a,b = matrix(x),matrix(y)
        require(rows(a) == rows(b), "family rows")
        if m%2:
            require(records(a,-1)==records(b,-1), "central anchor")
    print("Family checked at 10 through 100 points. Central records agree at odd sizes.")


def check_polygon():
    S = {0,1,3}
    E = {i for i in range(0,154,2) if i%7 in S}
    O = {i for i in range(1,154,2) if i%11 in S}
    x,y = E|O, {(-i)%154 for i in E}|O
    require(len(x)==len(y)==54 and {111*i%154 for i in x}==y,"polygon")
    def steps(a,i):
        return sorted(min((i-j)%154,(j-i)%154) for j in a)
    require(all(steps(x,i)==steps(y,111*i%154) for i in x),"polygon rows")
    require(all(len({tuple(steps(z, i)) for i in z}) == 54 for z in (x, y)),
            "repeated circular row")
    require(not any({(s*i+c)%154 for i in x}==y for c in range(154) for s in (-1,1)),
            "dihedral check")
    print("54-site construction. 54 distinct matching rows and no congruence among 308 maps.")


def main():
    check_run("one",["wk52_counterexample"])
    check_run("two",["wl2_pointed","wl2_complete"])
    n = check_witness()
    check_family()
    check_polygon()
    grid = list(product(range(-1,2),repeat=2))
    counts = [exercise(subset) for m in range(10) for subset in combinations(grid,m)]
    print("Parity decoder verified on",n,"witness records and",sum(counts),
          "noncentral records from",len(counts),"grid subsets.")
    print("PASS. Offline checks only. Run the two clean builds to repeat verification in Lean.")


if __name__ == '__main__':
    main()
