#!/usr/bin/env python3
"""Independent zero-float exact rational/integer verifier for exponent 0.758077360844.

Reads all parameters and finite witnesses directly from the Lean source files,
performs exhaustive independent checks (pure Python int + Fraction, zero floats),
and runs six planted-error negative controls that must all be rejected.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
import re
import sys

REPO = Path(__file__).resolve().parents[1]


def exact_log_lower_quotient(num: int, den: int, steps: int = 80, scale: int = 10**50) -> Fraction:
    """Exact rational lower bound for log(num/den) via integer square-root ladder."""
    assert num >= den > 0
    a = (num * scale) // den
    for _ in range(steps):
        a = isqrt(a * scale)
    return (1 - Fraction(scale, a)) * (1 << steps)


def exact_log_upper_nat(x: int, steps: int = 80, scale: int = 10**50) -> Fraction:
    """Exact rational upper bound for log(x) via ceiling integer square-root ladder."""
    assert x >= 1
    a = x * scale
    for _ in range(steps):
        rad = a * scale
        r = isqrt(rad)
        if r * r < rad:
            r += 1
        a = r
    return (Fraction(a, scale) - 1) * (1 << steps)


def exact_log_bounds_unit(x: Fraction) -> tuple[Fraction, Fraction]:
    """Exact 8th-order Taylor enclosure for log(x) with x in (0, 1]."""
    assert 0 < x <= 1
    z = 1 - x
    s = sum((z**k / Fraction(k) for k in range(1, 9)), Fraction())
    err = z**9 / x
    return -s - err, -s + err


def verify_rpow_lower_cert(
    a0: int, b0: int, low: int, high: int, d_pow: int, p_num: int, p_den: int, steps: int = 12
) -> bool:
    """Exact integer/rational check that (b0/d_pow) <= (a0/d_pow)^(p_num/p_den)."""
    n = 1 << steps
    if not (0 < a0 <= d_pow and 0 < b0 <= d_pow and 0 < low <= d_pow and 0 < high <= d_pow):
        return False
    denom_pow = d_pow ** (n - 1)
    if not (low**n <= a0 * denom_pow):
        return False
    if not (b0 * denom_pow <= high**n):
        return False
    lo_a, _ = exact_log_bounds_unit(Fraction(low, d_pow))
    _, hi_b = exact_log_bounds_unit(Fraction(high, d_pow))
    return hi_b <= Fraction(p_num, p_den) * lo_a


def _verify_cert_task(args: tuple[int, int, int, int, int, int, int]) -> bool:
    return verify_rpow_lower_cert(*args)


def verify_rpow_batch(tasks: list[tuple[int, int, int, int, int, int, int]]) -> None:
    with ProcessPoolExecutor(max_workers=4) as pool:
        for ok in pool.map(_verify_cert_task, tasks, chunksize=64):
            assert ok, "4096th-root power certificate verification failed"


def parse_parameters() -> dict:
    txt = (REPO / "Sarkozy/Parameters.lean").read_text(encoding="utf-8")
    m_alpha = re.search(r"def targetExponent : ℝ := (\d+) / (\d+)", txt)
    assert m_alpha
    alpha = Fraction(int(m_alpha.group(1)), int(m_alpha.group(2)))
    m_k = re.search(r"def odd437Depth : ℕ := (\d+)", txt)
    assert m_k
    k_depth = int(m_k.group(1))
    m_roots = re.search(r"def componentRoots : Fin 9 → ℕ := !\[([^\]]+)\]", txt)
    m_depths = re.search(r"def componentDepths : Fin 9 → ℕ := !\[([^\]]+)\]", txt)
    m_powers = re.search(r"def componentPowers : Fin 9 → ℝ :=\s*!\[([^\]]+)\]", txt, re.S)
    assert m_roots and m_depths and m_powers
    roots = [int(x.strip()) for x in m_roots.group(1).split(",")]
    depths = [int(x.strip()) for x in m_depths.group(1).split(",")]
    powers = []
    for item in m_powers.group(1).split(","):
        a, b = item.strip().split("/")
        powers.append(Fraction(int(a.strip()), int(b.strip())))
    assert len(roots) == 9 and len(depths) == 9 and len(powers) == 9
    return {
        "alpha": alpha,
        "odd437_depth": k_depth,
        "roots": roots,
        "depths": depths,
        "powers": powers,
    }


def check_challenge_solution_parity(alpha: Fraction) -> None:
    for fname in ("Challenge.lean", "Solution.lean"):
        txt = (REPO / fname).read_text(encoding="utf-8")
        pat = f"({alpha.numerator} : ℝ) / {alpha.denominator}"
        assert pat in txt, f"Exact target exponent {pat} missing from {fname}"
    sol_txt = (REPO / "Solution.lean").read_text(encoding="utf-8")
    assert "sorry" not in sol_txt, "Unexpected sorry in Solution.lean"


def check_budget_and_bases(params: dict) -> Fraction:
    alpha = params["alpha"]
    roots = params["roots"]
    depths = params["depths"]
    powers = params["powers"]
    for r, d in zip(roots, depths):
        assert r > 1 and d > 0
    for i in range(9):
        for j in range(i + 1, 9):
            assert gcd(roots[i], roots[j]) == 1
    for p in powers:
        assert p >= 0
    surplus = sum(powers, Fraction()) - alpha
    assert surplus > 0, f"Non-positive budget surplus: {surplus}"
    return surplus


def check_prime_chains(params: dict) -> None:
    alpha = params["alpha"]
    chains = [(3, 2), (7, 3), (11, 4), (31, 7), (59, 9), (103, 11)]
    for i, (p, t) in enumerate(chains):
        f_i = params["powers"][i]
        # Need (2*alpha - 1) * log(p) <= (1 - f_i) * log(t)
        lp_hi = exact_log_upper_nat(p, steps=100, scale=10**60)
        lt_lo = exact_log_lower_quotient(t, 1, steps=100, scale=10**60)
        assert (2 * alpha - 1) * lp_hi <= (1 - f_i) * lt_lo, f"Chain {i} (p={p}) failed"


def parse_odd_rows(path: Path) -> list[tuple[int, int, int, int]]:
    txt = path.read_text(encoding="utf-8")
    rows = [
        (int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4)))
        for m in re.finditer(r"\(\((\d+),\s*(\d+)\),\s*\((\d+),\s*(\d+)\)\)", txt)
    ]
    return rows


def parse_moment_entries(paths: list[Path]) -> list[tuple[int, int, int, int, int]]:
    out = []
    pat = re.compile(r"momentEntry\s+(\d+)\s+(\d+)\s+(\d+)\s+0x([0-9a-fA-F]+)\s+0x([0-9a-fA-F]+)")
    for p in paths:
        txt = p.read_text(encoding="utf-8")
        for m in pat.finditer(txt):
            out.append((int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4), 16), int(m.group(5), 16)))
    return out


def check_odd215(params: dict) -> int:
    alpha = params["alpha"]
    f6 = params["powers"][6]
    d_w = 10**14
    rows = parse_odd_rows(REPO / "Sarkozy/OddData215.lean")
    assert len(rows) == 4913
    pts = set()
    for a, b, s, w in rows:
        assert 0 <= a < 125 and 0 <= b < 79507
        assert 0 <= s and 0 < w < d_w and s + w <= d_w
        assert (a, b) not in pts
        pts.add((a, b))
    entries = parse_moment_entries([REPO / "Sarkozy/Odd215MomentData.lean"])
    assert len(entries) == 1861
    hist_rows = Counter(r[3] for r in rows)
    hist_cert = {w: m for w, m, _, _, _ in entries}
    assert hist_rows == hist_cert
    d_pow = 10**30
    wscale = d_pow // d_w
    lscale = d_pow // 10**24
    p_num = (f6 * 10**25).numerator
    assert (f6 * 10**25).denominator == 1
    tasks = [(w * wscale, y * lscale, lo, hi, d_pow, p_num, 10**25) for w, _m, y, lo, hi in entries]
    verify_rpow_batch(tasks)
    weighted = sum(m * y for _w, m, y, _lo, _hi in entries)
    l_sum = exact_log_lower_quotient(weighted, 10**24)
    u_215 = exact_log_upper_nat(215)
    assert (2 * alpha - 1) * 3 * u_215 <= l_sum
    return weighted


def make_prime_rel_table(p: int, e: int) -> tuple[set[int], list[list[int]]]:
    qr = {(z * z) % p for z in range(p)}
    return qr, []


def prime_low_related(p: int, e: int, qr: set[int], a: int, b: int) -> bool:
    for _ in range(e):
        a0, b0 = a % p, b % p
        if a0 != b0:
            return ((b0 - a0) % p) in qr
        a //= p
        b //= p
    return True


def check_odd437_rows_exhaustive(rows: list[tuple[int, int, int, int]], d_w: int) -> tuple[int, int, int]:
    """Exhaustive all-pairs verification of geometry, diff19, same19, and env19."""
    assert len(rows) == 3645
    pts = set()
    by19: dict[int, list[tuple[int, int, int]]] = defaultdict(list)
    min_start19: dict[int, int] = {}
    max_end19: dict[int, int] = {}
    for a, b, s, w in rows:
        assert 0 <= a < 6859 and 0 <= b < 529
        assert 0 <= s and 0 < w < d_w and s + w <= d_w
        assert (a, b) not in pts
        pts.add((a, b))
        by19[a].append((b, s, w))
        if a not in min_start19 or s < min_start19[a]:
            min_start19[a] = s
        if a not in max_end19 or s + w > max_end19[a]:
            max_end19[a] = s + w

    qr19 = {(z * z) % 19 for z in range(19)}
    qr23 = {(z * z) % 23 for z in range(23)}

    # Precompute all related (a1, a2) pairs among the 380 active low19 words
    words19 = sorted(by19.keys())
    words23 = sorted({r[1] for r in rows})
    rel23_set = {
        (b1, b2)
        for b1 in words23
        for b2 in words23
        if prime_low_related(23, 2, qr23, b1, b2)
    }

    diff19_edges = 0
    same19_edges = 0
    env19_pairs = 0

    for a1 in words19:
        fib1 = by19[a1]
        me1 = max_end19[a1]
        for a2 in words19:
            if not prime_low_related(19, 3, qr19, a1, a2):
                continue
            env19_pairs += 1
            # Global base-19 linear-hull envelope
            assert 2200 * me1 <= 2057 * d_w + 2600 * min_start19[a2], (
                f"env19 violation for ({a1}, {a2})"
            )
            fib2 = by19[a2]
            if a1 == a2:
                for b1, s1, w1 in fib1:
                    for b2, s2, w2 in fib2:
                        if b1 != b2 and (b1, b2) in rel23_set:
                            same19_edges += 1
                            assert 200 * s1 + 187 * w1 <= 200 * s2, (
                                f"same19 bound 1 violation at low19={a1}, ({b1}->{b2})"
                            )
                            assert 200 * (s1 + w1) <= 200 * s2 + 11 * w2, (
                                f"same19 bound 2 violation at low19={a1}, ({b1}->{b2})"
                            )
            else:
                for b1, s1, w1 in fib1:
                    e1 = s1 + w1
                    for b2, s2, _w2 in fib2:
                        if (b1, b2) in rel23_set:
                            diff19_edges += 1
                            assert e1 <= s2, (
                                f"diff19 violation ({a1},{b1}) -> ({a2},{b2})"
                            )
    return diff19_edges, same19_edges, env19_pairs


def check_odd437(params: dict) -> tuple[int, int, int, int]:
    alpha = params["alpha"]
    f7 = params["powers"][7]
    k_depth = params["odd437_depth"]
    d_w = 10**16
    rows_packed = parse_odd_rows(REPO / "Sarkozy/OddData437.lean")
    rows_ordered = parse_odd_rows(REPO / "Sarkozy/OddOrderData437.lean")
    assert sorted(rows_packed) == sorted(rows_ordered), "OddData437 != OddOrderData437"

    diff19_edges, same19_edges, env19_pairs = check_odd437_rows_exhaustive(rows_packed, d_w)

    chunk_paths = sorted((REPO / "Sarkozy/Odd437MomentChunks").glob("Chunk*.lean"))
    entries = parse_moment_entries(chunk_paths)
    hist_rows = Counter(r[3] for r in rows_packed)
    hist_cert = {w: m for w, m, _, _, _ in entries}
    assert hist_rows == hist_cert
    d_pow = 10**30
    wscale = d_pow // d_w
    lscale = d_pow // 10**24
    p_num = (f7 * 10**25).numerator
    assert (f7 * 10**25).denominator == 1
    tasks = [(w * wscale, y * lscale, lo, hi, d_pow, p_num, 10**25) for w, _m, y, lo, hi in entries]
    verify_rpow_batch(tasks)
    weighted = sum(m * y for _w, m, y, _lo, _hi in entries)
    l_sum = exact_log_lower_quotient(weighted, 10**24)
    u_root = exact_log_upper_nat(3628411)
    # Using log(5) <= 4 as in Odd437Threshold.lean
    assert (2 * alpha - 1) * k_depth * u_root <= (k_depth - 1) * l_sum - 4
    return weighted, diff19_edges, same19_edges, env19_pairs


def parse_rat_token(tok: str) -> Fraction:
    tok = tok.strip()
    if tok.startswith("(") and tok.endswith(")"):
        tok = tok[1:-1].strip()
    if "/" in tok:
        a, b = tok.split("/")
        return Fraction(int(a.strip()), int(b.strip()))
    return Fraction(int(tok), 1)


def parse_binary_data() -> tuple[list[dict], Fraction, list[Fraction], int]:
    btxt = (REPO / "Sarkozy/BinaryData.lean").read_text(encoding="utf-8")
    m = re.search(r"def states : List State := \[(.*?)\]⟩\]", btxt, re.S)
    assert m
    body = m.group(1) + "]⟩"
    blocks = re.split(r"\n  ⟨⟨", "\n" + body)[1:]
    assert len(blocks) == 25
    rat_pat = r"(?:\(\d+\s*/\s*\d+\)|\d+)"
    hdr_re = re.compile(
        rf"({rat_pat}),\s*({rat_pat})⟩,\s*(none|some\s*⟨({rat_pat}),\s*({rat_pat})⟩),\s*\[(.*)\]",
        re.S,
    )
    br_re = re.compile(
        rf"⟨(\d+),\s*(\d+),\s*({rat_pat}),\s*({rat_pat}),\s*(true|false),\s*(true|false)⟩"
    )
    states = []
    for blk in blocks:
        hm = hdr_re.search(blk)
        assert hm, f"Bad binary state block: {blk[:120]}"
        ev = (parse_rat_token(hm.group(1)), parse_rat_token(hm.group(2)))
        od = None if hm.group(3) == "none" else (parse_rat_token(hm.group(4)), parse_rat_token(hm.group(5)))
        branches = []
        for bm in br_re.finditer(hm.group(6)):
            branches.append({
                "r": int(bm.group(1)),
                "child": int(bm.group(2)),
                "scale": parse_rat_token(bm.group(3)),
                "shift": parse_rat_token(bm.group(4)),
                "swap": bm.group(5) == "true",
                "reflect": bm.group(6) == "true",
            })
        states.append({"even": ev, "odd": od, "branches": branches})

    rbt = (REPO / "Sarkozy/RecordBinaryTarget.lean").read_text(encoding="utf-8")
    mg = re.search(r"noncomputable def growth : ℝ := (\d+)/(\d+)", rbt)
    md = re.search(r"def depth : ℕ := (\d+)", rbt)
    mv = re.search(r"def rationalVector : Fin 25 → ℚ :=\s*!\[([^\]]+)\]", rbt, re.S)
    assert mg and md and mv
    growth = Fraction(int(mg.group(1)), int(mg.group(2)))
    depth = int(md.group(1))
    vector = [parse_rat_token(x) for x in mv.group(1).split(",")]
    assert len(vector) == 25 and vector[1] == 1
    return states, growth, vector, depth


def check_binary_geometry(states: list[dict]) -> None:
    def wvalid(w: tuple[Fraction, Fraction]) -> bool:
        return 0 <= w[0] < w[1] <= 1

    def placed(s: dict, k: int) -> tuple[Fraction, Fraction] | None:
        r = k % 4
        br = next((b for b in s["branches"] if b["r"] == r), None)
        if br is None:
            return None
        ch = states[br["child"]]
        parity = (k // 4 + (1 if br["swap"] else 0)) % 2
        w = ch["even"] if parity == 0 else ch["odd"]
        if w is None:
            return None
        v = (1 - w[1], 1 - w[0]) if br["reflect"] else w
        return (br["shift"] + br["scale"] * v[0], br["shift"] + br["scale"] * v[1])

    for s in states:
        assert wvalid(s["even"])
        if s["odd"] is not None:
            assert wvalid(s["odd"])
        res_seen = set()
        for b in s["branches"]:
            assert 0 <= b["r"] < 4 and 0 <= b["child"] < len(states) and b["scale"] > 0
            assert b["r"] not in res_seen
            res_seen.add(b["r"])
        for k in range(8):
            par = s["even"] if k % 2 == 0 else s["odd"]
            pk = placed(s, k)
            if pk is not None:
                assert par is not None and par[0] <= pk[0] < pk[1] <= par[1]
            pk1 = placed(s, (k + 1) % 8)
            if pk is not None and pk1 is not None:
                assert pk[1] <= pk1[0]


def check_binary_rows_and_depth(
    states: list[dict], growth: Fraction, vector: list[Fraction], depth: int, params: dict
) -> None:
    alpha = params["alpha"]
    f8 = params["powers"][8]
    p_num = (f8 * 10**25).numerator
    assert (f8 * 10**25).denominator == 1
    for s_idx, s in enumerate(states):
        assert vector[s_idx] > 0
        # Seed bound: (1/4)*v_s <= max(hi - lo) across available even/odd windows (matching BinaryRealData.seed)
        ev_w = s["even"][1] - s["even"][0]
        od_w = (s["odd"][1] - s["odd"][0]) if s["odd"] is not None else Fraction(0)
        seed_w = od_w if ev_w < od_w else ev_w
        assert Fraction(1, 4) * vector[s_idx] <= seed_w

    # Parse exact 4096th-root certs from BinaryRows.lean and verify them + every row inequality
    br_txt = (REPO / "Sarkozy/BinaryRows.lean").read_text(encoding="utf-8")

    def parse_nat_vec(name: str, base: int = 10) -> list[int]:
        m = re.search(rf"private def {name} : Fin \d+ → ℕ :=\s*!\[([^\]]+)\]", br_txt, re.S)
        assert m, f"Missing {name}"
        return [int(x.strip(), base) for x in m.group(1).split(",")]

    sc_nums = parse_nat_vec("rowScaleNumerator", 10)
    lo_nums = parse_nat_vec("rowLowerNumerator", 10)
    r_lows = parse_nat_vec("rowRootLow", 16)
    r_highs = parse_nat_vec("rowRootHigh", 16)
    d_pow = 10**30
    assert len(sc_nums) == len(lo_nums) == len(r_lows) == len(r_highs) == 73
    scale_to_lower = {}
    for a0, b0, lo, hi in zip(sc_nums, lo_nums, r_lows, r_highs):
        assert verify_rpow_lower_cert(a0, b0, lo, hi, d_pow, p_num, 10**25)
        scale_to_lower[a0] = Fraction(b0, d_pow)

    for s_idx, s in enumerate(states):
        lhs = Fraction(0)
        for b in s["branches"]:
            sc_fl = (b["scale"] * d_pow).numerator // (b["scale"] * d_pow).denominator
            assert Fraction(sc_fl, d_pow) <= b["scale"]
            lhs += scale_to_lower[sc_fl] * vector[b["child"]]
        assert growth * vector[s_idx] <= lhs, f"Binary row {s_idx} failed"

    l_g = exact_log_lower_quotient(growth.numerator, growth.denominator)
    u_2 = exact_log_upper_nat(2)
    assert alpha * depth * 2 * u_2 <= -2 * u_2 + (depth - 1) * l_g - f8 * u_2


def run_negative_controls(
    params: dict, rows_437: list[tuple[int, int, int, int]], bin_states: list[dict],
    bin_growth: Fraction, bin_vec: list[Fraction], bin_depth: int
) -> None:
    # Control 1: Inflate targetExponent above sum(componentPowers)
    bad_p = dict(params)
    bad_p["alpha"] = sum(params["powers"], Fraction()) + Fraction(1, 10**25)
    try:
        check_budget_and_bases(bad_p)
        raise RuntimeError("Negative control 1 unexpectedly passed!")
    except AssertionError:
        pass

    # Control 2: Tamper one (19,23) diff19 edge (set a late row's start to 0)
    bad_rows2 = list(rows_437)
    idx_late = max(range(len(bad_rows2)), key=lambda i: bad_rows2[i][2])
    a, b, _s, w = bad_rows2[idx_late]
    bad_rows2[idx_late] = (a, b, 0, w)
    try:
        check_odd437_rows_exhaustive(bad_rows2, 10**16)
        raise RuntimeError("Negative control 2 unexpectedly passed!")
    except AssertionError:
        pass

    # Control 3: Tamper one (19,23) same19 overlap edge (inflate width of an intra-fiber source)
    by19: dict[int, list[int]] = defaultdict(list)
    for i, r in enumerate(rows_437):
        by19[r[0]].append(i)
    qr23 = {(z * z) % 23 for z in range(23)}
    tampered3 = False
    bad_rows3 = list(rows_437)
    for idxs in by19.values():
        for i in idxs:
            for j in idxs:
                if i != j and prime_low_related(23, 2, qr23, rows_437[i][1], rows_437[j][1]):
                    ai, bi, si, wi = bad_rows3[i]
                    new_w = min(10**16 - si, wi + (10**16 - si - wi) // 2 + 10**12)
                    if new_w < 10**16 and si + new_w <= 10**16 and 200 * si + 187 * new_w > 200 * bad_rows3[j][2]:
                        bad_rows3[i] = (ai, bi, si, new_w)
                        tampered3 = True
                        break
            if tampered3:
                break
        if tampered3:
            break
    assert tampered3
    try:
        check_odd437_rows_exhaustive(bad_rows3, 10**16)
        raise RuntimeError("Negative control 3 unexpectedly passed!")
    except AssertionError:
        pass

    # Control 4: Tamper env19 hull (push a row in a low19-related pair to end = 10^16, start near 10^16)
    bad_rows4 = list(rows_437)
    idx_first = min(range(len(bad_rows4)), key=lambda i: bad_rows4[i][2])
    a, b, s, w = bad_rows4[idx_first]
    # Keep valid geometry [10^16 - w, 10^16] so a self-related low19 pair violates 2200*10^16 <= 2057*10^16 + 2600*s_min
    bad_rows4[idx_first] = (a, b, 10**16 - w, w)
    try:
        check_odd437_rows_exhaustive(bad_rows4, 10**16)
        raise RuntimeError("Negative control 4 unexpectedly passed!")
    except AssertionError:
        pass

    # Control 5: Tamper binary state 0 window to break containment
    bad_states = [dict(st) for st in bin_states]
    bad_states[0]["even"] = (Fraction(1, 2), Fraction(3, 4))
    try:
        check_binary_geometry(bad_states)
        raise RuntimeError("Negative control 5 unexpectedly passed!")
    except AssertionError:
        pass

    # Control 6: Inflate binary growth rate by +1/1000 to fail row inequalities
    try:
        check_binary_rows_and_depth(bin_states, bin_growth + Fraction(1, 1000), bin_vec, bin_depth, params)
        raise RuntimeError("Negative control 6 unexpectedly passed!")
    except AssertionError:
        pass


def main() -> None:
    params = parse_parameters()
    check_challenge_solution_parity(params["alpha"])
    surplus = check_budget_and_bases(params)
    check_prime_chains(params)
    s215 = check_odd215(params)
    s437, diff19_edges, same19_edges, env19_pairs = check_odd437(params)
    bin_states, bin_growth, bin_vec, bin_depth = parse_binary_data()
    check_binary_geometry(bin_states)
    check_binary_rows_and_depth(bin_states, bin_growth, bin_vec, bin_depth, params)
    rows_437 = parse_odd_rows(REPO / "Sarkozy/OddData437.lean")
    run_negative_controls(params, rows_437, bin_states, bin_growth, bin_vec, bin_depth)

    print("INDEPENDENT ZERO-FLOAT VERIFICATION: ALL CHECKS AND 6 NEGATIVE CONTROLS PASSED!")
    print(f"  targetExponent   : {params['alpha'].numerator}/{params['alpha'].denominator}")
    print(f"  budget surplus   : {surplus.numerator}/{surplus.denominator}")
    print(f"  prime chains     : 6/6 exact-verified")
    print(f"  (5,43) sum*10^24 : {s215} (4913 rows, 1861 distinct widths)")
    print(f"  (19,23) sum*10^24: {s437} (3645 rows, depth K={params['odd437_depth']})")
    print(f"  (19,23) edges    : diff19={diff19_edges}, same19={same19_edges}, env19_pairs={env19_pairs}")
    print(f"  binary automaton : 25 states, 94 branches, depth m={bin_depth}")
    print(f"  negative controls: 6/6 rejected as expected")


if __name__ == "__main__":
    main()
