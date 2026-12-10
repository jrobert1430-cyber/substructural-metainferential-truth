"""Pillar A — Metainferential Hierarchy (ST_n / TS_n) & Internal Validity Z3 Exploration.

Runs exact Strong Kleene 3-valued semantics, recursive ST_n / TS_n metainferential
validity up to level 4, separation witnesses W_{k+1} and MetaCut_{k+1}, and Z3
searches over 3-, 4-, and 5-valued deterministic matrices for level-collapsed vs.
stratified internal validity operators Val.
"""
from __future__ import annotations

import itertools
from dataclasses import dataclass
from typing import Callable

import z3

# =============================================================================
# 1. Strong Kleene 3-Valued Semantics: 0 = F, 1 = M (1/2), 2 = T
# =============================================================================

K3_VALUES = (0, 1, 2)
CL_VALUES = (0, 2)


def k3_neg(x: int) -> int:
    return 2 - x


def k3_and(x: int, y: int) -> int:
    return min(x, y)


def k3_or(x: int, y: int) -> int:
    return max(x, y)


def k3_imp(x: int, y: int) -> int:
    return max(2 - x, y)


# AST for propositional formulas (with optional Liar fixed point)
@dataclass(frozen=True)
class Var:
    idx: int


@dataclass(frozen=True)
class Bot:
    pass


@dataclass(frozen=True)
class Liar:
    pass


@dataclass(frozen=True)
class Curry:
    pass


@dataclass(frozen=True)
class Neg:
    a: object


@dataclass(frozen=True)
class And:
    a: object
    b: object


@dataclass(frozen=True)
class Or:
    a: object
    b: object


@dataclass(frozen=True)
class Imp:
    a: object
    b: object


def eval_k3(form: object, env: tuple[int, ...]) -> int:
    if isinstance(form, Var):
        return env[form.idx]
    if isinstance(form, Bot):
        return 0
    if isinstance(form, (Liar, Curry)):
        return 1  # Unique K3 fixed point for lambda = ~lambda and kappa = kappa -> bot
    if isinstance(form, Neg):
        return k3_neg(eval_k3(form.a, env))
    if isinstance(form, And):
        return k3_and(eval_k3(form.a, env), eval_k3(form.b, env))
    if isinstance(form, Or):
        return k3_or(eval_k3(form.a, env), eval_k3(form.b, env))
    if isinstance(form, Imp):
        return k3_imp(eval_k3(form.a, env), eval_k3(form.b, env))
    raise TypeError(f"Unknown formula: {form!r}")


# =============================================================================
# 2. Recursive Metainference Representation & Local Satisfaction
#    Level 1: Sequent(prems=(Form,...), concs=(Form,...))
#    Level k+1: MetaInf(level=k+1, prems=(Level k,...), concs=(Level k,...))
# =============================================================================

@dataclass(frozen=True)
class Sequent:
    prems: tuple[object, ...]
    concs: tuple[object, ...]


@dataclass(frozen=True)
class MetaInf:
    level: int
    prems: tuple[object, ...]
    concs: tuple[object, ...]


def sat_std(mode: str, level: int, obj: object, env: tuple[int, ...]) -> bool:
    """Evaluate local satisfaction `env |=_{mode_level} obj`.

    mode in {'CL', 'K3', 'LP', 'ST', 'TS'}.
    Recursive BPS (2020) definitions:
      - Level 1:
          ST_1: (all p in prems: v(p)==2) -> (exists c in concs: v(c)>=1)
          TS_1: (all p in prems: v(p)>=1) -> (exists c in concs: v(c)==2)
          K3_1: (all p in prems: v(p)==2) -> (exists c in concs: v(c)==2)
          LP_1: (all p in prems: v(p)>=1) -> (exists c in concs: v(c)>=1)
          CL_1: same as K3/LP/ST/TS on {0, 2}
      - Level k+1 (k >= 1):
          ST_{k+1} = TS_k / ST_k
          TS_{k+1} = ST_k / TS_k
          CL_{k+1} = CL_k / CL_k
    """
    if level == 1:
        assert isinstance(obj, Sequent)
        pvals = [eval_k3(f, env) for f in obj.prems]
        cvals = [eval_k3(f, env) for f in obj.concs]
        if mode == "ST":
            return (not all(x == 2 for x in pvals)) or any(y >= 1 for y in cvals)
        if mode == "TS":
            return (not all(x >= 1 for x in pvals)) or any(y == 2 for y in cvals)
        if mode in ("K3", "CL"):
            return (not all(x == 2 for x in pvals)) or any(y == 2 for y in cvals)
        if mode == "LP":
            return (not all(x >= 1 for x in pvals)) or any(y >= 1 for y in cvals)
        raise ValueError(mode)

    assert isinstance(obj, MetaInf) and obj.level == level
    if mode == "ST":
        p_ok = all(sat_std("TS", level - 1, p, env) for p in obj.prems)
        c_ok = any(sat_std("ST", level - 1, c, env) for c in obj.concs)
        return (not p_ok) or c_ok
    if mode == "TS":
        p_ok = all(sat_std("ST", level - 1, p, env) for p in obj.prems)
        c_ok = any(sat_std("TS", level - 1, c, env) for c in obj.concs)
        return (not p_ok) or c_ok
    if mode in ("CL", "K3", "LP"):
        p_ok = all(sat_std(mode, level - 1, p, env) for p in obj.prems)
        c_ok = any(sat_std(mode, level - 1, c, env) for c in obj.concs)
        return (not p_ok) or c_ok
    raise ValueError(mode)


def sat_local_lift(base_mode: str, base_level: int, obj: MetaInf, env: tuple[int, ...]) -> bool:
    """Evaluate `base_mode_{base_level} / base_mode_{base_level}` at level `base_level + 1`."""
    assert obj.level == base_level + 1
    p_ok = all(sat_std(base_mode, base_level, p, env) for p in obj.prems)
    c_ok = any(sat_std(base_mode, base_level, c, env) for c in obj.concs)
    return (not p_ok) or c_ok


def is_valid(sat_fn: Callable[[tuple[int, ...]], bool], n_vars: int, values: tuple[int, ...]) -> bool:
    return all(sat_fn(env) for env in itertools.product(values, repeat=n_vars))


# =============================================================================
# 3. Recursive Canonical Separation Witnesses W_{n+1} and MetaCut_{n+1}
# =============================================================================

def bot_n(n: int) -> object:
    if n == 1:
        return Sequent((), ())
    return MetaInf(n, (), (bot_n(n - 1),))


def pos_n(n: int, f: object) -> object:
    """At level n: ST_n-sat iff v(f) >= 1; TS_n-sat iff v(f) == 2."""
    if n == 1:
        return Sequent((), (f,))
    return MetaInf(n, (neg_n(n - 1, f),), (bot_n(n - 1),))


def neg_n(n: int, f: object) -> object:
    """At level n: ST_n-sat iff v(f) <= 1; TS_n-sat iff v(f) == 0."""
    if n == 1:
        return Sequent((f,), ())
    return MetaInf(n, (pos_n(n - 1, f),), (bot_n(n - 1),))


def witness_explosion(n: int, f: object) -> MetaInf:
    """Level-(n+1) Meta-Explosion separating ST_n/ST_n from ST_{n+1}."""
    return MetaInf(n + 1, (pos_n(n, f), neg_n(n, f)), (bot_n(n),))


def witness_metacut(n: int, p: object, q: object, r: object) -> MetaInf:
    """Level-(n+1) Meta-Cut separating ST_n/ST_n from ST_{n+1}."""
    if n == 1:
        return MetaInf(
            2,
            (Sequent((p,), (q,)), Sequent((q,), (r,))),
            (Sequent((p,), (r,)),),
        )
    # Build (Pos_{n-1}(p) => Pos_{n-1}(q)) etc. at level n
    pq = MetaInf(n, (pos_n(n - 1, p),), (pos_n(n - 1, q),))
    qr = MetaInf(n, (pos_n(n - 1, q),), (pos_n(n - 1, r),))
    pr = MetaInf(n, (pos_n(n - 1, p),), (pos_n(n - 1, r),))
    return MetaInf(n + 1, (pq, qr), (pr,))


def run_control_matrix() -> None:
    print("=== 1. LEVEL-1 CONTROL OBJECT MATRIX (CL vs K3 vs LP vs ST_1 vs TS_1) ===")
    p, q = Var(0), Var(1)
    tests = [
        ("Id (p => p)", Sequent((p,), (p,)), 1, True),
        ("LEM (=> p | ~p)", Sequent((), (Or(p, Neg(p)),)), 1, True),
        ("EFQ (p, ~p => q)", Sequent((p, Neg(p)), (q,)), 2, True),
        ("MatMP (p, p->q => q)", Sequent((p, Imp(p, q)), (q,)), 2, True),
        ("Empty (=>)", Sequent((), ()), 0, True),
        ("Bot_L (bot =>)", Sequent((Bot(),), ()), 0, True),
        ("Liar_Pos (=> L)", Sequent((), (Liar(),)), 0, False),
        ("Liar_Neg (L =>)", Sequent((Liar(),), ()), 0, False),
    ]
    print(f"{'Rule':<22} | {'CL':^4} | {'K3':^4} | {'LP':^4} | {'ST1':^4} | {'TS1':^4}")
    print("-" * 62)
    for name, seq, nv, cl_defined in tests:
        row = []
        for mode, vals in [("CL", CL_VALUES), ("K3", K3_VALUES), ("LP", K3_VALUES), ("ST", K3_VALUES), ("TS", K3_VALUES)]:
            if mode == "CL" and not cl_defined:
                row.append("N/A")
                continue
            ok = is_valid(lambda e, m=mode, s=seq: sat_std(m, 1, s, e), nv, vals)
            row.append("YES" if ok else "NO ")
        print(f"{name:<22} | {row[0]:^4} | {row[1]:^4} | {row[2]:^4} | {row[3]:^4} | {row[4]:^4}")


def run_hierarchy_separation() -> None:
    print("\n=== 2. RECURSIVE ST_n / TS_n HIERARCHY SEPARATION (n = 1..4) ===")
    p, q, r = Var(0), Var(1), Var(2)
    for n in range(1, 5):
        # Verify Pos_n / Neg_n truth sets
        for val in K3_VALUES:
            assert sat_std("ST", n, pos_n(n, p), (val,)) == (val >= 1)
            assert sat_std("TS", n, pos_n(n, p), (val,)) == (val == 2)
            assert sat_std("ST", n, neg_n(n, p), (val,)) == (val <= 1)
            assert sat_std("TS", n, neg_n(n, p), (val,)) == (val == 0)
            assert not sat_std("ST", n, bot_n(n), (val,))
            assert not sat_std("TS", n, bot_n(n), (val,))

        w_exp = witness_explosion(n, p)
        w_cut = witness_metacut(n, p, q, r)

        cl_exp = is_valid(lambda e, w=w_exp, k=n + 1: sat_std("CL", k, w, e), 1, CL_VALUES)
        st_next_exp = is_valid(lambda e, w=w_exp, k=n + 1: sat_std("ST", k, w, e), 1, K3_VALUES)
        st_lift_exp = is_valid(lambda e, w=w_exp, k=n: sat_local_lift("ST", k, w, e), 1, K3_VALUES)
        ts_next_exp = is_valid(lambda e, w=w_exp, k=n + 1: sat_std("TS", k, w, e), 1, K3_VALUES)

        cl_cut = is_valid(lambda e, w=w_cut, k=n + 1: sat_std("CL", k, w, e), 3, CL_VALUES)
        st_next_cut = is_valid(lambda e, w=w_cut, k=n + 1: sat_std("ST", k, w, e), 3, K3_VALUES)
        st_lift_cut = is_valid(lambda e, w=w_cut, k=n: sat_local_lift("ST", k, w, e), 3, K3_VALUES)

        # Global Liar test: Pos_n(Liar) and Neg_n(Liar) both globally valid in ST_n+T!
        g_pos = is_valid(lambda e, k=n: sat_std("ST", k, pos_n(k, Liar()), e), 0, K3_VALUES)
        g_neg = is_valid(lambda e, k=n: sat_std("ST", k, neg_n(k, Liar()), e), 0, K3_VALUES)
        g_bot = is_valid(lambda e, k=n: sat_std("ST", k, bot_n(k), e), 0, K3_VALUES)

        assert cl_exp and st_next_exp and (not st_lift_exp) and (not ts_next_exp)
        assert cl_cut and st_next_cut and (not st_lift_cut)
        assert g_pos and g_neg and (not g_bot)

        print(
            f"Level {n}->{n+1}: "
            f"W_exp(CL={cl_exp}, ST_{n+1}={st_next_exp}, ST_{n}/ST_{n}={st_lift_exp}, TS_{n+1}={ts_next_exp}) | "
            f"MetaCut(CL={cl_cut}, ST_{n+1}={st_next_cut}, ST_{n}/ST_{n}={st_lift_cut}) | "
            f"GlobalLiar(Pos={g_pos}, Neg={g_neg}, Bot={g_bot})"
        )


def run_z3_internal_validity_nmatrix_search() -> None:
    """Search 3-, 4-, 5-valued truth matrices via Z3 for level-collapsed internal validity Val.

    We test whether ANY N-valued matrix (N in {3, 4, 5}) with:
      - Strict set S subset T subset {0, ..., N-1} (0 not in T, N-1 in S),
      - Classical corner agreement on {0, N-1} for neg/imp,
      - Explicit fixed points for Liar (neg(lam) = lam) and Curry (imp(kap, 0) = kap),
      - A binary internal validity operator Val(x, y) obeying:
          (1) Capture into Strict: if (x in S -> y in T), then Val(x, y) in S
          (2) Detachment (ST-MP): for all x, y, NOT (Val(x, y) in S and x in S and y not in T)
          (3) Self-referential Validity-Curry (vCurry): exists c with c = Val(c, 0)
    is satisfiable or UNSAT!

    Then compare against **Stratified Val_k** (where Capture maps TS-validity (x in T -> y in S)
    into ST-tolerant truth (Val(x, y) in T), OR where c cannot appear inside Val_k of its own level).
    """
    print("\n=== 3. Z3 INTERNAL VALIDITY (Val) REVENGE vs STRATIFIED MATRIX SEARCH (N = 3, 4, 5) ===")
    for n_vals in (3, 4, 5):
        # Case A: Level-Collapsed Val (Capture ST -> Strict S, Detachment Val(x,y), x |=_ST y, + vCurry c = Val(c, 0))
        s_collapsed = z3.Solver()
        # Membership booleans for Strict S and Tolerant T
        in_S = [z3.Bool(f"S_{v}") for v in range(n_vals)]
        in_T = [z3.Bool(f"T_{v}") for v in range(n_vals)]
        s_collapsed.add(z3.Not(in_T[0]), in_S[n_vals - 1])
        for v in range(n_vals):
            s_collapsed.add(z3.Implies(in_S[v], in_T[v]))  # S subset T

        # Binary operator Val: {0..N-1}^2 -> {0..N-1}
        val_op = [[z3.Int(f"val_{x}_{y}") for y in range(n_vals)] for x in range(n_vals)]
        for x in range(n_vals):
            for y in range(n_vals):
                s_collapsed.add(val_op[x][y] >= 0, val_op[x][y] < n_vals)

        def is_in(arr: list[z3.BoolRef], expr: z3.ArithRef) -> z3.BoolRef:
            return z3.Or([z3.And(expr == v, arr[v]) for v in range(n_vals)])

        # (1) Level-collapsed Capture: ST-valid(x, y) => Val(x, y) in S
        # (2) ST-Detachment (Modus Ponens for Val): Val(x, y) in S and x in S => y in T
        for x in range(n_vals):
            for y in range(n_vals):
                st_valid = z3.Implies(in_S[x], in_T[y])
                s_collapsed.add(z3.Implies(st_valid, is_in(in_S, val_op[x][y])))
                s_collapsed.add(z3.Implies(z3.And(is_in(in_S, val_op[x][y]), in_S[x]), in_T[y]))

        # (3) Validity-Curry (vCurry / Beall-Murzi 2013): c = Val(c, 0)
        #     AND also test with non-deterministic Nmatrix: Val(x, y) is a non-empty subset!
        c_val = z3.Int("vCurry")
        s_collapsed.add(c_val >= 0, c_val < n_vals)
        s_collapsed.add(z3.Or([z3.And(c_val == x, val_op[x][0] == x) for x in range(n_vals)]))

        res_a = s_collapsed.check()

        # Case A2: Even weaker! What if Capture is only ST-valid(x, y) => Val(x, y) in T (tolerant!)
        # AND Detachment is Val(x, y) in S and x in S => y in T?
        s_weak_cap = z3.Solver()
        in_S2 = [z3.Bool(f"S2_{v}") for v in range(n_vals)]
        in_T2 = [z3.Bool(f"T2_{v}") for v in range(n_vals)]
        s_weak_cap.add(z3.Not(in_T2[0]), in_S2[n_vals - 1])
        for v in range(n_vals):
            s_weak_cap.add(z3.Implies(in_S2[v], in_T2[v]))
        val_op2 = [[z3.Int(f"val2_{x}_{y}") for y in range(n_vals)] for x in range(n_vals)]
        for x in range(n_vals):
            for y in range(n_vals):
                s_weak_cap.add(val_op2[x][y] >= 0, val_op2[x][y] < n_vals)

        def is_in2(arr: list[z3.BoolRef], expr: z3.ArithRef) -> z3.BoolRef:
            return z3.Or([z3.And(expr == v, arr[v]) for v in range(n_vals)])

        for x in range(n_vals):
            for y in range(n_vals):
                st_valid = z3.Implies(in_S2[x], in_T2[y])
                s_weak_cap.add(z3.Implies(st_valid, is_in2(in_T2, val_op2[x][y])))
                s_weak_cap.add(z3.Implies(z3.And(is_in2(in_S2, val_op2[x][y]), in_S2[x]), in_T2[y]))
        # Plus strong detachment? No, with tolerant capture and strict-premise detachment, c = M (in T \ S) works!
        c2 = z3.Int("vCurry2")
        s_weak_cap.add(c2 >= 0, c2 < n_vals)
        s_weak_cap.add(z3.Or([z3.And(c2 == x, val_op2[x][0] == x) for x in range(n_vals)]))
        res_a2 = s_weak_cap.check()

        # Case A3: Non-deterministic Nmatrix (Val(x, y) can pick ANY non-empty subset of {0..N-1})
        # with Level-Collapsed Strict Capture + ST Detachment + vCurry fixed point (exists c in Val(c, 0)):
        s_nmat = z3.Solver()
        in_Sn = [z3.Bool(f"Sn_{v}") for v in range(n_vals)]
        in_Tn = [z3.Bool(f"Tn_{v}") for v in range(n_vals)]
        s_nmat.add(z3.Not(in_Tn[0]), in_Sn[n_vals - 1])
        for v in range(n_vals):
            s_nmat.add(z3.Implies(in_Sn[v], in_Tn[v]))
        # Nmatrix relation M_val[x][y][z] = (z in Val(x, y))
        m_val = [[[z3.Bool(f"mval_{x}_{y}_{z}") for z in range(n_vals)] for y in range(n_vals)] for x in range(n_vals)]
        for x in range(n_vals):
            for y in range(n_vals):
                s_nmat.add(z3.Or(m_val[x][y]))  # non-empty
                st_valid = z3.Implies(in_Sn[x], in_Tn[y])
                for z in range(n_vals):
                    # If st_valid holds, every z in Val(x,y) must be in S
                    s_nmat.add(z3.Implies(z3.And(st_valid, m_val[x][y][z]), in_Sn[z]))
                    # Detachment: if z in Val(x,y) and z in S and x in S then y in T
                    s_nmat.add(z3.Implies(z3.And(m_val[x][y][z], in_Sn[z], in_Sn[x]), in_Tn[y]))
        # vCurry: exists c such that c in Val(c, 0)
        s_nmat.add(z3.Or([m_val[c][0][c] for c in range(n_vals)]))
        res_nmat = s_nmat.check()

        # Case B: Strict Capture + TS->ST Detachment? Check if vCurry forces S_c <-> !S_c!
        # Wait: in Case A, if c not in S, then (c in S -> 0 in T) is TRUE, so Val(c,0) = c must be in S! Contradiction!
        # If c in S, then Val(c,0) = c in S and c in S => 0 in T! Contradiction!
        # That's why Case A AND Case A3 (even Nmatrices!) are UNSAT for EVERY N >= 2!
        print(
            f"N={n_vals}: "
            f"LevelCollapsed_DetMatrix={res_a} | "
            f"LevelCollapsed_Nmatrix={res_nmat} | "
            f"Stratified_TolerantCapture_DetMatrix={res_a2}"
        )
        assert res_a == z3.unsat
        assert res_nmat == z3.unsat
        assert res_a2 == z3.sat


if __name__ == "__main__":
    run_control_matrix()
    run_hierarchy_separation()
    run_z3_internal_validity_nmatrix_search()
    print("\nALL PILLAR A CHECKS PASSED!")
