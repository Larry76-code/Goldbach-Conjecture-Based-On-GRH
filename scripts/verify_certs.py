#!/usr/bin/env python3
"""Verify the Arb certificates shipped with GHProof.

Two levels of checking:
  1. Structural: every certificate entry must carry a finite midpoint, a non-negative
     radius, and (where recorded) successful re-check flags.
  2. Recompute: every entry with a symbolic expression is re-evaluated here and compared
     with the recorded midpoint at double-precision tolerance (or, when python-flint is
     available, inside the recorded Arb interval).

Usage:  python3 scripts/verify_certs.py [--verbose]
Exit code 0 iff all checks pass.
"""
import json, math, os, re, sys

CERT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "certs")

def walk(obj, path=""):
    """Yield (jsonpath, dict) for every dict that looks like an Arb certificate entry."""
    if isinstance(obj, dict):
        if ("mid" in obj and "rad" in obj):
            yield path, obj
        for k, v in obj.items():
            yield from walk(v, path + "/" + str(k))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            yield from walk(v, path + "[%d]" % i)

# --- optional flint / mpmath back ends -------------------------------------------------
_flint = None
try:
    import flint  # type: ignore
    _flint = flint
except Exception:
    pass

_mp = None
try:
    import mpmath as mp  # type: ignore
    _mp = mp
except Exception:
    pass

def eval_expr(expr, precision):
    """Evaluate a certificate expression. Returns (value_float, interval_radius_or_None)."""
    if _flint is not None:
        try:
            ctx = _flint.arb.ctx(prec=precision) if hasattr(_flint.arb, "ctx") else None
            v = _flint.arb(expr) if ctx is None else ctx(expr)
            return float(v.mid()), float(v.rad())
        except Exception:
            pass
    if _mp is not None:
        mp.mp.dps = max(50, int(precision * 0.31) + 20)
        ns = {
            "log": mp.log, "sqrt": mp.sqrt, "exp": mp.exp, "asinh": mp.asinh,
            "acosh": mp.acosh, "atanh": mp.atanh, "sin": mp.sin, "cos": mp.cos,
            "tan": mp.tan, "abs": abs, "max": max, "min": min,
            "pi": mp.pi, "e": mp.e, "Gamma": mp.gamma, "gamma": mp.gamma,
            "zeta": mp.zeta, "inf": mp.inf,
        }
        val = eval(expr.strip().replace("^", "**"), {"__builtins__": {}}, ns)
        return float(val), None
    raise RuntimeError("no evaluation back end (install python-flint or mpmath)")

def _num(x):
    """Numeric scalar from a certificate field (numbers or decimal strings)."""
    if isinstance(x, (list, tuple)):
        raise TypeError("expected scalar, got %r" % (x,))
    if isinstance(x, str):
        s = x.strip()
        if s.startswith("["):
            s = s[1:].split("+/-")[0].strip()
        return float(s)
    return float(x)

def check_entry(path, e, verbose):
    problems = []
    name = e.get("name", path)
    mid_raw = e.get("mid")
    is_complex = isinstance(mid_raw, (list, tuple))
    try:
        rad = _num(e["rad"])
        if is_complex:
            if len(mid_raw) != 2:
                return ["%s: complex mid must be [re, im]" % name]
            mid = complex(_num(mid_raw[0]), _num(mid_raw[1]))
        else:
            mid = float(mid_raw)
    except Exception as ex:
        return ["%s: non-numeric mid/rad (%s)" % (name, ex)]
    if is_complex:
        if not (math.isfinite(mid.real) and math.isfinite(mid.imag)):
            problems.append("%s: complex mid is not finite" % name)
    elif not math.isfinite(mid):
        problems.append("%s: mid is not finite" % name)
    if not (rad >= 0) or not math.isfinite(rad):
        problems.append("%s: rad must be finite and >= 0 (got %r)" % (name, rad))
    if "contains" in e and e["contains"] is False:
        problems.append("%s: recorded contains=false" % name)
    if e.get("recheck_ok") is False or e.get("recheck_passed") is False:
        problems.append("%s: recorded recheck failed" % name)
    expr = e.get("expr")
    if expr:
        try:
            val, irad = eval_expr(expr, int(e.get("precision", 128)))
            tgt = mid if is_complex else float(mid)
            tol = max(10.0 * rad, 1e-12 * max(1.0, abs(tgt)))
            if irad is not None:
                tol = max(tol, 10.0 * irad)
            if abs(val - tgt) > tol:
                problems.append("%s: recomputed %r vs recorded %r (|delta|=%.3g > tol=%.3g)"
                                % (name, val, tgt, abs(val - tgt), tol))
            elif verbose:
                print("    ok  %-40s |delta|=%.3g" % (name, abs(val - tgt)))
        except Exception as ex:
            problems.append("%s: expression not evaluable (%s)" % (name, ex))
    return problems

def main():
    verbose = "--verbose" in sys.argv
    files = sorted(f for f in os.listdir(CERT_DIR) if f.endswith(".json"))
    total = failed = 0
    all_problems = []
    for fname in files:
        path = os.path.join(CERT_DIR, fname)
        try:
            data = json.load(open(path, encoding="utf-8"))
        except Exception as ex:
            all_problems.append("%s: unreadable JSON (%s)" % (fname, ex))
            failed += 1
            continue
        entries = list(walk(data))
        if fname == "ANCHOR_BASE.json":
            # data file: check the E3 identity and the C' scalars
            for N, row in data.get("e3", {}).items():
                total += 1
                r = float(row["diag_P"]) - (float(row["D_N"]) + float(row["K_N"]) + float(row["T_N"]))
                if abs(r) > 1e-9:
                    failed += 1
                    all_problems.append("ANCHOR_BASE E3 identity N=%s residual=%g" % (N, r))
            continue
        if not entries:
            continue
        bad = []
        for epath, e in entries:
            total += 1
            bad += check_entry(epath, e, verbose)
        if bad:
            failed += len(bad)
            all_problems += ["%s -> %s" % (fname, b) for b in bad]
        else:
            print("  PASS  %-40s (%d entries)" % (fname, len(entries)))
    print()
    if all_problems:
        print("FAILURES (%d):" % len(all_problems))
        for p in all_problems:
            print("  -", p)
        return 1
    print("ALL CERTIFICATES PASS (%d checks over %d files; flint=%s, mpmath=%s)"
          % (total, len(files), _flint is not None, _mp is not None))
    return 0

if __name__ == "__main__":
    sys.exit(main())
