"""Replay a complete source file and audit Lean's own #print axioms output.

With the Lean toolchain and Mathlib installed via Lake:
    python verify.py --all
    python verify.py
Alternatively pass --cache with a prepared offline toolchain directory.
Verification never opens the network directly.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
MATHLIB = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FILES = {
    'convexity': ('HigherConvexity', {
        'Brady.HigherOrder.sum_le_of_monotone_deriv',
        'Brady.Kernel.point_tn',
        'Brady.Schubr.counterexample',
        'Brady.Schubr.counterexample_unit',
        'Brady.Schubr.interval_counterexample',
        'Brady.Schubr.question_one_false',
        'Brady.Schubr.question_one_false_unit',
        'Brady.Threshold.Intervals.proper_failure',
        'Brady.Threshold.Intervals.short',
        'Brady.Threshold.Intervals.unit_reversal',
        'Brady.Threshold.Intervals.whole',
        'Brady.Threshold.Nodes.lift',
        'Brady.Threshold.Nodes.six_begin',
        'Brady.Threshold.Reversal.fails',
        'Brady.Threshold.Reversal.pad',
        'Brady.Threshold.Small.coeff_match',
        'Brady.Threshold.all_intervals',
        'Brady.Threshold.annihilate',
        'Brady.Threshold.base_nodes',
        'Brady.Threshold.bernoulliWeight_nonneg',
        'Brady.Threshold.bernoulliWeight_sum',
        'Brady.Threshold.bernoulli_choose',
        'Brady.Threshold.binomial_diff',
        'Brady.Threshold.binomial_reversal',
        'Brady.Threshold.classification',
        'Brady.Threshold.large',
        'Brady.Threshold.large_interval',
        'Brady.Threshold.positive_near',
        'Brady.Threshold.positive_witness',
        'Brady.Threshold.project_nodes',
        'Brady.Threshold.raw_failure',
        'Brady.Threshold.root_path',
        'Brady.Threshold.schubr_interval',
        'Brady.Threshold.schubr_question_one',
        'Brady.Threshold.separator_admissible',
        'Brady.Threshold.signed_iff_interval',
        'Brady.Threshold.small',
        'Brady.Threshold.transfer',
        'Brady.approx_at',
        'Brady.between',
        'Brady.brady_conjecture',
        'Brady.classical_iff',
        'Brady.compact_rank_path',
        'Brady.convex_iff',
        'Brady.first_iff',
        'Brady.hasMove',
        'Brady.higher_intermediate',
        'Brady.higher_path',
        'Brady.kernel_tn',
        'Brady.make_blocks',
        'Brady.moments_intermediate',
        'Brady.move_matrix',
        'Brady.simultaneous_path',
        'Brady.towards_of_move',
    }),
}

def check_env(cache):
    env = os.environ.copy()
    lean_dir = ROOT / "lean"
    if cache:
        cache = cache.expanduser().resolve()
        bin_dir = cache / "lean-4.24.0-linux" / "bin"
        env["PATH"] = str(bin_dir) + os.pathsep + env["PATH"]
        paths = (cache / "leanpath").read_text().strip().split(os.pathsep)
        if any(not Path(p).is_absolute() or cache not in Path(p).resolve().parents for p in paths):
            raise RuntimeError("Dependency path contains an unexpected directory")
        env["LEAN_PATH"] = os.pathsep.join(paths)
        ml = cache / "mathlib4"
        cmd = [str(bin_dir / "lean")]
    else:
        env.pop("LEAN_PATH", None)
        ml = lean_dir / ".lake" / "packages" / "mathlib"
        cmd = ["lake", "env", "lean"]
    if not ml.is_dir():
        raise RuntimeError("Set up Mathlib first. See README.md.")
    rev = subprocess.check_output(["git", "-C", str(ml), "rev-parse", "HEAD"],
                                  text=True).strip()
    if rev != MATHLIB:
        raise RuntimeError("Unexpected Mathlib revision " + rev)
    ver = subprocess.check_output(cmd + ["--version"], cwd=lean_dir, env=env,
                                  text=True).strip()
    if "version 4.24.0," not in ver:
        raise RuntimeError("Unexpected compiler " + ver)
    return env, cmd, ver


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cache", type=Path)
    targets = ap.add_mutually_exclusive_group()
    for name in FILES:
        targets.add_argument("--" + name, action="store_const", const=name, dest="target")
    targets.add_argument("--all", action="store_true")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--out", type=Path, default=ROOT/"audit")
    args = ap.parse_args()
    if args.all:
        for target in FILES:
            option = ["--" + target]
            cmd = [sys.executable, str(ROOT/"verify.py"), "--jobs", str(args.jobs), "--out", str(args.out)] + option
            if args.cache:
                cmd += ["--cache", str(args.cache)]
            if subprocess.call(cmd):
                return 1
        return 0
    name, expected = FILES[args.target or next(iter(FILES))]
    src = ROOT / "lean" / (name + ".lean")
    args.out.mkdir(parents=True,exist_ok=True)
    report = args.out/(src.stem+".log")
    data = src.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    s = data.decode("utf8")
    imports = re.findall(r"^import (\S+)",s,re.M)
    if not imports or not all(m.startswith("Mathlib.") for m in imports):
        raise RuntimeError("Unexpected import")
    if re.search(r"\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|implemented_by|extern)\b",s):
        raise RuntimeError("Unexpected token")
    env, command, version = check_env(args.cache)
    opts = [f"-j{args.jobs}", "-t0", "-DwarningAsError=true", src.name]
    header = (f"{version}\nMathlib {MATHLIB}\n"
              f"Command: lean {' '.join(opts)}\n"
              f"Source SHA256: {digest}\n"
              f"Source: {len(s.splitlines())} lines; {len(imports)} direct Mathlib imports\n")
    print(header,flush=True)
    start = time.monotonic()
    with report.open("w", encoding="utf8",newline="\n") as log:
        log.write(header+"\n")
        log.flush()
        result = subprocess.run(command+opts,cwd=src.parent,env=env,stdout=log,
                                stderr=subprocess.STDOUT,check=False)
    elapsed = time.monotonic()-start
    output = report.read_text(encoding="utf8")
    failures = []
    if result.returncode:
        failures.append(f"Compiler exit code {result.returncode}")
    if src.read_bytes() != data:
        failures.append("Source changed during compilation")
    if re.search(r"error:|warning:|sorryAx|Lean\.ofReduceBool|^panic",output,re.M):
        failures.append("Unexpected compiler diagnostic or axiom")
    checked = {}
    for name, axioms in re.findall(r"'(.+?)' depends on axioms:\s*\[([^\]]*)\]",output):
        checked[name] = {a.strip() for a in axioms.split(",") if a.strip()}
    for name in re.findall(r"'(.+?)' does not depend on any axioms",output):
        checked[name] = set()
    for name, axioms in checked.items():
        if not axioms <= ALLOWED:
            failures.append(f"Unexpected dependency {name}: {axioms-ALLOWED}")
    if not expected <= checked.keys():
        failures.append("Missing reports: "+str(sorted(expected - checked.keys())))
    if len(re.findall(r"^#print axioms ",s,re.M)) != len(checked):
        failures.append("Check number of #print axioms outputs")
    footer = (f"\nLean exit code: {result.returncode}\nDistinct axiom reports: {len(checked)}\n"
              f"Wall time in seconds: {elapsed:.2f}\n"+
              ("\n".join(failures)+"\nFAIL\n" if failures else "PASS\n"))
    with report.open("a",encoding="utf8",newline="\n") as log:
        log.write(footer)
    print(footer)
    return int(bool(failures))

if __name__ == "__main__":
    sys.exit(main())
