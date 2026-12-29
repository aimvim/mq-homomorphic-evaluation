"""Run with lake env python check.py after fetching the pinned Mathlib cache."""
from pathlib import Path
import argparse
import os
import sys
import subprocess
from tempfile import TemporaryDirectory
from shutil import copyfile

MODULES = "Stages QuadraticImage Sampler Products Blocks Tables Minors Separation Bridge Defect Periods Extraction Privacy Filtration Shared Bias BiasMinors Slices Forced Growth".split()

def run(command, directory, env):
    process = subprocess.run(command, cwd=directory, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, encoding="utf-8", errors="replace")
    if process.stdout:
        print(process.stdout.rstrip(), flush=True)
    if process.returncode:
        raise SystemExit(f"Failed on {command[0]} {command[-1]} ({process.returncode})")
    if "sorryAx" in process.stdout or "uses 'sorry'" in process.stdout:
        raise SystemExit("An unfinished proof was detected.")

def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compile-only", action="store_true",
                        help="Skip the separate leanchecker replay.")
    parser.add_argument("--replay", nargs="+", choices=MODULES,
                        help="Limit kernel replay to the named modules.")
    args = parser.parse_args()
    if args.compile_only and args.replay:
        parser.error("Choose --compile-only or --replay.")
    selected = args.replay or MODULES
    root = Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="proof-", dir=root) as path:
        wd = Path(path)
        search = os.environ.get("LEAN_PATH")
        if not search:
            raise SystemExit("Use lake env python check.py or supply the Mathlib LEAN_PATH.")
        external = [str(Path(p).resolve()) for p in search.split(os.pathsep) if p and Path(p).resolve() != root]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(wd)] + external))
        for module in MODULES:
            copyfile(root / (module + ".lean"), wd / (module + ".lean"))
        run([sys.executable, "make_certificate.py", "--check"], root, env)
        run(["lean", "--version"], wd, env)
        for module in MODULES:
            print("Checking " + module, flush=True)
            run(["lean", "-DwarningAsError=true", "-o", module + ".olean",
                 module + ".lean"], wd, env)
        print(f"All {len(MODULES)} modules compiled.", flush=True)
        if args.compile_only:
            return
        for module in selected:
            run(["leanchecker", "--fresh", "--verbose", module], wd, env)
            print("Fresh replay passed for " + module, flush=True)
    print(f"Fresh replay completed for {len(selected)} modules.")

if __name__ == "__main__":
    main()
