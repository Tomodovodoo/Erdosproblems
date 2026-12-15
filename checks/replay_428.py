"""Build the same Lean sources with the original 4.28.0 dependency lock."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".lake" / "replay_428"
VERSION = "leanprover/lean4:v4.28.0"
MATHLIB = "8f9d9cff6bd728b17a24e163c9402775d9e6a365"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages-dir", type=Path,
                        help="reuse a populated Lake packages directory with this exact lock")
    args = parser.parse_args()
    lock = json.loads((ROOT / "checks/mathlib-428.json").read_text(encoding="utf-8"))
    project = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    project = project.replace('rev = "v4.35.0-rc2"', f'rev = "{MATHLIB}"')
    if f'rev = "{MATHLIB}"' not in project:
        raise SystemExit("Unexpected Mathlib requirement in lakefile.toml")
    if args.packages_dir:
        packages = args.packages_dir.resolve(strict=True)
        for dep in lock["packages"]:
            path = packages / dep["name"]
            rev = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"],
                                          text=True).strip()
            if rev != dep["rev"]:
                raise SystemExit(f"Wrong revision in {path}")
        lock["packagesDir"] = packages.as_posix()
        project = f"packagesDir = {json.dumps(packages.as_posix())}\n" + project

    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "lean-toolchain").write_text(VERSION + "\n", encoding="utf-8")
    (OUT / "lakefile.toml").write_text(project, encoding="utf-8")
    (OUT / "lake-manifest.json").write_text(json.dumps(lock), encoding="utf-8")
    for src in [*ROOT.glob("*.lean"), *(ROOT / "Penny").rglob("*.lean")]:
        dst = OUT / src.relative_to(ROOT)
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)

    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "4")
    env.pop("ELAN_TOOLCHAIN", None)
    env.pop("LEAN_PATH", None)

    def lake(*cmd, **kwargs):
        return subprocess.run(["lake", *cmd], cwd=OUT, env=env, check=True, **kwargs)

    version = lake("env", "lean", "--version", stdout=subprocess.PIPE, text=True).stdout
    print(version, end="", flush=True)
    if "version 4.28.0," not in version:
        raise SystemExit("Expected Lean 4.28.0")
    if not args.packages_dir:
        lake("exe", "cache", "get")
    lake("build")
    lake("env", "lean", "--stdin", input=(ROOT / "checks/axioms.txt").read_bytes())
    graph = ROOT / "checks/GraphForm.lean"
    if graph.is_file():
        shutil.copyfile(graph, OUT / graph.name)
        lake("env", "lean", graph.name)


if __name__ == "__main__":
    main()
