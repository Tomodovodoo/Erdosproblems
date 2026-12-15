"""Run Lake Comparator with the two independent kernels used by Palomar."""

import json
from pathlib import Path
import subprocess
import tempfile


def main():
    root = Path(__file__).resolve().parents[1]
    config = json.loads((root / "comparator.json").read_text(encoding="utf-8"))
    if "external_kernels" in config:
        raise SystemExit("Remove external_kernels from the submitted configuration.")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=root, text=True)
    binaries = Path(prefix.strip()) / "bin"
    config.pop("enable_nanoda", None)
    config["external_kernels"] = {
        "nanoda": [str(binaries / "nanoda_bin")],
        "con-ron": [str(binaries / "con-ron")],
    }
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "comparator.json"
        path.write_text(json.dumps(config), encoding="utf-8")
        return subprocess.call(["lake", "comparator", "--config", str(path)], cwd=root)


if __name__ == "__main__":
    raise SystemExit(main())
