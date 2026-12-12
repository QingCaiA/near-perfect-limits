"""Clean build, declaration inventory, axiom audit and fresh replay. Stdlib only."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import json
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
lib = [Path("Near.lean"), *sorted(p.relative_to(root) for p in (root/"Near").rglob("*.lean"))]
scripts = [Path(n) for n in ["Audit.lean", "Statements.lean", "lean-toolchain",
                            "lakefile.toml", "lake-manifest.json", "verify.py"]]
inputs = lib + scripts
data = {p: (root/p).read_bytes().replace(b"\r\n", b"\n") for p in inputs}
if json.loads(data[Path("lake-manifest.json")])["packages"]:
    raise SystemExit("Unexpected dependency")

forbidden = re.compile(
    r"\b(axiom|sorry|sorryAx|admit|native_decide|unsafe|partial|ofReduceBool|ofReduceNat|"
    r"skipKernelTC|implemented_by|extern|run_cmd|run_tac|trustCompiler|set_option)\b")
names = []
definitions = []
for p in lib:
    src = data[p].decode()
    if hit := forbidden.search(src):
        raise SystemExit(f"Unexpected token in {p}: {hit.group()}")
    names += re.findall(r"^theorem ([^ \n({:]+)", src, re.M)
    definitions += re.findall(r"^(?:def|abbrev) ([^ \n({:]+)", src, re.M)
expected = "import Near\n\n" + "".join(f"#print Near.{n}\n" for n in definitions)
expected += "\n" + "".join(f"#check Near.{n}\n#print axioms Near.{n}\n" for n in names)
if "--index" in sys.argv:
    (root/"Statements.lean").write_bytes(expected.encode())
    raise SystemExit(0)
if data[Path("Statements.lean")].decode() != expected:
    raise SystemExit("Statement inventory mismatch")
logs = {}
with TemporaryDirectory(prefix=".check-", dir=root) as scratch:
    tmp = Path(scratch)
    for p in inputs:
        (tmp/p).parent.mkdir(exist_ok=True, parents=True)
        (tmp/p).write_bytes(data[p])

    def run(cmd, *checks):
        print("+", cmd, flush=True)
        proc = subprocess.run(cmd.split(), cwd=tmp, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
        s = proc.stdout
        if proc.returncode or any(w in s for w in ["error:", "warning:", "sorryAx"]) or any(
                w not in s for w in checks):
            raise SystemExit(s + f"\nCommand or output check failed: {cmd}")
        return "$ " + cmd + "\n" + s.strip() + "\nexit 0\n"

    logs["build"] = run("lean --version", "4.36.0", "611c117b") + run("lake --version", "4.36.0")
    logs["build"] += run("lake build", "Build completed successfully")
    logs["statements"] = run("lake env lean Statements.lean", *[f"'Near.{n}'" for n in names])
    logs["axioms"] = run("lake env lean Audit.lean", f"PASS {len(lib)} modules,",
                         *["MODULE " + ".".join(p.with_suffix("").parts) + " (" for p in lib])
    logs["replay"] = run("lake env leanchecker --fresh --verbose Near",
                         "replaying Near with --fresh")
    logs["sha256"] = "".join(sha256(data[p]).hexdigest() + "  " + p.as_posix() + "\n"
                             for p in inputs)
dest = root/"verification"
if "--record" in sys.argv:
    dest.mkdir(exist_ok=True)
    for name, s in logs.items():
        (dest/(name+".txt")).write_bytes(s.encode())
elif logs["sha256"] != (dest/"sha256.txt").read_text(encoding="utf8"):
    raise SystemExit("Verified inputs differ from recorded inputs")
print(f"PASS {len(definitions)} definitions, {len(names)} public theorems with types and axiom reports")
print(logs["axioms"].splitlines()[-2])
print("PASS fresh kernel replay")
