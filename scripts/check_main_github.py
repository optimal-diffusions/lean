"""Check manuscript identity, statement inventory and current evidence against Lean audit logs."""
import argparse
import hashlib
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
ledger = json.loads((root / "docs/main-github/ledger.json").read_text())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path, nargs="?", default=root.parent / ledger["source"])
parser.add_argument("--census", type=Path)
parser.add_argument("--require-complete", action="store_true")
args = parser.parse_args()
data = args.source.read_bytes()
if hashlib.sha256(data).hexdigest() != ledger["sha256"]:
    raise SystemExit("Current manuscript differs from the reviewed source")
text = data.decode()
pattern = r"(?ms)^\s*?(\\begin\{(theorem|corollary|lemma|proposition|remark|boxedalg|construction|definition)\}.*?\\end\{\2\})"
blocks = [(text.count("\n", 0, m.start(1)) + 1, m[2], hashlib.sha256(m[1].encode()).hexdigest())
          for m in re.finditer(pattern, text)]
claims = ledger["claims"]
if blocks != [(r["line"], r["kind"], r["sha256"]) for r in claims]:
    raise SystemExit("Statement inventory mismatch")
extras = ledger["supplementary"]
lines = data.splitlines(keepends=True)
if not extras or len({r["line"] for r in extras}) != len(extras):
    raise SystemExit("Missing or duplicate supplementary entries")
for r in extras:
    start, end = r["line"], r["end"]
    if not 1 <= start <= end <= len(lines) or hashlib.sha256(
            b"".join(lines[start-1:end])).hexdigest() != r["sha256"]:
        raise SystemExit(f"Supplementary source mismatch at {start}")
claims = claims + extras
names = {n for r in claims for n in r["declarations"]}
unresolved = [r["line"] for r in claims if r["status"] != "accepted" or
              not r["declarations"] or not r.get("independent_review")]
print(f"{len(blocks)} source blocks and {len(extras)} supplementary checks, {len(names)} mapped names, {len(unresolved)} awaiting acceptance")
if args.census:
    verified, owners = set(), set()
    types, axioms = set(), set()
    passed = False
    with args.census.open() as stream:
        for line in stream:
            if line.startswith("SOURCE_SHA256\t"):
                _, expected, name = line.rstrip().split("\t")
                path = (root / name).resolve()
                if root not in path.parents or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
                    raise SystemExit(f"Audit source mismatch: {name}")
                verified.add(name)
            elif line.startswith("INDEPENDENT_MODULE\t"):
                owners.add(line.rstrip().split("\t")[1].replace(".", "/") + ".lean")
            elif line.startswith("FULL_TYPE\t"):
                types.add(line.split("\t", 3)[2])
            elif line.startswith("INDEPENDENT_DECL\t"):
                _, _, name, deps = line.rstrip("\n").split("\t", 3)
                if set(deps.split(",")) - {"", "propext", "Classical.choice", "Quot.sound"}:
                    raise SystemExit(f"Unexpected axiom for {name}")
                axioms.add(name)
            elif line.startswith("INDEPENDENT_PASS count="):
                passed = len(types) == len(axioms) == int(line.split("=")[1]) > 0
    required = owners | {"lake-manifest.json", "lakefile.toml", "lean-toolchain",
                         "scripts/UpperFullCoverageAudit.lean", "scripts/main_github_audit.py"}
    if args.require_complete:
        for folder in ("SqrtDiffusion/CurrentMatching", "SqrtDiffusion/CurrentUpper",
                       "DiffusionLower/CurrentManuscript"):
            required.update(str(p.relative_to(root)) for p in (root / folder).rglob("*.lean"))
    if not owners or required - verified:
        raise SystemExit(f"Missing source receipts: {len(required - verified)}")
    if not passed or types != axioms or names - (types & axioms):
        raise SystemExit(f"Census incomplete or unmapped names: {sorted(names - (types & axioms))}")
if args.require_complete and (unresolved or not args.census):
    raise SystemExit(f"Acceptance needs a passing census and independent review on lines {unresolved}")
