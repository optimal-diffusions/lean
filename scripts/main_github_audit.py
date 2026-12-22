"""Build the combined current sources and audit their full project import closure."""
from pathlib import Path
import hashlib
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
modules = ["SqrtDiffusion.Channel.IntrinsicEnergy",
           "SqrtDiffusion.Algorithm.V3KLAuxReverseKernel",
           "SqrtDiffusion.Published20261204.Upper",
           "SqrtDiffusion.Published20261204.AppendixLLiteralUniform",
           "DiffusionLower.Revision20261203.PreprocessingUnitDilationPrograms",
           "DiffusionLower.Revision20261203", "DiffusionLower.Cloud.RevisedInformationKL"]
if sys.argv[1:] == ["--checkpoint"]:
    modules.extend(line.split()[1] for line in (root / "scripts/MainGithubCheckpoint.lean").read_text().splitlines()
                   if line.startswith(("import DiffusionLower.", "import SqrtDiffusion.")))
    modules = list(dict.fromkeys(modules))
elif sys.argv[1:]:
    raise SystemExit("Usage: python3 scripts/main_github_audit.py [--checkpoint]")
else:
    for folder in ("SqrtDiffusion/CurrentMatching", "SqrtDiffusion/CurrentUpper",
               "DiffusionLower/CurrentManuscript"):
        modules.extend(".".join(p.relative_to(root).with_suffix("").parts)
                   for p in sorted((root / folder).rglob("*.lean")))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


pins = {"lake-manifest.json", "lakefile.toml", "lean-toolchain", "scripts/UpperFullCoverageAudit.lean",
        "scripts/main_github_audit.py"}
if sys.argv[1:]:
    pins.add("scripts/MainGithubCheckpoint.lean")
before = {str(path.relative_to(root)): digest(path)
          for folder in ("SqrtDiffusion", "DiffusionLower")
          for path in (root / folder).rglob("*.lean")}
before.update({name: digest(root / name) for name in pins})
print(*modules, sep="\n", file=sys.stderr)
subprocess.run(["lake", "--wfail", "build", *modules], cwd=root, check=True, stdout=sys.stderr)
template = (root / "scripts/UpperFullCoverageAudit.lean").read_text()
audit = "\n".join("import " + m for m in modules) + "\n" + template.split("import SqrtDiffusion\n", 1)[1]
audit = audit[:audit.index("  let roots := ")] + audit[audit.index("  unless count > 0"):]
with tempfile.TemporaryDirectory() as tmp:
    script = Path(tmp) / "MainGithubAudit.lean"
    script.write_text(audit)
    with tempfile.TemporaryFile() as log:
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(script)],
                             cwd=root, stdout=log)
        log.seek(0)
        if run.returncode:
            shutil.copyfileobj(log, sys.stdout.buffer)
            sys.exit(run.returncode)
        owners = {line.split(b"\t")[1].strip().decode() for line in log
                  if line.startswith(b"INDEPENDENT_MODULE\t")}
        if set(modules) - owners:
            raise SystemExit(f"Missing imports: {set(modules) - owners}")
        required = pins | {name.replace(".", "/") + ".lean" for name in owners}
        for name in sorted(required):
            if before.get(name) != digest(root / name):
                raise SystemExit(f"Source changed during audit: {name}")
            print(f"SOURCE_SHA256\t{before[name]}\t{name}")
        sys.stdout.flush()
        log.seek(0)
        shutil.copyfileobj(log, sys.stdout.buffer)
