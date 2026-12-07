#!/usr/bin/env python3
"""Check the pinned joint companion from any directory; optionally replay Lean's axiom report."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / "companions"
CHECKS = {
    "AuditPublishedUpper20261204.lean": {
        "DiffusionLower.Published20261204.published_upper_theorem_1_2",
        "DiffusionLower.RevisedPadding.intrinsic_query_hellinger_with_remainder",
        "DiffusionLower.RevisedPadding.gaussian_entire_common_score_tv",
        "SqrtDiffusion.Published20261204.published_theorem_1_1",
        "SqrtDiffusion.Algorithm.Digestion.paper_revised_counted_sampler_Hellinger",
    },
    "AuditPublishedUpperAppendixL20261204.lean": {
        "SqrtDiffusion.Published20261204.published_theorem_1_1",
        "SqrtDiffusion.Published20261204.published_theorem_L1_literal_uniform",
        "SqrtDiffusion.Published20261204.exists_published_theorem_L2_literal",
        "SqrtDiffusion.klDiv_rareMixture_le",
        "SqrtDiffusion.Algorithm.Digestion.ProgramConfig.nativeProgramRight_count_measurable",
        "SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS.trueUncutCountedSampler_raw_mean_integrable",
    },
}
CHECKS.update({'AuditPublishedLower20261204AppendixA.lean': {'DiffusionLower.Published20261204.appendix_A1_dense_spatial',
                                               'DiffusionLower.Published20261204.appendix_A1_exact_spatial',
                                               'DiffusionLower.Published20261204.appendix_A1_sparse_spatial',
                                               'DiffusionLower.Published20261204.appendix_A2_common_risk',
                                               'DiffusionLower.Published20261204.appendix_A2_common_spatial',
                                               'DiffusionLower.Published20261204.appendix_A2_reference_risk',
                                               'DiffusionLower.Published20261204.appendix_A2_reference_spatial',
                                               'DiffusionLower.Published20261204.published_proposition_A_3',
                                               'DiffusionLower.Published20261204.published_proposition_A_3_intrinsic',
                                               'DiffusionLower.Published20261204.published_proposition_A_3_polynomial'},
 'AuditPublishedLower20261204Core.lean': {'DiffusionLower.Published20261204.published_corollary_6_2',
                                          'DiffusionLower.Published20261204.published_corollary_6_2_companion_sampler',
                                          'DiffusionLower.Published20261204.published_lemma_2_9',
                                          'DiffusionLower.Published20261204.published_section_6_3',
                                          'DiffusionLower.Published20261204.published_theorem_1_1',
                                          'DiffusionLower.Published20261204.published_theorem_1_1_absolute_lip',
                                          'DiffusionLower.Published20261204.published_theorem_3_1',
                                          'DiffusionLower.Published20261204.published_theorem_4_1',
                                          'DiffusionLower.Published20261204.published_theorem_4_1_both_scores',
                                          'DiffusionLower.Published20261204.published_theorem_5_1',
                                          'DiffusionLower.Published20261204.published_theorem_5_1_entire_score',
                                          'DiffusionLower.Published20261204.published_theorem_5_4',
                                          'DiffusionLower.Published20261204.published_theorem_5_4_budget',
                                          'DiffusionLower.Published20261204.published_theorem_6_1',
                                          'DiffusionLower.Published20261204.published_theorem_6_1_both_scores',
                                          'DiffusionLower.Published20261204.published_theorem_6_1_both_scores_polynomial',
                                          'DiffusionLower.Published20261204.published_theorem_6_1_constant'}})
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for paper in ("upper", "lower"):
        parser.add_argument(f"--{paper}-pdf", type=Path, help=f"check the {paper} manuscript by SHA-256")
    parser.add_argument("--axioms", action="store_true", help="run the named Lean checks after building")
    args = parser.parse_args()
    manifest = (ROOT / "SHA256SUMS").read_text().splitlines()
    for line in manifest:
        digest, name = line.split("  ", 1)
        path = ROOT / name
        if not path.is_file() or sha(path) != digest:
            sys.exit(f"source hash mismatch: {name}")
    print(f"Verified {len(manifest)} packaged files.")
    for paper in ("upper", "lower"):
        pdf = getattr(args, f"{paper}_pdf")
        if pdf:
            pin = json.loads((DOC / f"{paper}-20261204" / "pin.json").read_text())
            if sha(pdf) != pin["pdf_sha256"]:
                sys.exit(f"PDF does not match the {paper} manuscript release.")
            print(f"Verified the December 4 {paper} manuscript.")
    if not args.axioms:
        return
    for script, required in CHECKS.items():
        proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", f"scripts/{script}"],
                              cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(proc.stdout, end="")
        proc.check_returncode()
        reported = set()
        for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", proc.stdout):
            if any(a.strip() not in ALLOWED for a in axioms.split(",") if a.strip()):
                sys.exit(f"unexpected axiom for {name}: {axioms}")
            reported.add(name)
        for name in re.findall(r"'([^']+)' does not depend on any axioms", proc.stdout):
            reported.add(name)
        if reported != required:
            sys.exit(f"incomplete or unexpected axiom report for {script}: {reported ^ required}")
    print("The audited endpoints use only the three listed standard Lean axioms.")

if __name__ == "__main__":
    main()
