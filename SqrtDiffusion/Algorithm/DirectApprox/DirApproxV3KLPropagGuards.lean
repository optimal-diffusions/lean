import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropagPoint
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireClsFinal

/-!
# Propagation: the scalar guards of the transfer from computed to exact-score certificates

`docs/implementation/T5-v3-propagation.md`.  `DirKLPropagGuards` collects the scalar inequalities needed by the transfer of
`lem:shift` (`DirApproxV3KLPropagPoint.lean`) beyond those of `DirKLChain`, `DirKLDispHyp`, `DirKLGoodNum`:

* the guards of `lem:shift` at the exponent `c ≤ k.c_f` and level `16 d₁` for the displacements of the computed Euler and auxiliary points
  (`r = (6 + 10 C_* e^{c_ρ} J²) h ε_n`);
* `hM`: the transferred second moment constants are at most the `3 L_h` of `RhoGood.aux`;
* `hKLm`: the transferred forward KL bound is at most the `2/𝔏₂` of `RhoGood.kl_euler`.
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters

/-- The displacement `r = (6 + 10 C_* e^{c_ρ} J²) h ε_n` of a computed auxiliary point from its exact-score counterpart. -/
def dirKLPropagR (S : DirApproxSchedData) (h : ℝ) (N : ℕ) (cρ εn : ℝ) : ℝ :=
  (6 + 10 * S.X.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn

/-- **The scalar guards of the transfer** (see the module documentation).  `L = L_h`, `κ = S.X.κ`, `B = 11 κ L`, `L_acc = 44 κ L`. -/
structure DirKLPropagGuards {N : ℕ} (S : DirApproxSchedData) (h : ℝ) (k : DirKLConsts) (kl : DirKLKLParams)
    (cρ Ec εn R c : ℝ) : Prop where
  hc : 0 < c
  hck : c ≤ k.cf
  hR : 0 ≤ R
  hKR : 16 * S.d1 ≤ R ^ 2
  hradius : 16 * S.d1 + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2
  hrR : dirKLPropagR S h N cρ εn * R ≤ min (Real.log 2) (eulerTiltCommonRadius c)
  hrq : dirKLPropagR S h N cρ εn ^ 2 / c ≤ 1
  hM : 3 * max 1 (44 * (S.X.κ * S.tol h)) +
      (2 * (Real.sqrt (11 * (S.X.κ * S.tol h)) + Ec) +
        3 * max 1 (44 * (S.X.κ * S.tol h)) * dirKLPropagR S h N cρ εn) ^ 2 ≤ 3 * S.tol h
  hKLm : kl.k0 (schedParams S h) h + 6 * h * Ec * (2 * (Real.sqrt (11 * (S.X.κ * S.tol h)) + Ec)) +
      3 * max 1 (44 * (S.X.κ * S.tol h)) * (6 * h * Ec) ^ 2 ≤ 2 / S.L2

end SqrtDiffusion.Algorithm.DirectApprox
