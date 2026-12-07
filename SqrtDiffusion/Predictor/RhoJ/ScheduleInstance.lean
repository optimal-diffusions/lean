import SqrtDiffusion.Predictor.RhoJ.Loewner
import SqrtDiffusion.Algorithm.DirectApprox.SchedBridgeCertificates
import SqrtDiffusion.Algorithm.Execution.ExactCoarseCandidatePushforward

set_option linter.unusedSectionVars false

/-!
# The `ρ_J` exact-score comparison under the schedule parameters

`prop:approximate-exact-counterpart` for a coarse interval of the approximate-score schedule
`eq:schedule` (admissible schedule data, `Parameters/SchedBridgeScales`): the scalar facts of the
chain (`CoarseTrajectoryScale`, `3h ≤ log 2`, `𝔏₂⁻² ≤ L_h`) come from the schedule bridge, and the
domination constants become absolute: `e` for the Euler look-ahead point, `e^{3/2}` for the
auxiliary points and their segments, and `e^{1 + 624 C(2) (C_0+1)^4}` for the candidate values.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution Posterior Parameters Predictor

variable {c : Constants} {data : ProblemData}
variable (D : SchedBridgeData c data) (Cstar : ℝ)
variable (cρ : ℝ) [RhoJOK D.common.J cρ]
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (s h : ℝ)
variable (hD : D.Admissible) (hcal : CoarseTrajectoryCalibration c Cstar) (hC : 32 ≤ Cstar)
variable (hlo : D.hF ≤ h) (hhi : h ≤ D.hC)
variable (m : ℕ) (hm : m ≤ D.common.J)
variable (S : Set (EuclideanSpace ℝ (Fin data.d))) (hS : MeasurableSet S)
  (hSg : ∀ x ∈ S, RhoGood cρ prior D.common.two_le_J s h Cstar (1 / D.common.L2 ^ 2)
    (D.tolerance h) D.common.L2 D.common.d1 x m)
variable (μ : Measure (EuclideanSpace ℝ (Fin data.d))) (hμ : μ ≤ Channel.outputLaw prior s)

include hprior hD hcal hC hlo hhi hm hS hSg hμ in
/-- **`prop:approximate-exact-counterpart`(a) for the approximate-score schedule.** -/
theorem rhoJ_comparison_domination_schedule :
    (μ.restrict S).map (eulerMap prior s (3*h)) ≤
      ENNReal.ofReal (Real.exp 1) • Channel.outputLaw prior (s+3*h) ∧
    (∀ k : Fin D.common.J, k.val ≤ m → ∀ a : HullIndex D.common.J, ∀ θ ∈ Icc (0:ℝ) 1,
      (μ.restrict S).map (coarseAuxiliarySegment cρ prior D.common.two_le_J s h Cstar (k,a) θ) ≤
        ENNReal.ofReal (Real.exp (3/2)) • Channel.outputLaw prior (s+3*h)) ∧
    (∀ k : Fin D.common.J, k.val ≤ m → ∀ u ∈ Icc s (s+h),
      (μ.restrict S).map (canonicalCoarsePicard prior D.common.two_le_J s h (k.val+1) u) ≤
        ENNReal.ofReal (Real.exp (1+624*interpolationRemainderConstant 2*(c.C0+1)^4)) •
          Channel.outputLaw prior u) := by
  obtain ⟨hp, h3, heps, hepsL⟩ := Algorithm.DirectApprox.schedBridge_coarse_source_guards D Cstar h hD hcal hC hlo hhi
  have hh : 0 < h := hp.step_pos
  obtain ⟨hE, hA, hK⟩ := rhoJ_comparison_domination cρ prior hprior D.common.two_le_J s h Cstar
    (1 / D.common.L2 ^ 2) (D.tolerance h) D.common.L2 D.common.d1 hp h3 hC heps hepsL m hm S hS hSg μ hμ
  refine ⟨hE, hA, fun k hk u hu => (hK k hk u hu).trans ?_⟩
  refine Measure.le_iff.2 fun B hB => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
  exact exactCoarseCandidate_exponent_le D.common hcal.2.1 hh (by linarith [hu.2])

end SqrtDiffusion.RhoJ
