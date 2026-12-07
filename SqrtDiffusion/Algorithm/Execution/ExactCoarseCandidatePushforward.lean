import SqrtDiffusion.Algorithm.Execution.ExactCoarseCandidateDensity
import SqrtDiffusion.Algorithm.Execution.CoarseCandidateRetainedTransport

/-! # Literal exact-schedule real-candidate law domination on measurable starts

The generic carrier is measurable by hypothesis; the concrete retained start
set has proved measurability from the original measurable seed arrays. Neither
arbitrary-history projection measurability nor seed integration is inferred.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Parameters Predictor

/-- The causal exponent is bounded by the existing fixed source constant. -/
theorem exactCoarseCandidate_exponent_le (p : Common) (hpow : 4≤p.constants.CL2)
    {h τ : ℝ} (hh : 0<h) (hτ : τ≤h) :
    lebesgueLog (p.J-1)*(13*interpolationRemainderConstant 2*coarseTrajectoryQ p.J p.L2/h)*τ+1≤
      1+624*interpolationRemainderConstant 2*(p.constants.C0+1)^4 := by
  have hC2 : 0 ≤ interpolationRemainderConstant 2 := by linarith [one_le_interpolationRemainderConstant_two]
  have hQ : 0≤coarseTrajectoryQ p.J p.L2 := by unfold coarseTrajectoryQ; have := p.L2_pos; positivity
  have hcoef : 0≤lebesgueLog (p.J-1)*(13*interpolationRemainderConstant 2*coarseTrajectoryQ p.J p.L2/h) := by
    have := lebesgueLog_nonneg (p.J-1); positivity
  have ht : lebesgueLog (p.J-1)*(13*interpolationRemainderConstant 2*coarseTrajectoryQ p.J p.L2/h)*τ≤
      624*interpolationRemainderConstant 2*(p.constants.C0+1)^4 := by
    calc
      _ ≤ lebesgueLog (p.J-1)*(13*interpolationRemainderConstant 2*coarseTrajectoryQ p.J p.L2/h)*h :=
        mul_le_mul_of_nonneg_left hτ hcoef
      _ = lebesgueLog (p.J-1)*(13*interpolationRemainderConstant 2*coarseTrajectoryQ p.J p.L2) := by field_simp
      _ ≤ _ := p.coarseCandidateDensity_trace_budget hpow
  linarith

section Carrier
variable {c : Constants} {data : ProblemData} {H : Type*}
variable (p : ExactSchedule c data) (Cstar : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (s h : ℝ) (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin p.common.J → HullIndex p.common.J → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (hcal : CoarseTrajectoryCalibration c Cstar) (hC : 32≤Cstar)
variable (hlo : p.hF≤h) (hhi : h≤p.hC)
include hprior hcal hC hlo hhi

/-- Fixed-source-constant domination on a genuinely measurable retained-start carrier. -/
theorem exactCoarseCandidate_pushforward_carrier (m : ℕ) (hm : m≤p.common.J)
    (k : Fin p.common.J) (hk : k.val≤m) (u : ℝ) (hu : u∈Set.Icc s (s+h))
    {S : Set (EuclideanSpace ℝ (Fin data.d))} (hS : MeasurableSet S)
    (hgood : S⊆z '' {w | ExactCoarseTrajectoryGoodPrefix p Cstar prior s h z g0 g1 gs m w})
    (μ : Measure (EuclideanSpace ℝ (Fin data.d))) (hμ : μ≤Channel.outputLaw prior s) :
    (μ.restrict S).map (canonicalCoarsePicard prior p.common.two_le_J s h (k.val+1) u)≤
      ENNReal.ofReal (Real.exp (1+624*interpolationRemainderConstant 2*(c.C0+1)^4)) •
        Channel.outputLaw prior u := by
  obtain ⟨hp,h3,heps,hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hcal hC hlo hhi
  refine (coarseCandidate_pushforward_carrier prior hprior p.common.two_le_J s h Cstar _ _ _ _
    z g0 g1 gs hp h3 hC heps hepsL m hm k hk u hu hS hgood μ hμ).trans ?_
  apply Measure.le_iff.2
  intro B hB
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (exactCoarseCandidate_exponent_le p.common hcal.2.1 hp.step_pos (by linarith [hu.2])))) bot_le
end Carrier

section Concrete
variable {c : Constants} {data : ProblemData}
variable (p : ExactSchedule c data) (Cstar : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (s h : ℝ)
variable (g0 g1 : EuclideanSpace ℝ (Fin data.d) → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : EuclideanSpace ℝ (Fin data.d) → Fin p.common.J → HullIndex p.common.J → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (h0 : Measurable g0) (h1 : Measurable g1) (hgs : Measurable gs)
variable (hcal : CoarseTrajectoryCalibration c Cstar) (hC : 32≤Cstar)
variable (hlo : p.hF≤h) (hhi : h≤p.hC)
variable (A : Set (EuclideanSpace ℝ (Fin data.d))) (hA : MeasurableSet A)
variable (μ : Measure (EuclideanSpace ℝ (Fin data.d))) (hμ : μ≤Channel.outputLaw prior s)
include hprior h0 h1 hgs hcal hC hlo hhi hA hμ

/-- The original measurable retained event gives fixed-source domination without normalization. -/
theorem exactCoarseCandidate_kept_image_le (m : ℕ) (hm : m≤p.common.J)
    (k : Fin p.common.J) (hk : k.val≤m) (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    (μ.restrict (coarseTrajectoryKeep prior p.common.two_le_J s h Cstar (1/p.common.L2^2)
      (p.tolerance h) p.common.L2 (16*p.common.d1) id g0 g1 gs m A)).map
      (canonicalCoarsePicard prior p.common.two_le_J s h (k.val+1) u)≤
      ENNReal.ofReal (Real.exp (1+624*interpolationRemainderConstant 2*(c.C0+1)^4)) •
        Channel.outputLaw prior u := by
  apply exactCoarseCandidate_pushforward_carrier p Cstar prior hprior s h id g0 g1 gs
    hcal hC hlo hhi m hm k hk u hu
    (measurableSet_coarseTrajectoryKeep prior p.common.two_le_J s h Cstar (1/p.common.L2^2)
      (p.tolerance h) p.common.L2 (16*p.common.d1) id g0 g1 gs m A measurable_id h0 h1 hgs hA) ?_ μ hμ
  intro x hx
  exact ⟨x,hx.2,rfl⟩

/-- The same law bound retains the full original record and its unnormalized mass. -/
theorem exactCoarseCandidate_record_image_le (m : ℕ) (hm : m≤p.common.J)
    (k : Fin p.common.J) (hk : k.val≤m) (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    (coarseTrajectoryLaw prior p.common.two_le_J s h Cstar (1/p.common.L2^2)
      (p.tolerance h) p.common.L2 (16*p.common.d1) id g0 g1 gs m A μ).map
      (fun r => canonicalCoarsePicard prior p.common.two_le_J s h (k.val+1) u r.1)≤
      ENNReal.ofReal (Real.exp (1+624*interpolationRemainderConstant 2*(c.C0+1)^4)) •
        Channel.outputLaw prior u := by
  have hp := measurable_canonicalCoarsePicard prior p.common.two_le_J s h
    (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) (k.val+1) u
  change (coarseTrajectoryLaw prior p.common.two_le_J s h Cstar (1/p.common.L2^2)
    (p.tolerance h) p.common.L2 (16*p.common.d1) id g0 g1 gs m A μ).map
    ((canonicalCoarsePicard prior p.common.two_le_J s h (k.val+1) u) ∘ Prod.fst)≤_
  rw [← Measure.map_map hp (measurable_fst : Measurable
    (Prod.fst : CoarseEulerRecord (EuclideanSpace ℝ (Fin data.d)) p.common.J (Fin data.d) → EuclideanSpace ℝ (Fin data.d))),
    coarseTrajectoryLaw_recover prior p.common.two_le_J s h Cstar (1/p.common.L2^2)
      (p.tolerance h) p.common.L2 (16*p.common.d1) id g0 g1 gs m A measurable_id h0 h1 hgs μ]
  exact exactCoarseCandidate_kept_image_le p Cstar prior hprior s h g0 g1 gs h0 h1 hgs hcal hC hlo hhi
    A hA μ hμ m hm k hk u hu

/-- Original physical current-row queries are dominated before their own tests, for m≥1. -/
theorem exactCoarseCandidate_record_raw_image_le (m : ℕ) (hm0 : 1≤m) (hm : m<p.common.J)
    (i j : Fin p.common.J) :
    (coarseTrajectoryLaw prior p.common.two_le_J s h Cstar (1/p.common.L2^2)
      (p.tolerance h) p.common.L2 (16*p.common.d1) id g0 g1 gs m A μ).map
      (fun r => (coarsePicardRawEvent m i j r).1.point)≤
      ENNReal.ofReal (Real.exp (1+624*interpolationRemainderConstant 2*(c.C0+1)^4)) •
        Channel.outputLaw prior (coarseNode p.common.two_le_J s h i j) := by
  rw [coarseTrajectoryLaw_point_map prior p.common.two_le_J s h Cstar (1/p.common.L2^2)
    (p.tolerance h) p.common.L2 (16*p.common.d1) id g0 g1 gs m A measurable_id h0 h1 hgs μ hA
    (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) hm i j,Measure.map_id]
  have hh := p.hF_pos.trans_le hlo
  have hu : coarseNode p.common.two_le_J s h i j∈Set.Icc s (s+h) :=
    directCoarseNode_mem p.common.two_le_J s hh (i,j)
  let k : Fin p.common.J := ⟨m-1,by omega⟩
  have hb := exactCoarseCandidate_kept_image_le p Cstar prior hprior s h g0 g1 gs h0 h1 hgs hcal hC hlo hhi
    A hA μ hμ m hm.le k (Nat.sub_le _ _) (coarseNode p.common.two_le_J s h i j) hu
  simpa only [k,Nat.sub_add_cancel hm0] using hb
end Concrete
end SqrtDiffusion.Algorithm.Execution
