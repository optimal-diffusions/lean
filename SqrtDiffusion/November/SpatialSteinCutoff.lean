import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Set Metric
open scoped Topology NNReal

noncomputable section
namespace SqrtDiffusion.November
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth spatial cutoffs from a fixed bump, dilated by the radii n+1. -/
theorem spatial_cutoffs :
    ∃ (χ : ℕ → E → ℝ) (K : ℝ), 0 ≤ K ∧
      (∀ n, ContDiff ℝ 1 (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
      (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∀ x, Tendsto (fun n ↦ χ n x) atTop (𝓝 1)) ∧
      (∀ n x v, ‖fderiv ℝ (χ n) x v‖ ≤ (1/((n:ℝ)+1))*(K*‖v‖)) := by
  let B : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
  let a (n : ℕ) := 1/((n:ℝ)+1)
  let χ (n : ℕ) (x : E) := B (a n • x)
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport B.hasCompactSupport
    (B.contDiff : ContDiff ℝ 1 _) one_ne_zero
  refine ⟨χ,K,K.coe_nonneg,?_,?_,?_,?_,?_⟩
  · intro n
    exact B.contDiff.comp (contDiff_const.smul contDiff_id)
  · intro n
    exact B.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (a n) (by dsimp [a]; positivity))
  · intro n x; exact ⟨B.nonneg,B.le_one⟩
  · intro x
    have h : Tendsto (fun n ↦ a n • x) atTop (𝓝 ((0:ℝ) • x)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.smul tendsto_const_nhds
    have H := B.continuous.continuousAt.tendsto.comp h
    simpa [χ,Function.comp_def,B.one_of_mem_closedBall (show (0:E) ∈ closedBall 0 B.rIn by simp [B.rIn_pos.le])] using H
  · intro n x v
    let L : E →L[ℝ] E := a n • ContinuousLinearMap.id ℝ E
    have eq : fderiv ℝ (χ n) x v = fderiv ℝ B (a n • x) (a n • v) := by
      exact congrArg (fun l : E →L[ℝ] ℝ ↦ l v)
        (((B.contDiff.differentiable (n := 1) one_ne_zero).differentiableAt.hasFDerivAt.comp x
          L.hasFDerivAt).fderiv)
    rw [eq,map_smul,norm_smul,Real.norm_of_nonneg (show 0 ≤ a n by dsimp [a]; positivity)]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [a]; positivity)
    exact ((fderiv ℝ B (a n • x)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _))

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- One compactly supported spatial integration by parts. The path weight
may be merely Lipschitz; its directional derivative is used almost everywhere. -/
theorem compact_stein_coordinate (χ W Z : E → ℝ) (v : E) {L : ℝ≥0}
    (hχ : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ)
    (hW : LipschitzWith L W) (hZ : ContDiff ℝ 1 Z) :
    Integrable (fun x ↦ χ x*(lineDeriv ℝ W x v*Z x + W x*fderiv ℝ Z x v)) μ ∧
    (∫ x, χ x*(lineDeriv ℝ W x v*Z x + W x*fderiv ℝ Z x v) ∂μ) =
      -(∫ x, fderiv ℝ χ x v*(W x*Z x) ∂μ) := by
  let g := fun x ↦ χ x*Z x
  have cg : ContDiff ℝ 1 g := hχ.mul hZ
  have sg : HasCompactSupport g := hs.mul_right
  obtain ⟨C,hg⟩ := cg.lipschitzWith_of_hasCompactSupport sg one_ne_zero
  have h := hW.integral_lineDeriv_mul_eq (μ := μ) hg sg v
  have cd (f : E → ℝ) (hf : ContDiff ℝ 1 f) :
      Continuous (fun x ↦ fderiv ℝ f x v) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ic : Integrable (fun x ↦ fderiv ℝ χ x v*(W x*Z x)) μ :=
    ((cd χ hχ).mul (hW.continuous.mul hZ.continuous)).integrable_of_hasCompactSupport
      ((hs.fderiv_apply ℝ v).mul_right)
  have iz : Integrable (fun x ↦ χ x*(W x*fderiv ℝ Z x v)) μ :=
    (hχ.continuous.mul (hW.continuous.mul (cd Z hZ))).integrable_of_hasCompactSupport hs.mul_right
  have iw : Integrable (fun x ↦ lineDeriv ℝ W x v*g x) μ := by
    exact (hg.continuous.integrable_of_hasCompactSupport (μ := μ) sg).mul_of_top_right (hW.memLp_lineDeriv v)
  have d x : lineDeriv ℝ g x (-v)*W x =
      -(χ x*(W x*fderiv ℝ Z x v)+fderiv ℝ χ x v*(W x*Z x)) := by
    rw [(cg.differentiable one_ne_zero).differentiableAt.lineDeriv_eq_fderiv]
    dsimp [g]
    rw [fderiv_fun_mul (hχ.differentiable one_ne_zero x) (hZ.differentiable one_ne_zero x)]
    change (χ x*fderiv ℝ Z x (-v)+Z x*fderiv ℝ χ x (-v))*W x = _
    simp only [map_neg]
    ring
  simp_rw [d] at h
  rw [integral_neg,integral_add iz ic] at h
  have split x : χ x*(lineDeriv ℝ W x v*Z x+W x*fderiv ℝ Z x v) =
      lineDeriv ℝ W x v*g x+χ x*(W x*fderiv ℝ Z x v) := by dsimp [g]; ring
  simp_rw [split]
  refine ⟨iw.add iz,?_⟩
  rw [integral_add iw iz]; linarith

omit [Measure.IsAddHaarMeasure μ] in
/-- Remove spatial cutoffs after latent averaging. The remaining boundary
estimate uses only global integrability of the averaged flux coordinates. -/
theorem spatial_cutoff_limit {ι : Type*} [Fintype ι] (v : ι → E) (B : ι → E → ℝ)
    (bulk : E → ℝ) (ibulk : Integrable bulk μ) (flux : ∀ i, Integrable (B i) μ)
    (localized : ∀ χ : E → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ →
      (∫ x, χ x*bulk x ∂μ) = -∑ i, ∫ x, fderiv ℝ χ x (v i)*B i x ∂μ) :
    ∫ x, bulk x ∂μ = 0 := by
  classical
  obtain ⟨χ,K,hK,hχ,hs,hbd,hlim,hder⟩ := spatial_cutoffs (E := E)
  let bound i := (K*‖v i‖)*(∫ x, ‖B i x‖ ∂μ)
  let cost n i := ∫ x, fderiv ℝ (χ n) x (v i)*(B i x) ∂μ
  have bound_i n i : ‖cost n i‖ ≤ (1/((n:ℝ)+1))*bound i := by
    have hi := ((flux i).norm).const_mul ((1/((n:ℝ)+1))*(K*‖v i‖))
    apply (norm_integral_le_of_norm_le hi (ae_of_all _ (fun x ↦ ?_))).trans_eq
    · rw [integral_const_mul]; dsimp [bound]; ring
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hder n x (v i)) (norm_nonneg _)
  have ct i : Tendsto (fun n ↦ cost n i) atTop (𝓝 0) :=
    squeeze_zero_norm' (Filter.Eventually.of_forall (fun n ↦ bound_i n i))
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (bound i))
  have left := tendsto_integral_of_dominated_convergence (F := fun n x ↦ χ n x*bulk x) (f := bulk) (μ := μ) (fun x ↦ ‖bulk x‖)
    (fun n ↦ (hχ n).continuous.aestronglyMeasurable.mul ibulk.aestronglyMeasurable)
    ibulk.norm (fun n ↦ ae_of_all _ fun x ↦ by
      rw [norm_mul,Real.norm_of_nonneg (hbd n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hbd n x).2)
    (ae_of_all _ (fun x ↦ by simpa using (hlim x).mul_const (bulk x)))
  have eq n : (∫ x, χ n x*bulk x ∂μ) = -∑ i, cost n i := localized _ (hχ n) (hs n)
  simp_rw [eq] at left
  exact tendsto_nhds_unique left (by simpa using (tendsto_finsetSum _ (fun i _ ↦ ct i)).neg)

/-- Spatial cutoff passage for a finite flux. Only the sum of the bulk
derivatives needs to be integrable globally. The boundary cost per
coordinate is at most K ‖vᵢ‖/(n+1) times its absolute weighted flux. -/
theorem spatial_stein_divergence {ι : Type*} [Fintype ι] (v : ι → E)
    (W : E → ℝ) (Z : ι → E → ℝ) {L : ℝ≥0} (hW : LipschitzWith L W)
    (hZ : ∀ i, ContDiff ℝ 1 (Z i)) (flux : ∀ i, Integrable (fun x ↦ W x*Z i x) μ)
    (bulk : E → ℝ) (ibulk : Integrable bulk μ)
    (hid : ∀ᵐ x ∂μ, bulk x = ∑ i, (lineDeriv ℝ W x (v i)*Z i x+
      W x*fderiv ℝ (Z i) x (v i))) : ∫ x, bulk x ∂μ = 0 := by
  classical
  apply spatial_cutoff_limit μ v (fun i x ↦ W x*Z i x) bulk ibulk flux
  intro χ hχ hs
  let row i x := χ x*(lineDeriv ℝ W x (v i)*Z i x+W x*fderiv ℝ (Z i) x (v i))
  have h i := compact_stein_coordinate μ χ W (Z i) (v i) hχ hs hW (hZ i)
  calc
    _ = ∫ x, ∑ i, row i x ∂μ := integral_congr_ae (hid.mono (fun x hx ↦ by
      rw [hx,Finset.mul_sum]))
    _ = ∑ i, ∫ x, row i x ∂μ := integral_finsetSum _ (fun i _ ↦ (h i).1)
    _ = -∑ i, (∫ x, fderiv ℝ χ x (v i)*(W x*Z i x) ∂μ) := by
      simp_rw [(show ∀ i, (∫ x, row i x ∂μ) = -(∫ x, fderiv ℝ χ x (v i)*(W x*Z i x) ∂μ) from fun i ↦ (h i).2)]
      rw [Finset.sum_neg_distrib]

end SqrtDiffusion.November
