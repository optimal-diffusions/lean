import SqrtDiffusion.November.FrozenOccupationSpeedDirection

open MeasureTheory Real Set Filter
open SqrtDiffusion.Channel
open scoped InnerProductSpace Topology ContDiff
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem partial_covariance_continuous (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (h₂ : MemLp id 2 π₀) :
    Continuous (fun p : ℝ × E ↦ fderiv ℝ (posteriorCovariance π₀ p.1) p.2) := by
  let C := fun p : ℝ × E ↦ posteriorCovariance π₀ p.1 p.2
  have hc := occupation_contDiff_covariance π₀ h₂
  have eq (p : ℝ × E) : fderiv ℝ (posteriorCovariance π₀ p.1) p.2=
      (fderiv ℝ C p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have hh : HasFDerivAt C (fderiv ℝ C p) (p.1,p.2) := ((hc.differentiable (by simp)) p).hasFDerivAt
    exact (hh.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  simp_rw [eq]
  exact (hc.continuous_fderiv (by simp)).clm_comp continuous_const

private theorem speed_direction_bound (π₀ : Measure E) [IsProbabilityMeasure π₀] (u : ℝ) (z v : E) :
    let e := EuclideanSpace.basisFun ι ℝ
    ‖occupationSpeedDirection π₀ u z v‖≤∑ i, ‖fderiv ℝ (posteriorCovariance π₀ u) z v (e i)‖ := by
  intro e
  let C := posteriorCovariance π₀ u z
  let A := fderiv ℝ (posteriorCovariance π₀ u) z v
  let g := sqrt (covarianceEnergy π₀ u z)
  change ‖(∑ i, ⟪C (e i),A (e i)⟫_ℝ)/g‖≤_
  by_cases hg : g=0
  · simp [hg,Finset.sum_nonneg]
  rw [norm_div,Real.norm_of_nonneg (sqrt_nonneg _)]
  apply (div_le_iff₀ (lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hg))).mpr
  rw [Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  have hi : ‖C (e i)‖≤g := by
    rw [←sqrt_sq (norm_nonneg (C (e i)))]
    apply sqrt_le_sqrt
    rw [covarianceEnergy_eq_sum_norm_sq]
    exact Finset.single_le_sum (f := fun j ↦ ‖C (e j)‖^2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans_eq (mul_comm _ _))

private theorem compact_parameter_integral {U : Type*} [TopologicalSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U] (T : Measure U) [IsFiniteMeasure T]
    (f : U → ℝ → ℝ) (d : ℝ → U → ℝ) (c : Continuous f.uncurry)
    (fd : ∀ u k, HasDerivAt (f u) (d k u) k)
    (size : U × ℝ → ℝ) (cs : Continuous size) (bs : ∀ u k, ‖d k u‖≤size (u,k)) :
    Integrable (d 0) T ∧ HasDerivAt (fun k ↦ ∫ u, f u k ∂T) (∫ u, d 0 u ∂T) 0 := by
  let K := Icc (-1:ℝ) 1
  have compact : IsCompact ((univ : Set U) ×ˢ K) := isCompact_univ.prod isCompact_Icc
  obtain ⟨B,bound⟩ := compact.exists_bound_of_continuousOn cs.continuousOn
  have db (u : U) (k : ℝ) (hk : k ∈ K) : ‖d k u‖≤B :=
    (bs u k).trans ((le_abs_self (size (u,k))).trans (bound (u,k) ⟨mem_univ _,hk⟩))
  have cf (k : ℝ) : Continuous (fun u ↦ f u k) := c.comp (continuous_id.prodMk (continuous_const (y := k)))
  have md : Measurable (d 0) := by
    have eq : d 0=fun u ↦ deriv (f u) 0 := funext fun u ↦ (fd u 0).deriv.symm
    rw [eq]
    exact (measurable_deriv_with_param (f := f) c).comp (measurable_id.prodMk (measurable_const (a := (0:ℝ))))
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := T) (F := fun k u ↦ f u k) (F' := d)
    (s := K) (bound := fun _ ↦ B) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun k ↦ (cf k).aestronglyMeasurable) ((cf 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    md.aestronglyMeasurable (ae_of_all _ db) (integrable_const B)
  exact ae_of_all _ fun u k _ ↦ fd u k

set_option maxHeartbeats 800000 in
/-- Differentiate the physical occupation integral in a fixed spatial direction
once a frozen flow and its spatial Jacobian are supplied. Compactness supplies
the integrable derivative majorant, even where the covariance vanishes. -/
theorem frozen_occupation_clock_direction (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    {a t : ℝ} (T : Measure (Icc a t)) [IsFiniteMeasure T]
    (Y : Icc a t → E → E) (J : Icc a t → E → E →L[ℝ] E)
    (cY : Continuous Y.uncurry) (cJ : Continuous J.uncurry)
    (dY : ∀ u x, HasFDerivAt (Y u) (J u x) x) (z v : E) :
    let S := fun x ↦ ∫ u, sqrt (covarianceEnergy π₀ u (Y u x)) ∂T
    let A := fun u : Icc a t ↦ occupationSpeedDirection π₀ u (Y u z) (J u z v)
    Integrable A T ∧ HasLineDerivAt ℝ S (∫ u, A u ∂T) z v := by
  intro S A
  let e := EuclideanSpace.basisFun ι ℝ
  let x := fun k : ℝ ↦ z+k • v
  let f := fun (u : Icc a t) k ↦ sqrt (covarianceEnergy π₀ u (Y u (x k)))
  let d := fun k (u : Icc a t) ↦ occupationSpeedDirection π₀ u (Y u (x k)) (J u (x k) v)
  let idx := fun p : Icc a t × ℝ ↦ (p.1,x p.2)
  have ci : Continuous idx := continuous_fst.prodMk (continuous_const.add (continuous_snd.smul continuous_const))
  have zz : Continuous (fun p : Icc a t × ℝ ↦ (p.1.val,Y p.1 (x p.2))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (cY.comp ci)
  have cf : Continuous f.uncurry := by
    change Continuous ((fun p : ℝ × E ↦ sqrt (covarianceEnergy π₀ p.1 p.2)) ∘ (fun p : Icc a t × ℝ ↦ (p.1.val,Y p.1 (x p.2))))
    exact (occupation_continuous_F π₀ h₂).comp zz
  have dx (k : ℝ) : HasDerivAt x v k := by
    change HasDerivAt (fun r : ℝ ↦ z+r • v) v k
    apply HasDerivAt.const_add
    simpa only [one_smul] using (hasDerivAt_id' k).smul_const v
  have df (u : Icc a t) (k : ℝ) : HasDerivAt (f u) (d k u) k :=
    occupation_speed_curve_derivative π₀ h₂ u.val (fun r ↦ Y u (x r)) (J u (x k) v) k ((dY u (x k)).comp_hasDerivAt k (dx k))
  let size := fun p : Icc a t × ℝ ↦ ∑ i, ‖fderiv ℝ (posteriorCovariance π₀ p.1.val) (Y p.1 (x p.2)) (J p.1 (x p.2) v) (e i)‖
  have cs : Continuous size := by
    apply continuous_finsetSum
    intro i _
    exact ((((partial_covariance_continuous π₀ h₂).comp zz).clm_apply ((cJ.comp ci).clm_apply continuous_const)).clm_apply continuous_const).norm
  obtain ⟨id0,h⟩ := compact_parameter_integral T f d cf df size cs (fun u k ↦
    speed_direction_bound π₀ u.val (Y u (x k)) (J u (x k) v))
  exact ⟨by simpa only [A,d,x,zero_smul,add_zero] using id0,
    by simpa only [HasLineDerivAt,S,A,f,d,x,zero_smul,add_zero] using h⟩

end SqrtDiffusion.November
