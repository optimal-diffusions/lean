import SqrtDiffusion.November.PersistenceAbsoluteWindow

open MeasureTheory ProbabilityTheory Real Set Function
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November

private theorem overflow_point {y R α : ℝ} (hy : 0≤y) (hr : 0<R) (ha : 2≤α) :
    max (y-R) 0^2 ≤ R^2*(y/R)^α := by
  by_cases low : y≤R
  · rw [max_eq_right (sub_nonpos.mpr low)];simp;exact mul_nonneg (sq_nonneg _) (rpow_nonneg (div_nonneg hy hr.le) _)
  · have lt := lt_of_not_ge low
    rw [max_eq_left (sub_nonneg.mpr lt.le)]
    have order := rpow_le_rpow_of_exponent_le ((one_le_div hr).mpr lt.le) ha
    have s : (y/R)^(2:ℝ)=(y/R)^2 := by norm_cast
    rw [s] at order
    have eq : R^2*(y/R)^2=y^2 := by field_simp
    nlinarith only [mul_le_mul_of_nonneg_left order (sq_nonneg R),eq,mul_nonneg hr.le (sub_nonneg.mpr lt.le),sq_nonneg R]

/-- Tonelli/Fubini step for the physical Gaussian forcing. Every supplied
moment is at one deterministic time, with integrability explicit. -/
theorem persistence_reference_overflow {Ω : Type*} [MeasurableSpace Ω] (G : Measure Ω) [IsProbabilityMeasure G]
    {T R α m : ℝ} (ht : 0≤T) (hr : 0<R) (ha : 2≤α) (Y : ℝ → Ω → ℝ)
    (mY : Measurable (uncurry Y)) (nn : ∀ t w,0≤Y t w)
    (moment : ∀ t∈Ioc 0 T,Integrable (fun w => (Y t w/R)^α) G ∧ (∫ w,(Y t w/R)^α ∂G)≤m) :
    let A := fun w => ∫ t in (0:ℝ)..T,max (Y t w-R) 0^2
    Integrable A G ∧ (∫ w,A w ∂G)≤T*R^2*m := by
  intro A
  let ν := volume.restrict (Ioc (0:ℝ) T)
  let k := fun q : ℝ × Ω => max (Y q.1 q.2-R) 0^2
  have mk : Measurable k := ((mY.sub_const R).max measurable_const).pow_const 2
  have row (t) (inT : t∈Ioc 0 T) :
      Integrable (fun w => k (t,w)) G ∧ (∫ w,k (t,w) ∂G)≤R^2*m := by
    obtain ⟨im,bd⟩ := moment t inT
    have dom := im.const_mul (R^2)
    have ik : Integrable (fun w => k (t,w)) G := by
      apply dom.mono' ((mk.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      filter_upwards with w;change ‖max (Y t w-R) 0^2‖≤_;rw [Real.norm_of_nonneg (sq_nonneg _)];exact overflow_point (nn _ _) hr ha
    refine ⟨ik,?_⟩
    have est := integral_mono ik dom (fun w => overflow_point (nn t w) hr ha)
    rw [integral_const_mul] at est
    exact est.trans (mul_le_mul_of_nonneg_left bd (sq_nonneg R))
  have pos (t : ℝ) (w : Ω) : 0≤k (t,w) := sq_nonneg _
  have mrow : AEStronglyMeasurable (fun t => ∫ w,‖k (t,w)‖ ∂G) ν := mk.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have ae : ∀ᵐ t ∂ν,t∈Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have joint : Integrable k (ν.prod G) := by
    apply (integrable_prod_iff mk.aestronglyMeasurable).mpr
    refine ⟨ae.mono (fun t h => (row t h).1),?_⟩
    apply (integrable_const (R^2*m)).mono' mrow
    filter_upwards [ae] with t inT
    simp_rw [Real.norm_of_nonneg (pos t _)]
    rw [Real.norm_of_nonneg (integral_nonneg (pos t))]
    exact (row t inT).2
  have eq (w : Ω) : A w=∫ t,k (t,w) ∂ν := intervalIntegral.integral_of_le ht
  have iA : Integrable A G := joint.integral_prod_right.congr (ae_of_all _ (fun w => (eq w).symm))
  refine ⟨iA,?_⟩
  simp_rw [eq]
  rw [←integral_prod_symm k joint,integral_prod k joint]
  have est := integral_mono_ae joint.integral_prod_left (integrable_const (R^2*m)) (ae.mono (fun t h => (row t h).2))
  apply est.trans_eq
  simp [ν,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal ht];ring

theorem persistence_reference_normalize {Ω : Type*} [MeasurableSpace Ω] (G : Measure Ω) [IsProbabilityMeasure G]
    {R α : ℝ} (hr : 0<R) (Y : Ω → ℝ) (nn : ∀ w,0≤Y w)
    (im : Integrable (fun w => Y w^α) G) (bd : (∫ w,Y w^α ∂G)≤(R/16)^α) :
    Integrable (fun w => (Y w/R)^α) G ∧ (∫ w,(Y w/R)^α ∂G)≤(1/16:ℝ)^α := by
  simp_rw [Real.div_rpow (nn _) hr.le]
  refine ⟨im.div_const _,?_⟩
  rw [integral_div]
  have pos := rpow_pos_of_pos hr α
  rw [div_le_iff₀ pos,Real.div_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤16),one_rpow]
  rw [Real.div_rpow hr.le (by norm_num : (0:ℝ)≤16)] at bd
  simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using bd

end SqrtDiffusion.November
