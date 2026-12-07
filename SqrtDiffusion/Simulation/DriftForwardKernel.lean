import SqrtDiffusion.Simulation.DriftForwardTime

/-! # The actual open-time forward kernel of the bounded Borel field

Only source times strictly between zero and the target time are used. Global
field measurability is an intermediate helper discharged by exact zero extension.
-/
noncomputable section
namespace SqrtDiffusion.Simulation
open MeasureTheory Set
attribute [local instance] Classical.propDecidable

/-- The original positive-forward-sign kernel, zero at both singular time endpoints. -/
def driftForwardKernel (d : ℕ) (f : DriftFunction d) (t u : ℝ)
    (z y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if u ∈ Ioo (0:ℝ) t then heatForwardFactor d (t-u) (f u z) z y else 0

/-- Technical global form of joint measurability; the source adapter below removes this premise. -/
theorem measurable_driftForwardKernel_global {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) (f : DriftFunction d) (hf : Measurable (Function.uncurry f))
    {t u : Ω → ℝ} {z y : Ω → EuclideanSpace ℝ (Fin d)}
    (ht : Measurable t) (hu : Measurable u) (hz : Measurable z) (hy : Measurable y) :
    Measurable (fun ω => driftForwardKernel d f (t ω) (u ω) (z ω) (y ω)) := by
  apply (measurable_heatForwardFactor d (ht.sub hu) (hf.comp (hu.prodMk hz)) hz hy).ite
    ((measurableSet_lt measurable_const hu).inter (measurableSet_lt hu ht)) measurable_const

/-- Every nonzero kernel evaluation lies in the original interval; the total formula is unchanged. -/
theorem driftForwardKernel_zeroExtension (d : ℕ) (f : DriftFunction d) (H : ℝ)
    {t : ℝ} (ht : t ≤ H) (u : ℝ) (z y : EuclideanSpace ℝ (Fin d)) :
    driftForwardKernel d (driftZeroExtension d f H) t u z y = driftForwardKernel d f t u z y := by
  by_cases hu : u ∈ Ioo (0:ℝ) t
  · simp only [driftForwardKernel,ite_eq_left hu]
    rw [driftZeroExtension_eq f ⟨hu.1.le,hu.2.le.trans ht⟩]
  · simp only [driftForwardKernel,ite_eq_right hu]

/-- Genuine joint target-time/source-time/space measurability from only the source Borel field. -/
theorem measurable_driftForwardKernel_restricted (d : ℕ) (f : DriftFunction d) (H : ℝ)
    (hf : Measurable (fun q : Icc (0:ℝ) H × EuclideanSpace ℝ (Fin d) => f q.1.val q.2)) :
    Measurable (fun q : Icc (0:ℝ) H × (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =>
      driftForwardKernel d f q.1.val q.2.1 q.2.2.1 q.2.2.2) := by
  have hm : Measurable (fun q : Icc (0:ℝ) H × (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =>
      driftForwardKernel d (driftZeroExtension d f H) q.1.val q.2.1 q.2.2.1 q.2.2.2) :=
    measurable_driftForwardKernel_global d (driftZeroExtension d f H)
    (measurable_driftZeroExtension d f H hf)
    (measurable_subtype_coe.comp measurable_fst) measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd
  convert hm using 1
  funext q
  exact (driftForwardKernel_zeroExtension d f H q.1.property.2 q.2.1 q.2.2.1 q.2.2.2).symm

/-- Actual kernel sections have the uniform dimension-free L1 bound, including zero/outside gaps. -/
theorem integrable_driftForwardKernel_bound (d : ℕ) (f : DriftFunction d)
    {H t β : ℝ} (ht : t ≤ H)
    (hf_bound : ∀ u ∈ Icc (0:ℝ) H, ∀ z : EuclideanSpace ℝ (Fin d), ‖f u z‖ ≤ β)
    (u : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (driftForwardKernel d f t u z) volume ∧
      (∫ y, |driftForwardKernel d f t u z y|) ≤ β*forwardHeatTimeWeight t u := by
  by_cases hu : u ∈ Ioo (0:ℝ) t
  · have hi := integrable_heatForwardFactor_bound d (sub_pos.mpr hu.2) (f u z) z
    have hb := hf_bound u ⟨hu.1.le,hu.2.le.trans ht⟩ z
    have he : driftForwardKernel d f t u z = heatForwardFactor d (t-u) (f u z) z :=
      funext (fun y => by simp only [driftForwardKernel,ite_eq_left hu])
    rw [he]
    simp only [forwardHeatTimeWeight,indicator_of_mem hu]
    refine ⟨hi.1,?_⟩
    exact hi.2.trans (by simpa only [div_eq_mul_inv] using
      div_le_div_of_nonneg_right hb (Real.sqrt_nonneg (2*(t-u))))
  · have he : driftForwardKernel d f t u z = 0 := funext (fun y => ite_eq_right hu)
    rw [he]
    simp only [forwardHeatTimeWeight,indicator_of_notMem hu,Pi.zero_apply,abs_zero,integral_zero,
      mul_zero,le_refl,and_true]
    exact integrable_zero _ _ _

end SqrtDiffusion.Simulation
