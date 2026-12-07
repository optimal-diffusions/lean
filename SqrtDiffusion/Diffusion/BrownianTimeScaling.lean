import SqrtDiffusion.Diffusion.BrownianUnitMoments
import SqrtDiffusion.Diffusion.ContinuousPathLawExt

/-! # The actual Brownian path law on a fixed finite real-time interval -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory WithLp Set

abbrev ScalarPath (a b : ℝ) := ForcingPath a b ℝ

def normalizeTime {a b : ℝ} (hab : a ≤ b) (t : Icc a b) : Icc (0:ℝ) 1 :=
  ⟨(t.val-a)/(b-a),by
    by_cases h : a=b
    · have ht : t.val=a := by linarith [t.property.1,t.property.2]
      simp [h,ht]
    · have hp : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne hab h)
      constructor
      · exact div_nonneg (sub_nonneg.mpr t.property.1) hp.le
      · exact (div_le_one₀ hp).mpr (sub_le_sub_right t.property.2 a)⟩

theorem continuous_normalizeTime {a b : ℝ} (hab : a ≤ b) : Continuous (normalizeTime hab) := by
  apply Continuous.subtype_mk
  fun_prop

def timeScaledPath {a b : ℝ} (hab : a ≤ b) (w : UnitPath) : ScalarPath a b :=
  ⟨fun t => Real.sqrt (b-a)*w (normalizeTime hab t),by
    exact continuous_const.mul (w.continuous.comp (continuous_normalizeTime hab))⟩

theorem timeScaledPath_apply {a b : ℝ} (hab : a ≤ b) (w : UnitPath) (t : Icc a b) :
    timeScaledPath hab w t = Real.sqrt (b-a)*w (normalizeTime hab t) := rfl

theorem measurable_timeScaledPath {a b : ℝ} (hab : a ≤ b) : Measurable (timeScaledPath hab) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_const.mul (ContinuousMap.measurable_eval (normalizeTime hab t))

def scalarPathLaw {a b : ℝ} (hab : a ≤ b) : Measure (ScalarPath a b) :=
  unitPathLaw.map (timeScaledPath hab)

instance {a b : ℝ} (hab : a ≤ b) : IsProbabilityMeasure (scalarPathLaw hab) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_timeScaledPath hab).aemeasurable).mpr inferInstance

theorem timeScaledPath_singleton (a : ℝ) (w : UnitPath) : timeScaledPath (le_refl a) w = 0 := by
  ext t
  simp [timeScaledPath]

theorem scalarPathLaw_singleton (a : ℝ) : scalarPathLaw (le_refl a) = Measure.dirac 0 := by
  have h : timeScaledPath (le_refl a) = (fun _ : UnitPath => 0) :=
    funext (timeScaledPath_singleton a)
  rw [scalarPathLaw,h]
  simp

theorem timeScaled_covariance {a b : ℝ} (hab : a ≤ b) (s t : Icc a b) :
    Real.sqrt (b-a)^2 * min (normalizeTime hab s).val (normalizeTime hab t).val =
      min (s.val-a) (t.val-a) := by
  rw [Real.sq_sqrt (sub_nonneg.mpr hab)]
  by_cases h : a=b
  · have hs : s.val=a := by linarith [s.property.1,s.property.2]
    have ht : t.val=a := by linarith [t.property.1,t.property.2]
    simp [h,hs,ht]
  · have hp : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne hab h)
    change (b-a)*min ((s.val-a)/(b-a)) ((t.val-a)/(b-a)) = _
    rw [min_div_div_right hp.le]
    field_simp

theorem scalarPathLaw_initial {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ w ∂scalarPathLaw hab, w ⟨a,le_rfl,hab⟩ = 0 := by
  apply (ae_map_iff (measurable_timeScaledPath hab).aemeasurable
    ((isClosed_eq (continuous_eval_const _) continuous_const).measurableSet)).mpr
  filter_upwards [unitPathLaw_initial] with w hw
  have ht : normalizeTime hab ⟨a,le_rfl,hab⟩ = ⟨0,by norm_num⟩ := by
    apply Subtype.ext
    simp [normalizeTime]
  simp only [timeScaledPath_apply,ht,hw,mul_zero]

end SqrtDiffusion.Diffusion.Brownian
