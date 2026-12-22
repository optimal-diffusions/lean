import SqrtDiffusion.CurrentMatching.DDPM.GaussianPathLaw

/-! Brownian paths retain their law under translation of the time origin. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {a b : ℝ}

def translationNode (_hab : a≤b) (t : Icc a b) : Icc (0:ℝ) (b-a):=
  ⟨t-a,sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 a⟩

theorem continuous_translationNode (hab : a≤b) : Continuous (translationNode hab) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.sub continuous_const

def translationPath (hab : a≤b) (w : VectorPath 0 (b-a) ι) : VectorPath a b ι:=
  ⟨fun t => w (translationNode hab t),w.continuous.comp (continuous_translationNode hab)⟩

theorem measurable_translationPath (hab : a≤b) : Measurable (translationPath (ι:=ι) hab) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ContinuousMap.measurable_eval _

theorem translationPath_law (hab : a≤b) :
    (vectorPathLaw (sub_nonneg.mpr hab) ι).map (translationPath hab)=vectorPathLaw hab ι := by
  classical
  apply map_eq_vectorPathLaw_of_gaussian hab _ (translationPath hab) (measurable_translationPath hab)
  · intro N times coords
    exact spatialValues_hasGaussianLaw (sub_nonneg.mpr hab) (fun k => translationNode hab (times k)) coords
  · intro t i
    exact spatial_eval_mean (sub_nonneg.mpr hab) (translationNode hab t) i
  · intro s t i j
    simpa only [translationPath,ContinuousMap.coe_mk,translationNode,sub_zero] using
      spatial_eval_covariance (sub_nonneg.mpr hab) (translationNode hab s) (translationNode hab t) i j

end SqrtDiffusion.CurrentMatching.DDPM
