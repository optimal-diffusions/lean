import DiffusionLower.CurrentManuscript.OUFiniteEntropy
import SqrtDiffusion.Diffusion.ReversePathHistory

/-! The literal absolute-time canonical path laws in the OU entropy justification. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.NovemberGridPadding.SinglePath
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 750000

def occupationAbsoluteClock (a T : ℝ) : C(Icc a (a+T),Icc (0:ℝ) T) where
  toFun t := ⟨t-a,by linarith [t.2.1],by linarith [t.2.2]⟩
  continuous_toFun := (continuous_subtype_val.sub continuous_const).subtype_mk _

def occupationAbsolutePath (a T : ℝ) (w : VectorPath 0 T ι) : VectorPath a (a+T) ι :=
  w.comp (occupationAbsoluteClock a T)

theorem measurable_occupationAbsolutePath (a T : ℝ) : Measurable (occupationAbsolutePath (ι:=ι) a T) :=
  (ContinuousMap.continuous_precomp _).measurable

theorem occupationAbsolutePath_local (a T : ℝ) (w : VectorPath a (a+T) ι) :
    occupationAbsolutePath a T (localScorePath a T w)=w := by
  apply ContinuousMap.ext
  intro t
  change w ⟨a+(t.val-a),_⟩=w t
  congr 1
  apply Subtype.ext
  ring

theorem occupation_absolute_kernel (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a T : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0≤η) (hT : 0≤T) :
    (occupationLocalPathKernel (a:=a) μ hD hm hη hT).map (occupationAbsolutePath a T)=
      reversePathKernel μ hD hm hη (le_add_of_nonneg_right hT) := by
  unfold occupationLocalPathKernel
  rw [← Kernel.map_comp_right _ (measurable_localScorePath a T) (measurable_occupationAbsolutePath a T)]
  have he : (occupationAbsolutePath (ι:=ι) a T) ∘ localScorePath a T=id :=
    funext (occupationAbsolutePath_local a T)
  rw [he,Kernel.map_id]

theorem occupation_absolute_ou_entropy (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a T : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0<η) (hT : 0≤T) :
    let K := reversePathKernel (a:=a) μ hD hm hη.le (le_add_of_nonneg_right hT)
    let O := reversePathKernel (a:=a) (Measure.dirac (0:E)) (D:=0) (by norm_num) (by simp)
      hη.le (le_add_of_nonneg_right hT)
    klDiv (K ∘ₘ outputLaw μ a) (O ∘ₘ stdGaussian E)≤
      klDiv (outputLaw μ a) (stdGaussian E)+ENNReal.ofReal ((1+η)^2/(4*η)*
        ∫u in Icc (0:ℝ) T,∫z,‖posteriorMean μ (a+u) z‖^2 ∂outputLaw μ (a+u)) := by
  intro K O
  have h := klDiv_map_le
    ((occupationLocalPathKernel (a:=a) μ hD hm hη.le hT) ∘ₘ outputLaw μ a)
    ((occupationLocalPathKernel (a:=a) (Measure.dirac (0:E)) (D:=0) (by norm_num) (by simp)
      hη.le hT) ∘ₘ stdGaussian E) (measurable_occupationAbsolutePath a T)
  rw [Measure.map_comp _ _ (measurable_occupationAbsolutePath a T),
    Measure.map_comp _ _ (measurable_occupationAbsolutePath a T),
    occupation_absolute_kernel,occupation_absolute_kernel] at h
  exact h.trans (occupation_canonical_ou_entropy (a:=a) μ hD hm hη hT)

theorem occupation_absolute_ou_entropy_finite (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a T : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0<η) (hT : 0≤T) :
    let K := reversePathKernel (a:=a) μ hD hm hη.le (le_add_of_nonneg_right hT)
    let O := reversePathKernel (a:=a) (Measure.dirac (0:E)) (D:=0) (by norm_num) (by simp)
      hη.le (le_add_of_nonneg_right hT)
    klDiv (K ∘ₘ outputLaw μ a) (O ∘ₘ stdGaussian E)≠∞ := by
  intro K O
  apply ne_top_of_le_ne_top _ (occupation_absolute_ou_entropy (a:=a) μ hD hm hη hT)
  exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (occupation_initial_gaussian_entropy μ hD hm a),ENNReal.ofReal_ne_top⟩

end DiffusionLower.CurrentManuscript
