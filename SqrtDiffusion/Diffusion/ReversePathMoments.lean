import SqrtDiffusion.Diffusion.BrownianPathMoments
import SqrtDiffusion.Diffusion.ReverseAdaptedHistory
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # Genuine second moments of the constructed reverse path and its drift

The initial variable and prior require only second moments. This module
uses the actual Brownian path law, with the noise scale applied once.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian
open scoped ENNReal NNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b)

def reverseHistoryPath (x : H → EuclideanSpace ℝ ι) (ω : H × VectorPath a b ι) : VectorPath a b ι :=
  reverseSolutionPath prior hD hm heta hab (x ω.1,ω.2)

omit [MeasurableSpace H] in
theorem reverseHistoryPath_apply (x : H → EuclideanSpace ℝ ι) (t : Icc a b) (ω : H × VectorPath a b ι) :
    reverseHistoryPath prior hD hm heta hab x ω t=reverseHistoryValue prior hD hm heta hab x t ω := rfl

theorem measurable_reverseHistoryPath {x : H → EuclideanSpace ℝ ι} (hx : Measurable x) :
    Measurable (reverseHistoryPath prior hD hm heta hab x) :=
  (measurable_reverseSolutionPath prior hD hm heta hab).comp ((hx.comp measurable_fst).prodMk measurable_snd)

theorem reverseSolutionPath_norm_affine (p : EuclideanSpace ℝ ι × VectorPath a b ι) :
    ‖reverseSolutionPath prior hD hm heta hab p‖≤
      Real.exp (reverseGrowthConstant eta b D*(b-a))*(‖p.1‖+1+2*Real.sqrt (2*eta)*‖p.2‖) := by
  have hb := forcedReversePath_norm_le prior hD hm heta hab (p.1,Real.sqrt (2*eta) • p.2)
  have he := centeredGrowthBound_add_eq eta D b (b-a) (2*‖Real.sqrt (2*eta) • p.2‖) p.1
  change ‖reverseSolutionPath prior hD hm heta hab p‖≤_ at hb
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at hb he
  nlinarith

theorem memLp_reverseHistoryPath (μ : Measure H) [IsProbabilityMeasure μ]
    {x : H → EuclideanSpace ℝ ι} (hx : Measurable x) (hx2 : MemLp x 2 μ) :
    MemLp (reverseHistoryPath prior hD hm heta hab x) 2 (μ.prod (vectorPathLaw hab ι)) := by
  have hX := hx2.norm.comp_fst (vectorPathLaw hab ι)
  have hW := (memLp_vectorPath_two (ι := ι) hab).norm.comp_snd μ
  have hG : MemLp (fun ω : H × VectorPath a b ι =>
      Real.exp (reverseGrowthConstant eta b D*(b-a))*(‖x ω.1‖+1+2*Real.sqrt (2*eta)*‖ω.2‖)) 2
      (μ.prod (vectorPathLaw hab ι)) := by
    exact ((hX.add (memLp_const (1:ℝ))).add (hW.const_mul (2*Real.sqrt (2*eta)))).const_mul _
  apply hG.mono (measurable_reverseHistoryPath prior hD hm heta hab hx).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact reverseSolutionPath_norm_affine prior hD hm heta hab (x ω.1,ω.2))

theorem integrable_reverseHistoryPath_norm_sq (μ : Measure H) [IsProbabilityMeasure μ]
    {x : H → EuclideanSpace ℝ ι} (hx : Measurable x) (hx2 : MemLp x 2 μ) :
    Integrable (fun ω => ‖reverseHistoryPath prior hD hm heta hab x ω‖^2)
      (μ.prod (vectorPathLaw hab ι)) :=
  (memLp_reverseHistoryPath prior hD hm heta hab μ hx hx2).integrable_norm_pow (by norm_num)

def reverseHistoryDriftOnTime (x : H → EuclideanSpace ℝ ι) (p : ℝ × (H × VectorPath a b ι)) : EuclideanSpace ℝ ι :=
  reverseDrift prior eta p.1 (forcingExtension hab (reverseHistoryPath prior hD hm heta hab x p.2) p.1)

theorem measurable_reverseHistoryDriftOnTime {x : H → EuclideanSpace ℝ ι} (hx : Measurable x) :
    Measurable (reverseHistoryDriftOnTime prior hD hm heta hab x) := by
  have hz : Measurable (fun p : ℝ × (H × VectorPath a b ι) =>
      forcingExtension hab (reverseHistoryPath prior hD hm heta hab x p.2) p.1) := by
    change Measurable (fun p : ℝ × (H × VectorPath a b ι) =>
      reverseHistoryPath prior hD hm heta hab x p.2 (projIcc a b hab p.1))
    have heval : Measurable (fun q : VectorPath a b ι × Icc a b => q.1 q.2) := continuous_eval.measurable
    have hin : Measurable (fun p : ℝ × (H × VectorPath a b ι) =>
        (reverseHistoryPath prior hD hm heta hab x p.2,projIcc a b hab p.1)) :=
      ((measurable_reverseHistoryPath prior hD hm heta hab hx).comp measurable_snd).prodMk
        ((continuous_projIcc (h := hab)).measurable.comp measurable_fst)
    exact heval.comp hin
  have hin : Measurable (fun p : ℝ × (H × VectorPath a b ι) =>
      (p.1,forcingExtension hab (reverseHistoryPath prior hD hm heta hab x p.2) p.1)) := measurable_fst.prodMk hz
  have hout := (measurable_reverseDrift_joint prior (memLp_prior_of_nn_moment prior hm) eta).comp hin
  unfold reverseHistoryDriftOnTime
  exact hout

theorem memLp_reverseHistoryDriftOnTime (μ : Measure H) [IsProbabilityMeasure μ]
    {x : H → EuclideanSpace ℝ ι} (hx : Measurable x) (hx2 : MemLp x 2 μ) :
    MemLp (reverseHistoryDriftOnTime prior hD hm heta hab x) 2
      ((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) := by
  let P := μ.prod (vectorPathLaw hab ι)
  have hZ := (memLp_reverseHistoryPath prior hD hm heta hab μ hx hx2).norm.comp_snd (volume.restrict (Icc a b))
  have hG : MemLp (fun p : ℝ × (H × VectorPath a b ι) =>
      reverseGrowthConstant eta b D*(1+‖reverseHistoryPath prior hD hm heta hab x p.2‖)) 2
      ((volume.restrict (Icc a b)).prod P) :=
    ((memLp_const (1:ℝ)).add hZ).const_mul _
  apply hG.mono (measurable_reverseHistoryDriftOnTime prior hD hm heta hab hx).aestronglyMeasurable
  have ht : ∀ᵐ p : ℝ × (H × VectorPath a b ι) ∂(volume.restrict (Icc a b)).prod P,p.1∈Icc a b := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact Filter.Eventually.of_forall (fun _ => ht)
  filter_upwards [ht] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity [le_of_lt (reverseGrowthConstant_pos heta hD b)])]
  apply (reverseDrift_linear_growth prior hD hm heta b hp.2 _).trans
  exact mul_le_mul_of_nonneg_left (add_le_add_right (forcingExtension_norm_le hab _ _) 1)
    (le_of_lt (reverseGrowthConstant_pos heta hD b))

theorem integrable_reverseHistoryDriftOnTime_norm_sq (μ : Measure H) [IsProbabilityMeasure μ]
    {x : H → EuclideanSpace ℝ ι} (hx : Measurable x) (hx2 : MemLp x 2 μ) :
    Integrable (fun p => ‖reverseHistoryDriftOnTime prior hD hm heta hab x p‖^2)
      ((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) :=
  (memLp_reverseHistoryDriftOnTime prior hD hm heta hab μ hx hx2).integrable_norm_pow (by norm_num)

omit [MeasurableSpace H] in
theorem reverseHistoryDriftOnTime_of_mem (x : H → EuclideanSpace ℝ ι)
    {t : ℝ} (ht : t∈Icc a b) (ω : H × VectorPath a b ι) :
    reverseHistoryDriftOnTime prior hD hm heta hab x (t,ω)=
      reverseHistoryDrift prior hD hm heta hab x ⟨t,ht⟩ ω := by
  unfold reverseHistoryDriftOnTime reverseHistoryDrift
  rw [forcingExtension_of_mem hab _ ht]
  rfl

end SqrtDiffusion.Diffusion
