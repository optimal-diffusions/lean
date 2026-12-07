import SqrtDiffusion.Diffusion.ReversePathMoments
import SqrtDiffusion.Legacy.Diffusion.ChannelGenerator

/-! # Genuine time-space compact-test integrability on the constructed experiment -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian
open scoped ENNReal NNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)

def reverseHistoryExtendedValue (u : ℝ) (ω : H × VectorPath a b ι) : EuclideanSpace ℝ ι :=
  forcingExtension hab (reverseHistoryPath prior hD hm heta hab x ω) u

omit [MeasurableSpace H] in
theorem continuous_reverseHistoryExtendedValue (ω : H × VectorPath a b ι) :
    Continuous (fun u => reverseHistoryExtendedValue prior hD hm heta hab x u ω) :=
  (forcingExtension hab (reverseHistoryPath prior hD hm heta hab x ω)).continuous

omit [MeasurableSpace H] in
theorem reverseHistoryExtendedValue_of_mem {u : ℝ} (hu : u∈Icc a b) (ω : H × VectorPath a b ι) :
    reverseHistoryExtendedValue prior hD hm heta hab x u ω=
      reverseHistoryValue prior hD hm heta hab x ⟨u,hu⟩ ω := by
  unfold reverseHistoryExtendedValue
  rw [forcingExtension_of_mem hab _ hu]
  rfl

theorem measurable_reverseHistoryExtendedValue (hx : Measurable x) :
    Measurable (fun p : ℝ × (H × VectorPath a b ι) => reverseHistoryExtendedValue prior hD hm heta hab x p.1 p.2) := by
  have heval : Measurable (fun q : VectorPath a b ι × Icc a b => q.1 q.2) := continuous_eval.measurable
  have hin : Measurable (fun p : ℝ × (H × VectorPath a b ι) =>
      (reverseHistoryPath prior hD hm heta hab x p.2,projIcc a b hab p.1)) :=
    ((measurable_reverseHistoryPath prior hD hm heta hab hx).comp measurable_snd).prodMk
      ((continuous_projIcc (h := hab)).measurable.comp measurable_fst)
  exact heval.comp hin

theorem measurable_reverseHistoryExtendedValue_fixed (hx : Measurable x) (u : ℝ) :
    Measurable (reverseHistoryExtendedValue prior hD hm heta hab x u) := by
  unfold reverseHistoryExtendedValue
  change Measurable (fun ω : H × VectorPath a b ι => reverseHistoryPath prior hD hm heta hab x ω (projIcc a b hab u))
  exact (ContinuousMap.measurable_eval (projIcc a b hab u)).comp
    (measurable_reverseHistoryPath prior hD hm heta hab hx)

variable (μ : Measure H) [IsProbabilityMeasure μ]
variable {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
include hf hc

theorem continuous_integral_reverseHistory_laplacian (hx : Measurable x) :
    Continuous (fun u : ℝ => ∫ ω,Channel.compactTestLaplacian f
      (reverseHistoryExtendedValue prior hD hm heta hab x u ω) ∂μ.prod (vectorPathLaw hab ι)) := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  apply continuous_of_dominated
    (bound := fun _ : H × VectorPath a b ι => (Fintype.card ι:ℝ)*C₂)
  · intro u
    exact ((Channel.continuous_compactTestLaplacian hf).measurable.comp
      (measurable_reverseHistoryExtendedValue_fixed prior hD hm heta hab x hx u)).aestronglyMeasurable
  · intro u
    exact Filter.Eventually.of_forall (fun ω => (Channel.compactTestLaplacian_norm_le f _).trans
      (mul_le_mul_of_nonneg_left (b₂ _) (Nat.cast_nonneg _)))
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun ω => (Channel.continuous_compactTestLaplacian hf).comp
      (continuous_reverseHistoryExtendedValue prior hD hm heta hab x ω))

theorem integrable_reverseTimeGradientDrift (hx : Measurable x) (hx2 : MemLp x 2 μ) :
    Integrable (fun p : ℝ × (H × VectorPath a b ι) => fderiv ℝ f
      (reverseHistoryExtendedValue prior hD hm heta hab x p.1 p.2)
      (reverseHistoryDriftOnTime prior hD hm heta hab x p))
      ((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) :=
  Channel.integrable_compactTest_fderiv_apply hf hc
    (measurable_reverseHistoryExtendedValue prior hD hm heta hab x hx)
    ((memLp_reverseHistoryDriftOnTime prior hD hm heta hab μ hx hx2).integrable (by norm_num))

theorem integrable_reverseTimeGenerator (hx : Measurable x) (hx2 : MemLp x 2 μ) :
    Integrable (fun p : ℝ × (H × VectorPath a b ι) => channelGenerator prior eta p.1 f
      (reverseHistoryExtendedValue prior hD hm heta hab x p.1 p.2))
      ((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) := by
  have hG := integrable_reverseTimeGradientDrift prior hD hm heta hab x μ hf hc hx hx2
  have hL := Channel.integrable_compactTestLaplacian_comp
    (μ := (volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) hf hc
    (measurable_reverseHistoryExtendedValue prior hD hm heta hab x hx)
  exact hG.add (hL.const_mul eta)

end SqrtDiffusion.Diffusion
