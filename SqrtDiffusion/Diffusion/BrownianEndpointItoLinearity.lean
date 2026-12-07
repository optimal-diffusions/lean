import SqrtDiffusion.Diffusion.BrownianEndpointItoCovariance

noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K L : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (theta eta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (htheta : IsProgressive (brownianHistoryFiltration hab) theta)
variable (heta : IsProgressive (brownianHistoryFiltration hab) eta)
variable (hK : 0 ≤ K) (hL : 0 ≤ L)
variable (hbound : ∀ t ω, ‖theta t ω‖ ≤ K) (hboundEta : ∀ t ω, ‖eta t ω‖ ≤ L)

theorem brownianProgressiveFieldLp_add :
    brownianProgressiveFieldLp hab μ (fun t ω => theta t ω + eta t ω)
      (htheta.add heta) (add_nonneg hK hL)
      (fun t ω => (norm_add_le _ _).trans (add_le_add (hbound t ω) (hboundEta t ω))) =
    brownianProgressiveFieldLp hab μ theta htheta hK hbound +
      brownianProgressiveFieldLp hab μ eta heta hL hboundEta := by
  unfold brownianProgressiveFieldLp
  rw [← MemLp.toLp_add]
  apply MemLp.toLp_congr
  exact Filter.Eventually.of_forall (fun p => by
    change intervalZero (fun t ω => theta t ω + eta t ω) p.1 p.2 =
      intervalZero theta p.1 p.2 + intervalZero eta p.1 p.2
    by_cases h : p.1 ∈ Icc a b <;> simp [intervalZero, h])

theorem brownianEndpointIto_add :
    brownianEndpointIto hab μ (fun t ω => theta t ω + eta t ω)
      (htheta.add heta) (add_nonneg hK hL)
      (fun t ω => (norm_add_le _ _).trans (add_le_add (hbound t ω) (hboundEta t ω))) =
    brownianEndpointIto hab μ theta htheta hK hbound +
      brownianEndpointIto hab μ eta heta hL hboundEta := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply (sq_eq_zero_iff).mp
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    brownianEndpointIto_inner_eq_field_inner]
  rw [brownianProgressiveFieldLp_add hab μ theta eta htheta heta hK hL hbound hboundEta]
  simp only [inner_add_left, inner_add_right]
  ring

theorem brownianProgressiveFieldLp_smul (c : ℝ) :
    brownianProgressiveFieldLp hab μ (fun t ω => c • theta t ω)
      (fun i => (htheta i).const_smul c) (mul_nonneg (norm_nonneg c) hK)
      (fun t ω => by simpa only [norm_smul] using mul_le_mul_of_nonneg_left (hbound t ω) (norm_nonneg c)) =
    c • brownianProgressiveFieldLp hab μ theta htheta hK hbound := by
  unfold brownianProgressiveFieldLp
  rw [← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  exact Filter.Eventually.of_forall (fun p => by
    change intervalZero (fun t ω => c • theta t ω) p.1 p.2 = c • intervalZero theta p.1 p.2
    by_cases h : p.1 ∈ Icc a b <;> simp [intervalZero, h])

theorem brownianEndpointIto_smul (c : ℝ) :
    brownianEndpointIto hab μ (fun t ω => c • theta t ω)
      (fun i => (htheta i).const_smul c) (mul_nonneg (norm_nonneg c) hK)
      (fun t ω => by simpa only [norm_smul] using mul_le_mul_of_nonneg_left (hbound t ω) (norm_nonneg c)) =
    c • brownianEndpointIto hab μ theta htheta hK hbound := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply (sq_eq_zero_iff).mp
  rw [← real_inner_self_eq_norm_sq]
  let hs : IsProgressive (brownianHistoryFiltration hab) (fun t ω => c • theta t ω) :=
    fun i => (htheta i).const_smul c
  have hb : ∀ t ω, ‖c • theta t ω‖ ≤ ‖c‖ * K := fun t ω => by
    simpa only [norm_smul] using mul_le_mul_of_nonneg_left (hbound t ω) (norm_nonneg c)
  have hk := mul_nonneg (norm_nonneg c) hK
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_smul_right]
  rw [brownianEndpointIto_inner_eq_field_inner hab μ _ _ hs hs hk hk hb hb,
    brownianEndpointIto_inner_eq_field_inner hab μ _ _ htheta hs hK hk hbound hb,
    brownianEndpointIto_inner_eq_field_inner hab μ _ _ hs htheta hk hK hb hbound,
    brownianEndpointIto_inner_eq_field_inner hab μ _ _ htheta htheta hK hK hbound hbound]
  rw [brownianProgressiveFieldLp_smul hab μ theta htheta hK hbound c]
  simp only [real_inner_smul_left, inner_smul_right]
  ring

end SqrtDiffusion.Diffusion
