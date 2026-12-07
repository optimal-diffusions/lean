import SqrtDiffusion.Diffusion.FilteredBoundedGirsanov
import SqrtDiffusion.Diffusion.FilteredDriftCrossConvergence
import SqrtDiffusion.Diffusion.FilteredTiltedFieldApproximation

/-! Actual terminal Ito change of driver under the equivalent endpoint tilt.
The finite approximation and every convergence statement are derived. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology ENNReal

private theorem terminal_tendstoInMeasure_ac {X : Type*} [MeasurableSpace X]
    (P R : Measure X) [IsFiniteMeasure R] (hRP : R≪P)
    (f : ℕ → X → ℝ) (g : X → ℝ) (hf : ∀ n,Measurable (f n))
    (h : TendstoInMeasure P f atTop g) : TendstoInMeasure R f atTop g := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hf n).aestronglyMeasurable)).2
  intro ns hns
  obtain ⟨ms,hms,hm⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms,hms,hRP.ae_le hm⟩

private theorem terminal_tendstoInMeasure_sub_mul {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] (f g : ℕ → X → ℝ) (v w : X → ℝ)
    (hf : ∀ n,Measurable (f n)) (hg : ∀ n,Measurable (g n)) (lambda : ℝ)
    (hv : TendstoInMeasure P f atTop v) (hw : TendstoInMeasure P g atTop w) :
    TendstoInMeasure P (fun n x => f n x-lambda*g n x) atTop (fun x => v x-lambda*w x) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => ((hf n).sub ((hg n).const_mul lambda)).aestronglyMeasurable)).2
  intro ns hns
  obtain ⟨ms,hms,hm⟩ := (hv.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ks,hks,hk⟩ := (hw.comp (hns.comp hms).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms ∘ ks,hms.comp hks,?_⟩
  filter_upwards [hm,hk] with x hmx hkx
  exact (hmx.comp hks.tendsto_atTop).sub (hkx.const_mul lambda)

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b K : ℝ} {hab : a≤b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

/-- Value function of the existing actual L2 integral representative. This
installs its actual probability instance and changes no integral construction. -/
def filteredEndpointItoValue (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0≤K) (hb : ∀ t omega,‖Theta t omega‖≤K) : Ω → ℝ :=
  let : IsProbabilityMeasure Q := hB.probability
  filteredEndpointIto (F := F) (hab := hab) (Q := Q) (theta := Theta)
    (htheta := hTheta) (hK := hK) (hbound := hb) hB

private theorem terminal_finiteSum_tendstoInMeasure
    (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0≤K) (hb : ∀ t omega,‖Theta t omega‖≤K)
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n+1) → Icc a b)
    (htimes : ∀ n,Monotone (times n))
    (coeff : (n : ℕ) → Fin (N n) → Ω → EuclideanSpace ℝ ι)
    (hc : ∀ n j,Measurable[F (times n j.castSucc)] (coeff n j))
    (hcb : ∀ n j omega,‖coeff n j omega‖≤K)
    (hL2 : Tendsto (fun n => ∫ p : ℝ × Ω,
      ‖filteredPredictableField (times n) (coeff n) p.1 p.2-intervalZero Theta p.1 p.2‖^2
        ∂((volume.restrict (Icc a b)).prod Q)) atTop (𝓝 (0:ℝ))) :
    TendstoInMeasure Q
      (fun n => filteredPredictableSum (B := B) (times n) (coeff n) (Fin.last (N n)))
      atTop (filteredEndpointItoValue hB Theta hTheta hK hb) := by
  let : IsProbabilityMeasure Q := hB.probability
  let D : ℕ → FilteredBrownianFiniteArray (ι := ι) F := fun n =>
    ⟨N n,times n,htimes n,coeff n,hc n,K,hK,hcb n⟩
  have ht : MemLp (fun p : ℝ × Ω => intervalZero Theta p.1 p.2) 2
      ((volume.restrict (Icc a b)).prod Q) := MemLp.of_bound
    (measurable_intervalZero Theta (measurable_process F hab Theta hTheta)).aestronglyMeasurable K
    (Eventually.of_forall fun p => intervalZero_norm_le Theta hK hb p.1 p.2)
  have hfields : Tendsto (fun n => (D n).fieldLp Q) atTop
      (𝓝 (filteredProgressiveFieldLp F hab Q Theta hTheta hK hb)) :=
    brownian_tendsto_toLp_of_integral_sq _
      (fun n => hB.memLp_finiteField_two (times n) (htimes n) (coeff n) (hc n) K hK (hcb n)) ht hL2
  have hsum := tendstoInMeasure_of_tendsto_Lp
    (tendsto_filteredEndpointIto_of_fields (F := F) (hab := hab) (Q := Q) (theta := Theta)
      (htheta := hTheta) (hK := hK) (hbound := hb) hB D hfields)
  apply hsum.congr_left
  intro n
  exact (hB.memLp_finiteSum_two (times n) (coeff n) (hc n) K hK (hcb n) (Fin.last (N n))).coeFn_toLp

include hab in
private theorem terminal_measurable_cross {N : ℕ}
    (times : Fin (N+1) → Icc a b) (coeff : Fin N → Ω → EuclideanSpace ℝ ι)
    (hc : ∀ j,Measurable[F (times j.castSucc)] (coeff j))
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (k : Fin (N+1)) :
    Measurable (filteredPredictableDriftCross times coeff (intervalZero Theta) k) := by
  have hG := measurable_intervalZero Theta (measurable_process F hab Theta hTheta)
  unfold filteredPredictableDriftCross brownianScalarPrefix
  apply Finset.measurable_sum
  intro j _
  exact ((hc j).mono (F.le _) le_rfl).inner
    (hG.stronglyMeasurable.integral_prod_left.measurable.sub
      hG.stronglyMeasurable.integral_prod_left.measurable)

/-- The actual terminal change-of-driver identity under the actual endpoint
tilt. The shared finite approximation is derived internally; neither a
terminal identity nor an approximation sequence is a hypothesis. -/
theorem filteredEndpointItoValue_compensated_under_endpointTilt
    (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0≤K) (hb : ∀ t omega,‖Theta t omega‖≤K) (lambda : ℝ) :
    filteredEndpointItoValue (hB.compensated_under_endpointTilt Theta hTheta hK hb lambda)
      Theta hTheta hK hb =ᵐ[filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda]
      (fun omega => filteredEndpointItoValue hB Theta hTheta hK hb omega-
        lambda*filteredFieldEnergy (a := a) (b := b) (intervalZero Theta) omega) := by
  let : IsProbabilityMeasure Q := hB.probability
  let Qt := filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda
  let hC := hB.compensated_under_endpointTilt Theta hTheta hK hb lambda
  let : IsProbabilityMeasure Qt := hC.probability
  have hQP : Qt≪Q := (filteredEndpointTiltedMeasure_equivalent hB Theta hTheta hK hb lambda).1
  obtain ⟨N,times,coeff,ht,hfirst,_hlast,hc,hcb,_hi,hL2⟩ :=
    exists_filteredPredictableApproximation F hab Q Theta hTheta hK hb
  let S := fun n => filteredPredictableSum (B := B) (times n) (coeff n) (Fin.last (N n))
  let T := fun n => filteredPredictableDriftCross (times n) (coeff n) (intervalZero Theta) (Fin.last (N n))
  let V := filteredFieldEnergy (a := a) (b := b) (intervalZero Theta)
  have hSm n : Measurable (S n) :=
    (measurable_filteredPredictableSum_at (times n) (ht n) (coeff n) (hc n) hB (Fin.last (N n))).mono (F.le _) le_rfl
  have hTm n : Measurable (T n) := terminal_measurable_cross (hab := hab) (times n) (coeff n) (hc n) Theta hTheta _
  have hS := terminal_finiteSum_tendstoInMeasure hB Theta hTheta hK hb N times ht coeff hc hcb hL2
  have hSQ := terminal_tendstoInMeasure_ac Q Qt hQP S _ hSm hS
  have hTconv := tendsto_integral_abs_filteredPredictableDriftCross_sub hab Q F Theta hTheta hK hb
    N times ht coeff hc hcb hL2
  have hVi := integrable_filteredFieldEnergy hab Q (intervalZero Theta)
    (measurable_intervalZero Theta (measurable_process F hab Theta hTheta)) K hK
    (fun u _ omega => intervalZero_norm_le Theta hK hb u omega)
  have hTi n : Integrable (T n) Q := by
    apply Integrable.of_bound (hTm n).aestronglyMeasurable
      (K^2*(volume.restrict (Icc a b)).real univ)
    filter_upwards [] with omega
    dsimp only [T]
    rw [filteredPredictableDriftCross_eq_integral (hab := hab) Theta hTheta hK hb (times n) (ht n)]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [] with u
    exact (norm_inner_le_norm _ _).trans (mul_le_mul
      (norm_filteredPredictableField_le (times n) (ht n) (coeff n) K hK (hcb n) u omega)
      (intervalZero_norm_le Theta hK hb u omega) (norm_nonneg _) hK) |>.trans_eq (by ring)
  have hTQ : TendstoInMeasure Q T atTop V := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have he n : eLpNorm (T n-V) 1 Q=ENNReal.ofReal (∫ omega,|T n omega-V omega| ∂Q) := by
      rw [eLpNorm_one_eq_lintegral_enorm ((hTi n).sub hVi).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm ((hTi n).sub hVi)]
      rfl
    simpa only [he,ENNReal.ofReal_zero,Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hTconv
  have hTQt := terminal_tendstoInMeasure_ac Q Qt hQP T V hTm hTQ
  have hcombined := terminal_tendstoInMeasure_sub_mul Qt S T _ V hSm hTm lambda hSQ hTQt
  have hL2Qt := tendsto_integral_filteredField_sq_endpointTilt hB Theta hTheta hK hb
    N times ht coeff hc hcb hL2 lambda
  have hCsum := terminal_finiteSum_tendstoInMeasure hC Theta hTheta hK hb N times ht coeff hc hcb hL2Qt
  have heq n : filteredPredictableSum
      (B := filteredCompensatedPath (hab := hab) (B := B) Theta hTheta hK hb lambda)
      (times n) (coeff n) (Fin.last (N n)) = fun omega => S n omega-lambda*T n omega := by
    funext omega
    exact filteredPredictableSum_compensatedPath Theta hTheta hK hb (times n) (coeff n) lambda _ omega
  simp only [heq] at hCsum
  exact tendstoInMeasure_ae_unique hCsum hcombined

end SqrtDiffusion.Diffusion
