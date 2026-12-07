import SqrtDiffusion.Diffusion.FilteredEndpointTiltedMeasure

/-! # Actual integrated-drift evaluation convergence

Finite predictable fields and the original bounded progressive coefficient are
integrated directly over [a,t]. A time-uniform L1 bound yields convergence under
the unchanged labelled law and then in measure under the constructed terminal
tilt. This module does not construct a compensated process or identify its law.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology ENNReal
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ}

theorem integrable_filteredField_primitive
    (_hab : a ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℝ → Ω → EuclideanSpace ℝ ι)
    (hF : Measurable (fun p : ℝ × (Ω) => F p.1 p.2))
    (K : ℝ) (hbound : ∀ u ∈ Icc a b, ∀ ω, ‖F u ω‖ ≤ K) (t : Icc a b) :
    Integrable (fun ω => ∫ u in Icc a t.val, F u ω) μ := by
  apply Integrable.of_bound hF.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
    (K * (volume.restrict (Icc a t.val)).real univ)
  apply Eventually.of_forall
  intro ω
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact hbound u ⟨hu.1, hu.2.trans t.property.2⟩ ω

theorem integral_norm_filteredField_primitive_sub_le
    (hab : a ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F G : ℝ → Ω → EuclideanSpace ℝ ι)
    (hF : Measurable (fun p : ℝ × (Ω) => F p.1 p.2))
    (hG : Measurable (fun p : ℝ × (Ω) => G p.1 p.2))
    (K : ℝ) (hK : 0 ≤ K)
    (hFB : ∀ u ∈ Icc a b, ∀ ω, ‖F u ω‖ ≤ K)
    (hGB : ∀ u ∈ Icc a b, ∀ ω, ‖G u ω‖ ≤ K) (t : Icc a b) :
    (∫ ω, ‖(∫ u in Icc a t.val, F u ω) - (∫ u in Icc a t.val, G u ω)‖
      ∂μ) ≤
    Real.sqrt (b-a) * Real.sqrt (∫ p : ℝ × (Ω),
      ‖F p.1 p.2 - G p.1 p.2‖ ^ 2
      ∂((volume.restrict (Icc a b)).prod μ)) := by
  let T := volume.restrict (Icc a b)
  let P := μ
  let d := fun p : ℝ × (Ω) => ‖F p.1 p.2 - G p.1 p.2‖
  have hDelta := hF.sub hG
  have hDB : ∀ u ∈ Icc a b, ∀ ω, ‖F u ω - G u ω‖ ≤ 2*K := by
    intro u hu ω
    exact (norm_sub_le _ _).trans (by linarith [hFB u hu ω, hGB u hu ω])
  have hsq := integrable_filteredField_norm_sq hab μ (fun u ω => F u ω - G u ω)
    hDelta (2*K) (by positivity) hDB
  have hlp : MemLp (fun p : ℝ × (Ω) => F p.1 p.2 - G p.1 p.2) 2 (T.prod P) :=
    (memLp_two_iff_integrable_sq_norm hDelta.aestronglyMeasurable).2 hsq
  have hd : Integrable d (T.prod P) := hlp.norm.integrable (by norm_num)
  have hsection (ω : Ω) : Integrable (fun u => F u ω - G u ω) T :=
    Integrable.of_bound (hDelta.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (2*K) (by filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu; exact hDB u hu ω)
  have hsec (A : ℝ → Ω → EuclideanSpace ℝ ι)
      (hA : Measurable (fun p : ℝ × (Ω) => A p.1 p.2))
      (hAB : ∀ u ∈ Icc a b, ∀ ω, ‖A u ω‖ ≤ K) (ω : Ω) :
      Integrable (fun u => A u ω) (volume.restrict (Icc a t.val)) := by
    apply Integrable.of_bound (hA.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable K
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact hAB u ⟨hu.1, hu.2.trans t.property.2⟩ ω
  have hpoint (ω : Ω) :
      ‖(∫ u in Icc a t.val, F u ω) - (∫ u in Icc a t.val, G u ω)‖ ≤ ∫ u, d (u,ω) ∂T := by
    rw [← integral_sub (hsec F hF hFB ω) (hsec G hG hGB ω)]
    apply (norm_integral_le_integral_norm _).trans
    exact setIntegral_mono_set (hsection ω).norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun u hu => ⟨hu.1, hu.2.trans t.property.2⟩)
  have hi : (∫ ω, ‖(∫ u in Icc a t.val, F u ω) - (∫ u in Icc a t.val, G u ω)‖ ∂P) ≤
      ∫ p, d p ∂T.prod P := by
    calc
      _ ≤ ∫ ω, ∫ u, d (u,ω) ∂T ∂P := integral_mono_ae
        ((integrable_filteredField_primitive hab μ F hF K hFB t).sub
          (integrable_filteredField_primitive hab μ G hG K hGB t)).norm
        hd.integral_prod_right (Eventually.of_forall hpoint)
      _ = _ := (integral_prod_symm d hd).symm
  have hMass : (T.prod P).real univ = b-a := by
    rw [← univ_prod_univ, measureReal_prod_prod, measureReal_restrict_apply_univ,
      Real.volume_real_Icc_of_le hab]
    simp [P]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun _ : ℝ × (Ω) => (by norm_num : (0:ℝ) ≤ 1)))
    (Eventually.of_forall (fun p : ℝ × (Ω) => norm_nonneg (F p.1 p.2-G p.1 p.2)))
    (show MemLp (fun _ : ℝ × (Ω) => (1:ℝ)) (ENNReal.ofReal (2:ℝ)) (T.prod P) from memLp_const 1)
    (show MemLp d (ENNReal.ofReal (2:ℝ)) (T.prod P) by simpa using hlp.norm)
  apply hi.trans
  simpa only [one_mul, Real.one_rpow, one_pow, integral_const, smul_eq_mul, mul_one,
    hMass, Real.rpow_two, ← Real.sqrt_eq_rpow] using h

variable {K : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}
variable (hB : IsFilteredBrownianPath hab F Q B)
variable (Theta : Icc a b → Ω → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (F) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K)
variable (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n + 1) → Icc a b)
variable (htimes : ∀ n, Monotone (times n))
variable (coeff : (n : ℕ) → Fin (N n) → Ω → EuclideanSpace ℝ ι)
variable (hcoeff : ∀ n j, Measurable[F (times n j.castSucc)] (coeff n j))
variable (hcoeffbound : ∀ n j ω, ‖coeff n j ω‖ ≤ K)
variable (hL2 : Tendsto (fun n => ∫ p : ℝ × (Ω),
    ‖filteredPredictableField (times n) (coeff n) p.1 p.2 - intervalZero Theta p.1 p.2‖ ^ 2
      ∂((volume.restrict (Icc a b)).prod Q)) atTop (𝓝 (0 : ℝ)))

include hB hTheta hK hbound htimes hcoeff hcoeffbound hL2

/-- The actual finite integrated drift approaches the actual progressive drift in L1,
with the same bound for every deterministic evaluation time in the carrier interval. -/
theorem tendsto_integral_norm_filteredPredictableDrift_sub (t : ℕ → Icc a b) :
    Tendsto (fun n => ∫ ω,
      ‖(∫ u in Icc a (t n).val, filteredPredictableField (times n) (coeff n) u ω) -
        (∫ u in Icc a (t n).val, intervalZero Theta u ω)‖
      ∂Q) atTop (𝓝 (0 : ℝ)) := by
  let : IsProbabilityMeasure Q := hB.probability
  have hlim := (Real.continuous_sqrt.continuousAt.tendsto.comp hL2).const_mul (Real.sqrt (b-a))
  simp only [Real.sqrt_zero, mul_zero] at hlim
  apply squeeze_zero (fun n => integral_nonneg (fun _ => norm_nonneg _)) _ hlim
  intro n
  exact integral_norm_filteredField_primitive_sub_le hab Q _ _
    (measurable_filteredPredictableField (times n) (coeff n) (hcoeff n))
    (measurable_intervalZero Theta (measurable_process F hab Theta hTheta)) K hK
    (fun u _ ω => norm_filteredPredictableField_le (times n) (htimes n) (coeff n) K hK (hcoeffbound n) u ω)
    (fun u _ ω => intervalZero_norm_le Theta hK hbound u ω) (t n)

/-- Fixed-time actual drift evaluations converge in probability under the constructed
terminal tilted measure, using its absolute continuity with the unchanged original law. -/
theorem tendstoInMeasure_filteredPredictableDrift_tilted (lambda : ℝ) (t : Icc a b) :
    TendstoInMeasure (filteredEndpointTiltedMeasure hB Theta hTheta hK hbound lambda)
      (fun n ω => ∫ u in Icc a t.val, filteredPredictableField (times n) (coeff n) u ω)
      atTop (fun ω => ∫ u in Icc a t.val, intervalZero Theta u ω) := by
  let : IsProbabilityMeasure Q := hB.probability
  let P := Q
  let Qt := filteredEndpointTiltedMeasure hB Theta hTheta hK hbound lambda
  let f := fun n ω => ∫ u in Icc a t.val, filteredPredictableField (times n) (coeff n) u ω
  let g := fun ω => ∫ u in Icc a t.val, intervalZero Theta u ω
  have hf (n : ℕ) : Integrable (f n) P := integrable_filteredField_primitive hab Q _
    (measurable_filteredPredictableField (times n) (coeff n) (hcoeff n)) K
    (fun u _ ω => norm_filteredPredictableField_le (times n) (htimes n) (coeff n) K hK (hcoeffbound n) u ω) t
  have hg : Integrable g P := integrable_filteredField_primitive hab Q _
    (measurable_intervalZero Theta (measurable_process F hab Theta hTheta)) K
    (fun u _ ω => intervalZero_norm_le Theta hK hbound u ω) t
  have hi := tendsto_integral_norm_filteredPredictableDrift_sub hB Theta hTheta hK hbound
    N times htimes coeff hcoeff hcoeffbound hL2 (fun _ => t)
  have hp : TendstoInMeasure P f atTop g := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have he (n : ℕ) : eLpNorm (f n - g) 1 P = ENNReal.ofReal (∫ ω, ‖f n ω-g ω‖ ∂P) := by
      rw [eLpNorm_one_eq_lintegral_enorm ((hf n).sub hg).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm ((hf n).sub hg)]
      rfl
    simpa only [he, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hi
  let _ := isProbabilityMeasure_filteredEndpointTiltedMeasure hB Theta hTheta hK hbound lambda
  have hQP : Qt ≪ P := (filteredEndpointTiltedMeasure_equivalent hB Theta hTheta hK hbound lambda).1
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hf n).aestronglyMeasurable.mono_ac hQP)).2
  intro ns hns
  obtain ⟨ms, hms, hm⟩ := (hp.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms, hms, hQP.ae_le hm⟩

end SqrtDiffusion.Diffusion
