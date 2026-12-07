import SqrtDiffusion.Diffusion.FilteredFieldEnergyBounds

/-! # Quantitative continuity of actual bounded Brownian field energies -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped RealInnerProductSpace ENNReal Topology

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι

private theorem abs_norm_sq_sub_norm_sq_le (x y : E) (K : ℝ)
    (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ (2 * K) * ‖x - y‖ := by
  calc
    |‖x‖ ^ 2 - ‖y‖ ^ 2| = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
      rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
    _ ≤ ‖x - y‖ * (‖x‖ + ‖y‖) :=
      mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y)
        (add_nonneg (norm_nonneg x) (norm_nonneg y))
    _ ≤ ‖x - y‖ * (2 * K) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = (2 * K) * ‖x - y‖ := mul_comm _ _

/-- Quantitative L1 energy continuity with a dimension-free constant. -/
theorem integral_abs_filteredFieldEnergy_sub_le
    (hab : a ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Theta Eta : ℝ → Ω → E)
    (hTheta : Measurable (fun z : ℝ × Ω => Theta z.1 z.2))
    (hEta : Measurable (fun z : ℝ × Ω => Eta z.1 z.2))
    (K : ℝ) (hK : 0 ≤ K)
    (hThetaBound : ∀ u ∈ Icc a b, ∀ ω, ‖Theta u ω‖ ≤ K)
    (hEtaBound : ∀ u ∈ Icc a b, ∀ ω, ‖Eta u ω‖ ≤ K) :
    (∫ ω, |filteredFieldEnergy (a := a) (b := b) Theta ω - filteredFieldEnergy (a := a) (b := b) Eta ω|
      ∂μ) ≤
    2 * K * Real.sqrt (b - a) *
      Real.sqrt (∫ z : ℝ × Ω, ‖Theta z.1 z.2 - Eta z.1 z.2‖ ^ 2
        ∂((volume.restrict (Icc a b)).prod μ)) := by
  let T : Measure ℝ := volume.restrict (Icc a b)
  let P : Measure Ω := μ
  let d : ℝ × Ω → ℝ := fun z => ‖Theta z.1 z.2 - Eta z.1 z.2‖
  have hDelta : Measurable (fun z : ℝ × Ω => Theta z.1 z.2 - Eta z.1 z.2) :=
    hTheta.sub hEta
  have hTwoK : 0 ≤ 2 * K := mul_nonneg (by norm_num) hK
  have hDeltaBound : ∀ u ∈ Icc a b, ∀ ω, ‖Theta u ω - Eta u ω‖ ≤ 2 * K := by
    intro u hu ω
    calc
      ‖Theta u ω - Eta u ω‖ ≤ ‖Theta u ω‖ + ‖Eta u ω‖ := norm_sub_le _ _
      _ ≤ K + K := add_le_add (hThetaBound u hu ω) (hEtaBound u hu ω)
      _ = 2 * K := by ring
  have hDeltaSq : Integrable (fun z : ℝ × Ω => d z ^ 2) (T.prod P) :=
    integrable_filteredField_norm_sq hab μ (fun u ω => Theta u ω - Eta u ω)
      hDelta (2 * K) hTwoK hDeltaBound
  have hDeltaLp : MemLp (fun z : ℝ × Ω => Theta z.1 z.2 - Eta z.1 z.2)
      2 (T.prod P) :=
    (memLp_two_iff_integrable_sq_norm hDelta.aestronglyMeasurable).2 hDeltaSq
  have hdLp : MemLp d 2 (T.prod P) := hDeltaLp.norm
  have hd : Integrable d (T.prod P) := hdLp.integrable (by norm_num)
  have hdSection : ∀ ω : Ω, Integrable (fun u => d (u, ω)) T := by
    intro ω
    have hsq := integrableOn_filteredField_norm_sq
      (fun u ω => Theta u ω - Eta u ω) hDelta (2 * K) hTwoK hDeltaBound ω
    have hm : Measurable (fun u => Theta u ω - Eta u ω) :=
      hDelta.comp (measurable_id.prodMk measurable_const)
    have hlp : MemLp (fun u => Theta u ω - Eta u ω) 2 T :=
      (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hsq
    exact hlp.norm.integrable (by norm_num)
  have hThetaSection : ∀ ω : Ω, Integrable (fun u => ‖Theta u ω‖ ^ 2) T :=
    integrableOn_filteredField_norm_sq Theta hTheta K hK hThetaBound
  have hEtaSection : ∀ ω : Ω, Integrable (fun u => ‖Eta u ω‖ ^ 2) T :=
    integrableOn_filteredField_norm_sq Eta hEta K hK hEtaBound
  have hSection : ∀ ω : Ω,
      |filteredFieldEnergy (a := a) (b := b) Theta ω - filteredFieldEnergy (a := a) (b := b) Eta ω| ≤
        (2 * K) * ∫ u, d (u, ω) ∂T := by
    intro ω
    have hsub := (hThetaSection ω).sub (hEtaSection ω)
    have hdom := (hdSection ω).const_mul (2 * K)
    calc
      |filteredFieldEnergy (a := a) (b := b) Theta ω - filteredFieldEnergy (a := a) (b := b) Eta ω| =
          ‖∫ u, (‖Theta u ω‖ ^ 2 - ‖Eta u ω‖ ^ 2) ∂T‖ := by
        rw [integral_sub (hThetaSection ω) (hEtaSection ω), Real.norm_eq_abs]
        rfl
      _ ≤ ∫ u, ‖‖Theta u ω‖ ^ 2 - ‖Eta u ω‖ ^ 2‖ ∂T :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ u, (2 * K) * d (u, ω) ∂T := by
        apply integral_mono_ae hsub.norm hdom
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        rw [Real.norm_eq_abs]
        exact abs_norm_sq_sub_norm_sq_le _ _ K (hThetaBound u hu ω) (hEtaBound u hu ω)
      _ = (2 * K) * ∫ u, d (u, ω) ∂T := integral_const_mul _ _
  have hEnergyTheta : Integrable (filteredFieldEnergy (a := a) (b := b) Theta) P :=
    integrable_filteredFieldEnergy hab μ Theta hTheta K hK hThetaBound
  have hEnergyEta : Integrable (filteredFieldEnergy (a := a) (b := b) Eta) P :=
    integrable_filteredFieldEnergy hab μ Eta hEta K hK hEtaBound
  have hEnergySub : Integrable
      (fun ω => |filteredFieldEnergy (a := a) (b := b) Theta ω - filteredFieldEnergy (a := a) (b := b) Eta ω|) P :=
    (hEnergyTheta.sub hEnergyEta).abs
  have hIntegrated :
      (∫ ω, |filteredFieldEnergy (a := a) (b := b) Theta ω - filteredFieldEnergy (a := a) (b := b) Eta ω| ∂P) ≤
        (2 * K) * ∫ z, d z ∂T.prod P := by
    calc
      (∫ ω, |filteredFieldEnergy (a := a) (b := b) Theta ω - filteredFieldEnergy (a := a) (b := b) Eta ω| ∂P) ≤
          ∫ ω, (2 * K) * ∫ u, d (u, ω) ∂T ∂P :=
        integral_mono_ae hEnergySub (hd.integral_prod_right.const_mul (2 * K))
          (Filter.Eventually.of_forall hSection)
      _ = (2 * K) * ∫ z, d z ∂T.prod P := by
        rw [integral_const_mul, ← integral_prod_symm d hd]
  have hMass : (T.prod P).real univ = b - a := by
    rw [← univ_prod_univ, measureReal_prod_prod, measureReal_restrict_apply_univ,
      Real.volume_real_Icc_of_le hab]
    simp [P]
  have hCS : (∫ z, d z ∂T.prod P) ≤
      Real.sqrt (b - a) * Real.sqrt (∫ z, d z ^ 2 ∂T.prod P) := by
    have hconst : MemLp (fun _ : ℝ × Ω => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ))
        (T.prod P) := memLp_const 1
    have hdReal : MemLp d (ENNReal.ofReal (2 : ℝ)) (T.prod P) := by
      simpa using hdLp
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall (fun _ : ℝ × Ω => (by norm_num : (0 : ℝ) ≤ 1)))
      (Filter.Eventually.of_forall (fun z : ℝ × Ω => norm_nonneg (Theta z.1 z.2 - Eta z.1 z.2)))
      hconst hdReal
    simpa only [one_mul, Real.one_rpow, one_pow, integral_const, smul_eq_mul, mul_one,
      hMass, Real.rpow_two, ← Real.sqrt_eq_rpow] using h
  calc
    (∫ ω, |filteredFieldEnergy (a := a) (b := b) Theta ω - filteredFieldEnergy (a := a) (b := b) Eta ω| ∂P) ≤
        (2 * K) * ∫ z, d z ∂T.prod P := hIntegrated
    _ ≤ (2 * K) * (Real.sqrt (b - a) * Real.sqrt (∫ z, d z ^ 2 ∂T.prod P)) :=
      mul_le_mul_of_nonneg_left hCS hTwoK
    _ = 2 * K * Real.sqrt (b - a) * Real.sqrt (∫ z, d z ^ 2 ∂T.prod P) := by
      simp only [mul_assoc]

end SqrtDiffusion.Diffusion
