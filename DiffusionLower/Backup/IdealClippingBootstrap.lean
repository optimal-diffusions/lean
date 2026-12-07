import DiffusionLower.Backup.IdealClippingConditional

/-! # Conditional closure of the actual ideal clipping error
C3 of the independently reviewed contract. All estimates precede integration
in the starting state, and both RN orientations are the actual ones. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace DiffusionLower.Backup
variable {d : ℕ}

/-- The source tail bound, converted only after proving both actual integrals finite. -/
theorem idealClippingError_le_proposalMoment (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta B ell : ℝ} (ht : 0 < t) (hd : 0 < delta)
    (hB : 0 ≤ B) (hell : 0 ≤ ell) (y : Euc d)
    (hM : idealClippingMoment π t delta ell y ≠ ∞) :
    (idealClippingError π t delta B ell y).toReal ≤
      2*Real.exp (2*B-2*ell*B)*(∫ x, idealMeanExp π t delta
        (6*ell^2*reverseVariance t delta/t^2) (y,x)
        ∂arcGaussian (idealCenter π t delta y) (reverseVariance t delta)) := by
  obtain ⟨hfi,_hTi,_hE⟩ := idealClipping_tail_integrable π hπ ht hd hB hell y hM
  let q := arcGaussian (idealCenter π t delta y) (reverseVariance t delta)
  let f := fun x => idealMeanExp π t delta (6*ell^2*reverseVariance t delta/t^2) (y,x)
  have hfi' : Integrable f q := hfi
  have hi0 : 0 ≤ ∫ x, f x ∂q := integral_nonneg (fun x => (Real.exp_pos _).le)
  have hb := mul_le_mul_of_nonneg_left (idealWeight_tail_exp π (delta := delta) ht
    (reverseVariance_pos ht hd) hB hell (idealCenter π t delta y) y)
    (show (0:ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2*B)) from bot_le)
  change idealClippingError π t delta B ell y ≤ ENNReal.ofReal (Real.exp (2*B))*
    (ENNReal.ofReal (2*Real.exp (-2*ell*B))*(∫⁻ x, ENNReal.ofReal (f x) ∂q)) at hb
  rw [← ofReal_integral_eq_lintegral_ofReal hfi'
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)] at hb
  have htR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*Real.exp (-2*ell*B)),
    ENNReal.toReal_ofReal hi0] at htR
  convert htR using 1
  have he : Real.exp (2*B-2*ell*B)=Real.exp (2*B)*Real.exp (-2*ell*B) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  ring

/-- The conditional inequality uses the reverse RN orientation nu || rho. -/
theorem idealClippingError_conditional (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta B ell : ℝ} (ht : 0 < t) (hd : 0 < delta)
    (hB : 0 ≤ B) (hell : 2 ≤ ell) (y : Euc d)
    (hM : idealClippingMoment π t delta ell y ≠ ∞) :
    (idealClippingError π t delta B ell y).toReal ≤
      2*Real.exp (4*B-2*ell*B)*Real.sqrt
        ((1+(idealClippingError π t delta B ell y).toReal)*
          (idealClippingMoment π t delta ell y).toReal) := by
  let q := arcGaussian (idealCenter π t delta y) (reverseVariance t delta)
  let ρ := reverseKernel π t delta y
  let ν := idealClippedKernel π t delta B y
  let f := fun x => idealMeanExp π t delta (6*ell^2*reverseVariance t delta/t^2) (y,x)
  let E := (idealClippingError π t delta B ell y).toReal
  let M := (idealClippingMoment π t delta ell y).toReal
  let h := idealClippedPotential π t delta B y
  let := reverseKernel_isMarkov π ht hd
  let := idealClippedKernel_isMarkov π hπ ht hd hB
  obtain ⟨_hE,_hac,hνρ,_hif,_hir,_hRN,hRNR⟩ :=
    idealClipping_row_rnSquare π hπ ht hd hB hell y hM
  have hf : Measurable f := (measurable_idealMeanExp π t delta _).comp
    (measurable_const.prodMk measurable_id)
  have hf0 (x : Euc d) : 0 ≤ f x := (Real.exp_pos _).le
  have hsq (x : Euc d) : f x^2 = idealMeanExp π t delta
      (12*ell^2*reverseVariance t delta/t^2) (y,x) := by
    dsimp [f,idealMeanExp]
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have hf2 : Integrable (fun x => f x^2) ρ := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hf.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => sq_nonneg _)).mp
    simpa only [hsq,idealClippingMoment,ρ] using hM
  have hMreal : (∫ x, f x^2 ∂ρ)=M := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => sq_nonneg _) (hf.pow_const 2).aestronglyMeasurable]
    simp only [hsq,M,idealClippingMoment,ρ]
  have hRfin : rnSquare ν ρ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRNR
  obtain ⟨hfν,hcs⟩ := integral_le_sqrt_rnSquare_mul ν ρ hνρ hRfin hf hf0 hf2
  rw [hMreal] at hcs
  have hRreal : (rnSquare ν ρ).toReal ≤ 1+E := by
    have hb : (rnSquare ν ρ).toReal ≤ (ENNReal.ofReal (1+E)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hRNR
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 1+E)] at hb
  have hcs' : (∫ x, f x ∂ν) ≤ Real.sqrt ((1+E)*M) :=
    hcs.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hRreal ENNReal.toReal_nonneg))
  have hh : Measurable h := (measurable_idealClippedPotential π hπ ht hd B).comp
    (measurable_const.prodMk measurable_id)
  have hν : q.tilted h=ν := (idealClippedKernel_apply π hπ ht hd B y).symm
  have hiν : Integrable f (q.tilted h) := by rw [hν]; exact hfν
  have hbase := (integral_base_le_exp_mul_tilt q hh hB
    (idealClippedPotential_bound π ht hB y) hf hf0 hiν).2
  rw [hν] at hbase
  have he := idealClippingError_le_proposalMoment π hπ ht hd hB (by linarith) y hM
  change E ≤ 2*Real.exp (2*B-2*ell*B)*(∫ x, f x ∂q) at he
  calc
    E ≤ 2*Real.exp (2*B-2*ell*B)*(Real.exp (2*B)*Real.sqrt ((1+E)*M)) :=
      he.trans (mul_le_mul_of_nonneg_left
        (hbase.trans (mul_le_mul_of_nonneg_left hcs' (Real.exp_pos _).le)) (by positivity))
    _ = _ := by
      have hexp : Real.exp (2*B-2*ell*B)*Real.exp (2*B)=Real.exp (4*B-2*ell*B) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        _ = 2*(Real.exp (2*B-2*ell*B)*Real.exp (2*B))*Real.sqrt ((1+E)*M) := by ring
        _ = _ := by rw [hexp]

def idealClippingF (π : Measure (Euc d)) (t delta B ell : ℝ) (y : Euc d) : ℝ :=
  4*Real.exp (8*B-4*ell*B)*(idealClippingMoment π t delta ell y).toReal

def idealClippingMajorant (π : Measure (Euc d)) (t delta B ell : ℝ) (y : Euc d) : ℝ :=
  Real.sqrt (idealClippingF π t delta B ell y)+idealClippingF π t delta B ell y

/-- Close pointwise before averaging, with no state-dependent qualitative constant. -/
theorem idealClippingError_le_majorant (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta B ell : ℝ} (ht : 0 < t) (hd : 0 < delta)
    (hB : 0 ≤ B) (hell : 2 ≤ ell) (y : Euc d)
    (hM : idealClippingMoment π t delta ell y ≠ ∞) :
    (idealClippingError π t delta B ell y).toReal ≤ idealClippingMajorant π t delta B ell y := by
  have hb := nonnegative_sqrt_bootstrap ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (by positivity : 0 ≤ 2*Real.exp (4*B-2*ell*B))
    (idealClippingError_conditional π hπ ht hd hB hell y hM)
  have he : (2*Real.exp (4*B-2*ell*B))^2*(idealClippingMoment π t delta ell y).toReal =
      idealClippingF π t delta B ell y := by
    unfold idealClippingF
    rw [mul_pow,show (2:ℝ)^2=4 by norm_num,show Real.exp (4*B-2*ell*B)^2=
      Real.exp (8*B-4*ell*B) by rw [sq,← Real.exp_add]; congr 1; ring]
  simpa only [he,idealClippingMajorant] using hb

/-- Genuine conditional KL bound from the actual forward RN square. -/
theorem idealClipping_kl_le_error (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta B ell : ℝ} (ht : 0 < t) (hd : 0 < delta)
    (hB : 0 ≤ B) (hell : 2 ≤ ell) (y : Euc d)
    (hM : idealClippingMoment π t delta ell y ≠ ∞) :
    klDiv (reverseKernel π t delta y) (idealClippedKernel π t delta B y) ≤
      ENNReal.ofReal ((idealClippingError π t delta B ell y).toReal) := by
  let := reverseKernel_isMarkov π ht hd
  let := idealClippedKernel_isMarkov π hπ ht hd hB
  obtain ⟨_hE,hac,_hacR,_hif,_hir,hRN,_hRNR⟩ :=
    idealClipping_row_rnSquare π hπ ht hd hB hell y hM
  have hexp := Real.add_one_le_exp ((idealClippingError π t delta B ell y).toReal)
  have hD := hRN.trans (ENNReal.ofReal_le_ofReal (by linarith :
    1+(idealClippingError π t delta B ell y).toReal ≤
      Real.exp ((idealClippingError π t delta B ell y).toReal)))
  have hb := SqrtDiffusion.Algorithm.V3KL.klDiv_le_two_mul_add_of_rnSquare_le
    (reverseKernel π t delta y) (reverseKernel π t delta y) (idealClippedKernel π t delta B y)
    0 ((idealClippingError π t delta B ell y).toReal)
    (by simp) (by simp) hac hD
  simpa only [mul_zero,zero_add] using hb

end DiffusionLower.Backup
