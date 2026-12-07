import DiffusionLower.Reduction.FirstQuery
import DiffusionLower.Ambiguity.TwoGaussiansTail
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Literal first-query constants and original-scale point priors

The two atoms are exactly `±sqrt(delta)e₁`, so the construction includes
ambient dimension one. Their private-event probabilities are the actual
standard Gaussian CDF at one.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace DiffusionLower

variable {d : ℕ}

namespace TwoGaussians

/-- An elementary integral estimate, stronger than the CDF bound needed by the
printed TV lemma. Its margin also suffices for the printed KL cutoff through
the existing Pinsker inequality. -/
theorem normalCDF_one_gt_thirteen_sixteenths : (13 : ℝ) / 16 < normalCDF 1 := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hslt : Real.sqrt (2 * Real.pi) < (8 : ℝ) / 3 := by
    apply (Real.sqrt_lt' (by norm_num)).2
    nlinarith [Real.pi_lt_d2]
  have hinv : (3 : ℝ) / 8 < (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h := one_div_lt_one_div_of_lt hs hslt
    rw [show (1 : ℝ) / (8 / 3) = 3 / 8 by norm_num] at h
    simpa only [one_div] using h
  have hp : (∫ x in (0 : ℝ)..1, (1 - x ^ 2 / 2)) = (5 : ℝ) / 6 := by
    have hi : IntervalIntegrable (fun x : ℝ => x ^ 2 / 2) volume 0 1 :=
      (by fun_prop : Continuous (fun x : ℝ => x ^ 2 / 2)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub (intervalIntegrable_const)
      hi, intervalIntegral.integral_div]
    norm_num [intervalIntegral.integral_const, integral_pow]
  have hi := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
    (show IntervalIntegrable (fun x : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * (1 - x ^ 2 / 2)) volume 0 1 from
      (by fun_prop : Continuous (fun x : ℝ =>
        (Real.sqrt (2 * Real.pi))⁻¹ * (1 - x ^ 2 / 2))).intervalIntegrable 0 1)
    ((integrable_gaussianPDFReal 0 1).intervalIntegrable (a := 0) (b := 1))
    (fun x (_hx : x ∈ Icc (0 : ℝ) 1) => show
      (Real.sqrt (2 * Real.pi))⁻¹ * (1 - x ^ 2 / 2) ≤ gaussianPDFReal 0 1 x from by
      have he : 1 - x ^ 2 / 2 ≤ Real.exp (-(x ^ 2) / 2) := by
        linarith [Real.add_one_le_exp (-(x ^ 2) / 2)]
      simpa only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero] using
        mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹))
  rw [intervalIntegral.integral_const_mul, hp] at hi
  rw [normalCDF_primitive, normalCDF_zero]
  nlinarith

theorem normalCDF_one_gt_three_quarters : (3 : ℝ) / 4 < normalCDF 1 := by
  linarith [normalCDF_one_gt_thirteen_sixteenths]

end TwoGaussians

/-- The literal point prior's atom in the first-query experiment. -/
noncomputable def literalSignPoint {d : ℕ} (hd : 0 < d) (δ : ℝ) (s : Bool) : Euc d :=
  TwoGaussians.shift d hd δ (sgn s)

/-- The strict private halfspace on the hidden side. -/
def literalSignEvent {d : ℕ} (hd : 0 < d) (s : Bool) : Set (Euc d) :=
  {x | 0 < sgn s * x ⟨0, hd⟩}

theorem measurableSet_literalSignEvent {d : ℕ} (hd : 0 < d) (s : Bool) :
    MeasurableSet (literalSignEvent hd s) :=
  measurableSet_lt measurable_const (by fun_prop)

theorem literalSignEvent_disjoint {d : ℕ} (hd : 0 < d) (x : Euc d) :
    ¬ (x ∈ literalSignEvent hd true ∧ x ∈ literalSignEvent hd false) := by
  rintro ⟨h₁, h₂⟩
  simp [literalSignEvent, sgn] at h₁ h₂
  linarith

theorem norm_literalSignPoint_sq {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 ≤ δ) (s : Bool) :
    ‖literalSignPoint hd δ s‖ ^ 2 = δ := by
  rw [literalSignPoint, TwoGaussians.norm_shift_sq' hd hδ]
  have h := sgn_sq s
  nlinarith

/-- Exact-score admissible input, valid also in ambient dimension one and at
advertised score tolerance zero. -/
noncomputable def literalSignInput {d : ℕ} (hd : 0 < d) {D δ esc : ℝ}
    (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (s : Bool) : Input d D δ esc where
  prior := Measure.dirac (literalSignPoint hd δ s)
  field := pointField (literalSignPoint hd δ s)
  prior_ok := by
    apply isAdmissiblePrior_dirac hδ hD
    rw [norm_literalSignPoint_sq hd hδ.le]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  field_ok := isAdmissibleField_pointField hδ _

/-- The actual private-event mass for each literal source atom. -/
theorem target_literalSignEvent {d : ℕ} (hd : 0 < d) {δ : ℝ}
    (hδ : 0 < δ) (s : Bool) :
    (smoothed (Measure.dirac (literalSignPoint hd δ s)) δ).real
      (literalSignEvent hd s) = TwoGaussians.normalCDF 1 := by
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  let _ : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num)
  rw [smoothed_dirac, map_measureReal_apply (by fun_prop)
    (measurableSet_literalSignEvent hd s)]
  cases s with
  | false =>
    have hp : (fun g : Euc d => literalSignPoint hd δ false + Real.sqrt δ • g) ⁻¹'
        literalSignEvent hd false = (fun g : Euc d => g ⟨0, hd⟩) ⁻¹' Iio 1 := by
      ext g
      simp only [mem_preimage, literalSignEvent, literalSignPoint, TwoGaussians.shift,
        TwoGaussians.firstUnit, sgn, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq,
        PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
        mul_one, mem_Iio]
      constructor <;> intro h <;> nlinarith
    rw [hp, ← map_measureReal_apply (by fun_prop) measurableSet_Iio,
      Ambiguity.stdGaussian_map_coordinate]
    rw [Measure.real, measure_congr (Iio_ae_eq_Iic (μ := gaussianReal 0 1))]
    rw [TwoGaussians.normalCDF, cdf_eq_real]
    rfl
  | true =>
    have hp : (fun g : Euc d => literalSignPoint hd δ true + Real.sqrt δ • g) ⁻¹'
        literalSignEvent hd true = (fun g : Euc d => g ⟨0, hd⟩) ⁻¹' Ioi (-1) := by
      ext g
      simp only [mem_preimage, literalSignEvent, literalSignPoint, TwoGaussians.shift,
        TwoGaussians.firstUnit, sgn, ↓reduceIte, mem_ofPred_eq,
        PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
        mul_one, mem_Ioi]
      constructor <;> intro h <;> nlinarith
    rw [hp, ← map_measureReal_apply (by fun_prop) measurableSet_Ioi,
      Ambiguity.stdGaussian_map_coordinate]
    rw [Measure.real, measure_congr (Ioi_ae_eq_Ici (μ := gaussianReal 0 1))]
    exact TwoGaussians.standardGaussian_Ici_neg 1

/-- The original-scale reference experiment, for any strict CDF gap. -/
theorem first_query_literal_of_gap {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {dstar δ esc εTV : ℝ} (hd : 0 < d) (hdstar : 1 ≤ dstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hterm : TerminatesAS A μ dstar δ esc)
    (hTV : uniformTV A μ dstar δ esc ≤ εTV) {q0 : ℝ} (hq0 : 0 ≤ q0)
    (hgap : q0 / 2 + εTV < TwoGaussians.normalCDF 1 - 1 / 2) :
    ENNReal.ofReal q0 ≤ uniformCount A μ dstar δ esc := by
  classical
  set I : Bool → Input d dstar δ esc := literalSignInput hd hdstar hδ hδ1 with hI
  set ref : Query d → Euc d := (I true).oracle with hrefdef
  set hid : Bool → Query d → Euc d := fun s => (I s).oracle with hiddef
  set W : Bool → Set (Query d) := fun s => {q | hid s q ≠ ref q} with hWdef
  by_contra hcon
  rw [not_le] at hcon
  have hne : uniformCount A μ dstar δ esc ≠ ⊤ := hcon.ne_top
  set qq : ℝ := (uniformCount A μ dstar δ esc).toReal with hqqdef
  have hqq0 : 0 ≤ qq := ENNReal.toReal_nonneg
  have hqq : qq < q0 := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hcon
    rwa [ENNReal.toReal_ofReal hq0] at h
  have hucount : uniformCount A μ dstar δ esc = ENNReal.ofReal qq :=
    (ENNReal.ofReal_toReal hne).symm
  -- hypotheses of the reference-coupling bound
  have hmeasW : ∀ s, MeasurableSet (W s) := by
    intro s
    exact (measurableSet_eq_fun (I s).measurable_oracle (I true).measurable_oracle).compl
  have hagree : ∀ s, ∀ q ∉ W s, hid s q = ref q := by
    intro s q hq
    simpa [hWdef] using hq
  have hρ : ∀ q : Query d, uniformBool {s | q ∈ W s} ≤ ENNReal.ofReal (1 / 2) := by
    intro q
    refine uniformBool_le_half (b := false) ?_
    intro s hs
    cases s with
    | false => rfl
    | true => exact ((hs : hid true q ≠ ref q) rfl).elim
  have hu : ∀ y : Euc d, uniformBool {s | y ∈ literalSignEvent hd s} ≤ ENNReal.ofReal (1 / 2) := by
    intro y
    by_cases hy : y ∈ literalSignEvent hd true
    · refine uniformBool_le_half (b := true) ?_
      intro s hs
      cases s with
      | true => rfl
      | false => exact absurd ⟨hy, hs⟩ (literalSignEvent_disjoint hd y)
    · refine uniformBool_le_half (b := false) ?_
      intro s hs
      cases s with
      | false => rfl
      | true => exact absurd hs hy
  have hbound : ENNReal.ofReal (1 / 2) * A.expectedCount ref μ + ENNReal.ofReal (1 / 2)
      ≤ ENNReal.ofReal (qq / 2 + 1 / 2) := by
    have hcnt : A.expectedCount ref μ ≤ ENNReal.ofReal qq := by
      rw [← hucount]
      exact expectedCount_le_uniformCount A μ dstar δ esc (I true)
    calc ENNReal.ofReal (1 / 2) * A.expectedCount ref μ + ENNReal.ofReal (1 / 2)
        ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal qq + ENNReal.ofReal (1 / 2) := by gcongr
      _ = ENNReal.ofReal (qq / 2 + 1 / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by linarith)
            (by norm_num)]
          ring_nf
  obtain ⟨c, hc⟩ := A.reference_tv (ν := uniformBool)
    (I true).measurable_oracle
    (measurable_boolFamily _ fun s => (I s).measurable_oracle)
    (measurableSet_boolGraph W hmeasW)
    (measurableSet_boolGraph (literalSignEvent hd) (measurableSet_literalSignEvent hd))
    hagree hρ hu (hterm (I true))
    (fun s => (I s).target) (b := qq / 2 + 1 / 2) (by linarith)
    (fun s => (target_literalSignEvent hd hδ s).symm.le) hbound
  have htvle : SqrtDiffusion.totalVariationDistance ((I c).target) (outputLaw A μ (I c))
      ≤ εTV := le_trans (tv_le_uniformTV A μ dstar δ esc (I c)) hTV
  have : TwoGaussians.normalCDF 1 - (qq / 2 + 1 / 2) ≤ εTV := le_trans hc htvle
  linarith


/-- A slightly stronger TV range, useful for the literal KL cutoff. -/
theorem first_query_literal_tv_three_sixteenths {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc : ℝ} (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hterm : TerminatesAS A μ D δ esc)
    (hTV : uniformTV A μ D δ esc ≤ 3 / 16) :
    ENNReal.ofReal (1 / 4) ≤ uniformCount A μ D δ esc := by
  apply first_query_literal_of_gap A μ hd hD hδ hδ1 hterm hTV (by norm_num)
  linarith [TwoGaussians.normalCDF_one_gt_thirteen_sixteenths]

/-- Literal `lem:first-query`: TV error at most one eighth forces expected
score count at least one quarter, including dimension one and esc=0. -/
theorem first_query_sharp {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc : ℝ} (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (_hesc : 0 ≤ esc) (hterm : TerminatesAS A μ D δ esc)
    (hTV : uniformTV A μ D δ esc ≤ 1 / 8) :
    ENNReal.ofReal (1 / 4) ≤ uniformCount A μ D δ esc := by
  apply first_query_literal_tv_three_sixteenths A μ hd hD hδ hδ1 hterm
  exact hTV.trans (by norm_num)

private theorem sqrt_two_div_eight_lt_three_sixteenths :
    Real.sqrt 2 / 8 < (3 : ℝ) / 16 := by
  have h : Real.sqrt 2 < (3 : ℝ) / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

/-- Literal first-query target-first KL conclusion with the printed cutoff. -/
theorem first_query_sharp_forwardKL {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (_hesc : 0 ≤ esc) (hterm : TerminatesAS A μ D δ esc)
    (hKL : uniformForwardKL A μ D δ esc ≤ ENNReal.ofReal (eps ^ 2))
    (heps : 0 ≤ eps) (heps1 : eps ≤ Real.sqrt 2 / 8) :
    ENNReal.ofReal (1 / 4) ≤ uniformCount A μ D δ esc := by
  have hTV : uniformTV A μ D δ esc ≤ eps := by
    refine Real.iSup_le (fun I => ?_) heps
    have h := SqrtDiffusion.totalVariationDistance_le_sqrt_of_klDiv_le
      I.target (outputLaw A μ I) (eps ^ 2) (by positivity)
      ((forwardKL_le_uniform A μ D δ esc I).trans hKL)
    rwa [Real.sqrt_sq heps] at h
  exact first_query_literal_tv_three_sixteenths A μ hd hD hδ hδ1 hterm
    (hTV.trans (heps1.trans sqrt_two_div_eight_lt_three_sixteenths.le))

/-- Literal first-query output-first KL conclusion with the printed cutoff. -/
theorem first_query_sharp_reverseKL {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (_hesc : 0 ≤ esc) (hterm : TerminatesAS A μ D δ esc)
    (hKL : uniformReverseKL A μ D δ esc ≤ ENNReal.ofReal (eps ^ 2))
    (heps : 0 ≤ eps) (heps1 : eps ≤ Real.sqrt 2 / 8) :
    ENNReal.ofReal (1 / 4) ≤ uniformCount A μ D δ esc := by
  have hTV : uniformTV A μ D δ esc ≤ eps := by
    refine Real.iSup_le (fun I => ?_) heps
    have h := SqrtDiffusion.totalVariationDistance_le_sqrt_of_klDiv_le
      (outputLaw A μ I) I.target (eps ^ 2) (by positivity)
      ((reverseKL_le_uniform A μ D δ esc I).trans hKL)
    rw [Real.sqrt_sq heps] at h
    rwa [SqrtDiffusion.totalVariationDistance_comm]
  exact first_query_literal_tv_three_sixteenths A μ hd hD hδ hδ1 hterm
    (hTV.trans (heps1.trans sqrt_two_div_eight_lt_three_sixteenths.le))

end DiffusionLower
