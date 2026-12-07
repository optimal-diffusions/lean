import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLSharpRow
import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLSharpProduct
import SqrtDiffusion.Algorithm.NovemberPaperKLActualAssembly

/-! The sharper, all-confidence cost clause for the same auxiliary
sampler used by the KL theorem. Expected query count is linear in its
true schedule length; the confidence penalty is additive, not multiplied
by either cap, clock length, ambient dimension or intrinsic dimension. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Simulation SqrtDiffusion.Algorithm.Execution
open scoped ENNReal NNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
open CCDR
variable {d k R n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem paidFiniteFORS_sharp_exp_cost (uInit : ℝ) (clock : Fin k → ℝ × ℝ)
    (score : ℝ → V → V) :
    (∫⁻ w : FullTape d k R n, ((ScoreProgram.run score (paidFiniteFORS 1 uInit clock w)).2.length : ℝ≥0∞)
      ∂fullTapeLaw d k R n 1) ≤ ENNReal.ofReal ((k:ℝ)*sharpRowMean) := by
  let ν := Measure.pi (fun _ : Fin R => attemptLaw d n 1)
  let P := Measure.pi (fun _ : Fin k => ν)
  let b := rowTapeCost (d:=d) (R:=R) (n:=n)
  have hb : Measurable b := rowTapeCost_measurable _ _ _
  let B := fun rows : Fin k → Fin R → AttemptTape d n => ∑ i, b (rows i)
  have hB : Measurable B := by dsimp only [B]; fun_prop
  have hp : MeasurePreserving Prod.snd (fullTapeLaw d k R n 1) P := measurePreserving_snd
  calc
    _ ≤ ∫⁻ w, (B w.2 : ℝ≥0∞) ∂fullTapeLaw d k R n 1 := by
      apply lintegral_mono_ae
      filter_upwards [paidFiniteFORS_calls_firstZero_ae d k R n uInit clock] with w hw
      exact_mod_cast hw.run_length score
    _ = (k:ℝ≥0∞) * ∫⁻ w, (b w : ℝ≥0∞) ∂ν := by
      rw [hp.lintegral_comp (show Measurable (fun a => (B a:ℝ≥0∞)) by fun_prop)]
      exact iidPaidBudget_mean ν b hb k
    _ ≤ (k:ℝ≥0∞)*ENNReal.ofReal sharpRowMean := mul_le_mul_right (rowTapeCost_mean_bound d R n) _
    _ = _ := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg k),ENNReal.ofReal_natCast]

theorem paidFiniteFORS_sharp_cost_tail (uInit : ℝ) (clock : Fin k → ℝ × ℝ)
    (score : ℝ → V → V) (t : ℝ) :
    (fullTapeLaw d k R n 1)
      {w | (sharpRowExpCoeff*(k:ℝ)+t)/poissonPaidRate <
        ((ScoreProgram.run score (paidFiniteFORS 1 uInit clock w)).2.length : ℝ)} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  let ν := Measure.pi (fun _ : Fin R => attemptLaw d n 1)
  let P := Measure.pi (fun _ : Fin k => ν)
  let b := rowTapeCost (d:=d) (R:=R) (n:=n)
  have hb : Measurable b := rowTapeCost_measurable _ _ _
  let B := fun rows : Fin k → Fin R → AttemptTape d n => ∑ i, b (rows i)
  have hB : Measurable B := by dsimp only [B]; fun_prop
  let M := (sharpRowExpCoeff*(k:ℝ)+t)/poissonPaidRate
  have hp : MeasurePreserving Prod.snd (fullTapeLaw d k R n 1) P := measurePreserving_snd
  let A := {rows | M < (B rows:ℝ)}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  calc
    _ ≤ (fullTapeLaw d k R n 1) (Prod.snd ⁻¹' A) := by
      apply measure_mono_ae
      filter_upwards [paidFiniteFORS_calls_firstZero_ae d k R n uInit clock] with w hw
      intro hh
      exact lt_of_lt_of_le hh (by exact_mod_cast hw.run_length score)
    _ = P A := hp.measure_preimage hA.nullMeasurableSet
    _ ≤ _ := iidPaidBudget_tail ν b hb poissonPaidRate_pos (rowTapeCost_exp_bound d R n) k t

/-- One fixed constant works for expectation and every confidence level,
independently of the dimension, tolerance or admissible input. -/
def sharpAuxQueryCoeff (C : ℝ) : ℝ :=
  max ((4*C+1)*sharpRowMean) (max ((4*C+1)*sharpRowExpCoeff/poissonPaidRate) (1/poissonPaidRate))

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS

namespace SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
open CCDR CappedFORS
variable {d : ℕ} (X : PaperPhysicalInput d)
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Full cost accuracy of the CCDR fallback itself at manuscript grid shape.
The bounds hold even for a score with no regularity, using measurable
domination by a random variable on the very same product tape. -/
theorem paperFORSProgram_sharp_cost (C : ℝ) (hC : 1≤C) (score : ℝ → V → V) :
    let Q := X.ds*X.L^2+X.L^3
    let K := sharpAuxQueryCoeff C
    (∫⁻ w, ((ScoreProgram.run score (X.paperFORSProgram C w)).2.length : ℝ≥0∞) ∂X.paperFORSLaw C) ≤
      ENNReal.ofReal (K*Q) ∧
    ∀ ζ : ℝ, 0<ζ → (X.paperFORSLaw C)
      {w | K*(Q+Real.log (1/ζ)) < ((ScoreProgram.run score (X.paperFORSProgram C w)).2.length : ℝ)} ≤
        ENNReal.ofReal ζ := by
  intro Q K
  let k := X.paperFORSCount C
  let c := 4*C+1
  have hk : (k:ℝ) ≤ c*Q := X.fors_count_query_shape hC
  have hc : 0<c := by dsimp only [c]; linarith only [hC]
  have hQ : 0≤Q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.cast_nonneg k)) (lt_of_le_of_lt hk (mul_neg_of_pos_of_neg hc h))
  have hKmean : c*sharpRowMean≤K := le_max_left _ _
  have hKexp : c*sharpRowExpCoeff/poissonPaidRate≤K := (le_max_left _ _).trans (le_max_right _ _)
  have hKt : 1/poissonPaidRate≤K := (le_max_right _ _).trans (le_max_right _ _)
  have hrate := poissonPaidRate_pos
  constructor
  · refine (paidFiniteFORS_sharp_exp_cost X.a (fun i : Fin k=>X.paperFORSClock C i.val) score).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      (k:ℝ)*sharpRowMean ≤ (c*Q)*sharpRowMean := mul_le_mul_of_nonneg_right hk sharpRowMean_pos.le
      _ = (c*sharpRowMean)*Q := by ring
      _ ≤ K*Q := mul_le_mul_of_nonneg_right hKmean hQ
  · intro ζ hζ
    by_cases he : ζ≤1
    · let t := Real.log (1/ζ)
      have ht : 0≤t := Real.log_nonneg ((one_le_div hζ).mpr he)
      have hbase := paidFiniteFORS_sharp_cost_tail (d:=d) (R:=X.paperFORSOuter C) (n:=X.paperFORSInner C)
        X.a (fun i : Fin k=>X.paperFORSClock C i.val) score t
      have hdst : (sharpRowExpCoeff*(k:ℝ)+t)/poissonPaidRate≤K*(Q+t) := by
        rw [add_div,mul_add]
        apply add_le_add
        · calc
            _ ≤ sharpRowExpCoeff*(c*Q)/poissonPaidRate := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk sharpRowExpCoeff_pos.le) hrate.le
            _ = (c*sharpRowExpCoeff/poissonPaidRate)*Q := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hKexp hQ
        · simpa only [one_div,div_eq_inv_mul,mul_one] using mul_le_mul_of_nonneg_right hKt ht
      have hexp : Real.exp (-t)=ζ := by
        dsimp only [t]
        rw [one_div,Real.log_inv,neg_neg,Real.exp_log hζ]
      exact (measure_mono fun _ hh => hdst.trans_lt hh).trans (hexp ▸ hbase)
    · exact (prob_le_one).trans ((show (1:ℝ≥0∞)=ENNReal.ofReal 1 by simp) ▸
        ENNReal.ofReal_le_ofReal (le_of_not_ge he))

end SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
