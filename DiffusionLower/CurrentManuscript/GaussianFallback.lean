import SqrtDiffusion.CurrentMatching.GaussianShiftTargets
import SqrtDiffusion.CurrentMatching.GaussianLipschitz
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! The sharp half-error shift-one pair used when the tail logarithmic span is bounded. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DiffusionLower.CurrentManuscript
open SqrtDiffusion.CurrentMatching.GaussianShift

theorem gaussian_shift_sharp_pointwise {d : ℕ} (hd : 1 ≤ d) {m esc : ℝ} (v : ℝ≥0)
    (he : 0 ≤ esc) (hm : m^2 ≤ 4*esc^2*(v:ℝ)) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    Real.sqrt t*‖field hd 0 v t x-exactScore (prior hd m v) t x‖ ≤ esc := by
  apply (sq_le_sq₀ (by positivity) he).mp
  rw [mul_pow,Real.sq_sqrt ht.le]
  have hh := normalized_error_bound hd m (2*esc) v (by nlinarith [hm]) ht x
  nlinarith [hh]

def sharpGaussianInput {d : ℕ} (hd : 1 ≤ d) {δ m esc : ℝ} (v : ℝ≥0)
    (hδ : 0 < δ) (he : 0 ≤ esc) (hm : m^2 ≤ 4*esc^2*(v:ℝ))
    (hmom : (v:ℝ)+m^2 ≤ d) : Input d d δ esc where
  prior := prior hd m v
  field := field hd 0 v
  prior_ok := prior_admissible hd δ m v hmom
  field_ok := by
    refine ⟨field_measurable hd 0 v,fun t ht => ?_⟩
    let := isProbabilityMeasure_smoothed (prior hd m v) t
    have ht0 := hδ.trans_le ht
    have hbound (x : Euc d) : ‖field hd 0 v t x-exactScore (prior hd m v) t x‖^2 ≤ esc^2/t := by
      have hh := (sq_le_sq₀ (by positivity) he).mpr (gaussian_shift_sharp_pointwise hd v he hm ht0 x)
      rw [mul_pow,Real.sq_sqrt ht0.le] at hh
      exact (le_div_iff₀ ht0).mpr (by nlinarith [hh])
    have hi : (∫⁻ x, ENNReal.ofReal (‖field hd 0 v t x-exactScore (prior hd m v) t x‖^2)
        ∂smoothed (prior hd m v) t) ≤ ENNReal.ofReal (esc^2/t) := by
      calc
        _ ≤ ∫⁻ _ : Euc d, ENNReal.ofReal (esc^2/t) ∂smoothed (prior hd m v) t :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hbound x)
        _ = _ := by simp
    apply (mul_le_mul' le_rfl hi).trans_eq
    rw [← ENNReal.ofReal_mul ht0.le]
    congr 1
    field_simp

theorem sharpGaussianInput_pointwise {d : ℕ} (hd : 1 ≤ d) {δ m esc : ℝ} (v : ℝ≥0)
    (hδ : 0 < δ) (he : 0 ≤ esc) (hm : m^2 ≤ 4*esc^2*(v:ℝ))
    (hmom : (v:ℝ)+m^2 ≤ d) : AllTimePointwiseScore (sharpGaussianInput hd v hδ he hm hmom) :=
  fun _ ht x => gaussian_shift_sharp_pointwise hd v he hm ht x

theorem sharpGaussianInput_target {d : ℕ} (hd : 1 ≤ d) {δ m esc : ℝ} (v : ℝ≥0)
    (hδ : 0 < δ) (he : 0 ≤ esc) (hm : m^2 ≤ 4*esc^2*(v:ℝ))
    (hmom : (v:ℝ)+m^2 ≤ d) :
    (sharpGaussianInput hd v hδ he hm hmom).target=smoothed (prior hd m v) δ := rfl

theorem sharpGaussianInput_positiveOutput {d : ℕ} (hd : 1 ≤ d) {δ m esc : ℝ} (v : ℝ≥0)
    (hδ : 0 < δ) (he : 0 ≤ esc) (hm : m^2 ≤ 4*esc^2*(v:ℝ))
    (hmom : (v:ℝ)+m^2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) :
    positiveOutput A μ (sharpGaussianInput hd v hδ he hm hmom)=
      μ.map (A.result (fun q : PositiveQuery d => field hd 0 v q.val.1 q.val.2)) := rfl

theorem sharpGaussianInput_both {d : ℕ} (hd : 1 ≤ d) {δ m esc C : ℝ} (v : ℝ≥0)
    (hδ : 0 < δ) (he : 0 ≤ esc) (hm : m^2 ≤ 4*esc^2*(v:ℝ))
    (hmom : (v:ℝ)+m^2 ≤ d) (hC : 1 ≤ C) :
    sharpGaussianInput hd v hδ he hm hmom ∈ allTimeBothScoresClass d d δ esc C := by
  refine ⟨allTimePointwise_implies_scoreError _ he (sharpGaussianInput_pointwise hd v hδ he hm hmom),?_⟩
  intro t ht x y
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hcoef : t⁻¹ ≤ C*((d:ℝ)/t+(d:ℝ)*δ/t^2) := by
    have hdt : t⁻¹ ≤ (d:ℝ)/t := by rw [← one_div]; exact div_le_div_of_nonneg_right hdR ht.le
    have hsum : (d:ℝ)/t ≤ (d:ℝ)/t+(d:ℝ)*δ/t^2 := le_add_of_nonneg_right (by positivity)
    exact hdt.trans (hsum.trans (le_mul_of_one_le_left (by positivity) hC))
  constructor
  · exact (exactScore_lipschitz hd m v ht x y).trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  · exact (field_lipschitz hd 0 v ht x y).trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

theorem gaussian_shift_one_common_constant : (1:ℝ)/10 < DiffusionLower.TwoGaussians.centralDensity/Real.sqrt 3 := by
  let a := Real.exp ((1:ℝ)/2)
  have ha : 0 < a := Real.exp_pos _
  have ha2 : a^2=Real.exp 1 := by dsimp [a]; rw [← Real.exp_nat_mul]; norm_num
  have ha' : a < 2 := by nlinarith [Real.exp_one_lt_three]
  have hneg : (1:ℝ)/2 < Real.exp (-1/2) := by
    have he : Real.exp (-1/2)=a⁻¹ := by dsimp [a]; rw [← Real.exp_neg]; congr 1; ring
    rw [he,← one_div]
    exact (div_lt_div_iff₀ (by norm_num : (0:ℝ)<2) ha).mpr (by linarith)
  let b := Real.sqrt (2*Real.pi)*Real.sqrt 3
  have hb : 0 < b := by dsimp [b]; positivity
  have hb5 : b ≤ 5 := by
    have hb2 : b^2=6*Real.pi := by dsimp [b]; rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num)]; ring
    nlinarith [Real.pi_lt_four]
  unfold DiffusionLower.TwoGaussians.centralDensity
  change (1:ℝ)/10 < (Real.sqrt (2*Real.pi))⁻¹*Real.exp (-1/2)/Real.sqrt 3
  have he : (Real.sqrt (2*Real.pi))⁻¹*Real.exp (-1/2)/Real.sqrt 3=Real.exp (-1/2)/b := by
    dsimp [b]
    field_simp
  rw [he]
  apply (lt_div_iff₀ hb).mpr
  nlinarith

end DiffusionLower.CurrentManuscript
