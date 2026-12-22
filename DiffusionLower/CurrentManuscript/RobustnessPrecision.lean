import DiffusionLower.CurrentManuscript.PublicRobustness

/-! Every fixed exponential precision range is contained in a fixed logarithmic matching range. -/

noncomputable section
namespace DiffusionLower.CurrentManuscript.PublicPolicy
open SqrtDiffusion.CurrentMatching

theorem matchingLog_ge_two {d : ℕ} (hd : 1 ≤ d) {δ ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1/16) :
    2 ≤ Real.log ((d:ℝ)/(δ*ε)) := by
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hratio : (16:ℝ) ≤ (d:ℝ)/(δ*ε) := by
    apply (le_div_iff₀ (by positivity : 0 < δ*ε)).mpr
    have hδε : δ*ε ≤ 1/16 := (mul_le_mul_of_nonneg_right hδ' hε.le).trans (by simpa using hε')
    linarith
  have hexp : Real.exp 2 ≤ 16 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
  have hh := Real.log_le_log (Real.exp_pos 2) (hexp.trans hratio)
  simpa only [Real.log_exp] using hh

theorem log_precision_polynomial {a A : ℝ} (ha : 0 < a) (_hA : 0 ≤ A) :
    ∃ p : ℝ, 0 < p ∧ ∀ (L ε B : ℝ), 2 ≤ L → 0 < ε → 0 < B →
      -Real.log ε ≤ L → B ≤ Real.exp (L^A) →
      Real.log (Real.exp 1*B/(a*ε)) ≤ L^p := by
  let C := 3+max 0 (-Real.log a)
  obtain ⟨n,hn⟩ := exists_nat_ge C
  let b := max A 1
  let p := b+n
  have hb : 1 ≤ b := le_max_right _ _
  have hp : 0 < p := by dsimp [p]; positivity
  refine ⟨p,hp,?_⟩
  intro L ε B hL hε hB hεlog hBbound
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlogB : Real.log B ≤ L^A := by
    have hh := Real.log_le_log hB hBbound
    rwa [Real.log_exp] at hh
  have hLb : L ≤ L^b := Real.self_le_rpow_of_one_le hL1 hb
  have hA' : L^A ≤ L^b := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hLb1 : 1 ≤ L^b := hL1.trans hLb
  have hmax : -Real.log a ≤ max 0 (-Real.log a) := le_max_right _ _
  have hraw : Real.log (Real.exp 1*B/(a*ε)) ≤ C*L^b := by
    rw [Real.log_div (mul_pos (Real.exp_pos _) hB).ne' (mul_pos ha hε).ne',
      Real.log_mul (Real.exp_pos _).ne' hB.ne',Real.log_mul ha.ne' hε.ne',Real.log_exp]
    have hmul := mul_nonneg (le_max_left (0:ℝ) (-Real.log a)) (sub_nonneg.mpr hLb1)
    dsimp [C]
    nlinarith
  have hnPow : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (le_of_lt n.lt_two_pow_self)
  have hCL : C ≤ L^n := hn.trans (hnPow.trans (pow_le_pow_left₀ (by norm_num) hL n))
  calc
    _ ≤ C*L^b := hraw
    _ ≤ L^n*L^b := mul_le_mul_of_nonneg_right hCL (Real.rpow_nonneg hL0.le _)
    _ = L^p := by rw [← Real.rpow_natCast,← Real.rpow_add hL0]; congr 1; dsimp [p]; ring

theorem robustness_precision_matching_range {C₀ A : ℝ} (hC : 0 < C₀) (hA : 0 ≤ A) :
    ∃ p : ℝ, 0 < p ∧ ∀ (d : ℕ) (δ ε B : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 →
      0 < ε → ε ≤ 1/16 → 0 < B →
      let L := Real.log ((d:ℝ)/(δ*ε))
      B ≤ Real.exp (L^A) →
      min (d:ℝ) (Real.log (Real.exp 1*B/(robustnessScale C₀*ε))) ≤ L^p := by
  obtain ⟨p,hp,h⟩ := log_precision_polynomial (robustnessScale_pos hC) hA
  refine ⟨p,hp,?_⟩
  intro d δ ε B hd hδ hδ' hε hε' hB L hBbound
  apply (min_le_right _ _).trans
  apply h L ε B (matchingLog_ge_two hd hδ hδ' hε hε') hε hB _ hBbound
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hD : 0 ≤ Real.log ((d:ℝ)/δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  dsimp [L]
  rw [show (d:ℝ)/(δ*ε)=((d:ℝ)/δ)/ε by ring,Real.log_div (div_pos hd0 hδ).ne' hε.ne']
  linarith

end DiffusionLower.CurrentManuscript.PublicPolicy
