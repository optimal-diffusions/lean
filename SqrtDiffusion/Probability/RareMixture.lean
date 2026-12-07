import SqrtDiffusion.Probability.HellingerSingular
import SqrtDiffusion.Probability.RareMixtureAlgebra
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Rare-mixture KL control

Source `lem:rare-mixture`, main_upper_v2.tex at manuscript commit
`e304a5349af0a223d679af6b3d8e5bbadccff122`, lines 6735–6753.
The final theorem has the source coefficient seven. An entropy-remainder
argument gives an internal coefficient-three strengthening before weakening.

Use Mathlib's extended-valued `InformationTheory.klDiv`. The finite-KL guard
makes the `toReal` upper bound meaningful and yields absolute continuity of P
with respect to S; no domination of Q or S by P is assumed. Their missing RN
mass is retained through the inequalities that both density integrals are ≤1.
-/

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace SqrtDiffusion

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def probabilityMixture (Q S : Measure Ω) (θ : ℝ) : Measure Ω :=
  ENNReal.ofReal (1 - θ) • Q + ENNReal.ofReal θ • S

theorem probabilityMixture_isProbabilityMeasure (Q S : Measure Ω)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure S] (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsProbabilityMeasure (probabilityMixture Q S θ) := by
  constructor
  simp only [probabilityMixture, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hθ0]
  norm_num

theorem absolutelyContinuous_probabilityMixture_right (P Q S : Measure Ω)
    (θ : ℝ) (hθ : 0 < θ) (hPS : P ≪ S) : P ≪ probabilityMixture Q S θ :=
  (hPS.trans (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr hθ).ne')).add_right' _

namespace Probability

variable (P Q S : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure S]

omit [IsProbabilityMeasure P] in
theorem integral_toReal_rnDeriv_le_one :
    (∫ x, (Q.rnDeriv P x).toReal ∂P) ≤ 1 := by
  simpa using (Measure.setIntegral_toReal_rnDeriv_le (μ := Q) (ν := P)
    (s := Set.univ) (measure_ne_top _ _))

theorem llr_eq_neg_log_rnDeriv (hPS : P ≪ S) :
    llr P S =ᵐ[P] fun x ↦ -Real.log (S.rnDeriv P x).toReal := by
  filter_upwards [neg_llr hPS] with x hx
  change -llr P S x = Real.log (S.rnDeriv P x).toReal at hx
  linarith

theorem toReal_rnDeriv_probabilityMixture (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (fun x ↦ ((probabilityMixture Q S θ).rnDeriv P x).toReal) =ᵐ[P]
      fun x ↦ (1 - θ) * (Q.rnDeriv P x).toReal + θ * (S.rnDeriv P x).toReal := by
  let c := ENNReal.ofReal (1 - θ)
  let d := ENNReal.ofReal θ
  let : IsFiniteMeasure (c • Q) := Q.smul_finite ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (d • S) := S.smul_finite ENNReal.ofReal_ne_top
  filter_upwards [Measure.rnDeriv_add (c • Q) (d • S) P,
    Measure.rnDeriv_smul_left_of_ne_top Q P (r := c) ENNReal.ofReal_ne_top,
    Measure.rnDeriv_smul_left_of_ne_top S P (r := d) ENNReal.ofReal_ne_top,
    Measure.rnDeriv_lt_top Q P, Measure.rnDeriv_lt_top S P]
    with x hsum hQ hS hQtop hStop
  change ((c • Q + d • S).rnDeriv P x).toReal = _
  change (c • Q).rnDeriv P x = c * Q.rnDeriv P x at hQ
  change (d • S).rnDeriv P x = d * S.rnDeriv P x at hS
  change (c • Q + d • S).rnDeriv P x = (c • Q).rnDeriv P x + (d • S).rnDeriv P x at hsum
  rw [hsum, hQ, hS, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQtop.ne)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hStop.ne), ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [ENNReal.toReal_ofReal hθ0, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - θ)]

theorem one_sub_rnDeriv_le_llr (hPS : P ≪ S) :
    (fun x ↦ 1 - (S.rnDeriv P x).toReal) ≤ᵐ[P] llr P S := by
  filter_upwards [llr_eq_neg_log_rnDeriv P S hPS, Measure.rnDeriv_pos' hPS,
    Measure.rnDeriv_lt_top S P] with x hx hpos htop
  rw [hx]
  have h := Real.log_le_sub_one_of_pos (ENNReal.toReal_pos hpos.ne' htop.ne)
  linarith

theorem llr_probabilityMixture_le (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hPS : P ≪ S) :
    llr P (probabilityMixture Q S θ) ≤ᵐ[P] fun x ↦ llr P S x - Real.log θ := by
  let : IsProbabilityMeasure (probabilityMixture Q S θ) :=
    probabilityMixture_isProbabilityMeasure Q S θ hθ0.le hθ1.le
  have hPM := absolutelyContinuous_probabilityMixture_right P Q S θ hθ0 hPS
  filter_upwards [llr_eq_neg_log_rnDeriv P _ hPM, llr_eq_neg_log_rnDeriv P S hPS,
    toReal_rnDeriv_probabilityMixture P Q S θ hθ0.le hθ1.le,
    Measure.rnDeriv_pos' hPS, Measure.rnDeriv_lt_top S P] with x hM hS hmix hspos hstop
  rw [hM, hS, hmix]
  have hsp : 0 < (S.rnDeriv P x).toReal := ENNReal.toReal_pos hspos.ne' hstop.ne
  have hdom : θ * (S.rnDeriv P x).toReal ≤
      (1 - θ) * (Q.rnDeriv P x).toReal + θ * (S.rnDeriv P x).toReal :=
    le_add_of_nonneg_left (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
  have hlog := Real.log_le_log (mul_pos hθ0 hsp) hdom
  rw [Real.log_mul hθ0.ne' hsp.ne'] at hlog
  linarith

theorem integrable_llr_probabilityMixture (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hPS : P ≪ S) (hS : Integrable (llr P S) P) :
    Integrable (llr P (probabilityMixture Q S θ)) P := by
  let : IsProbabilityMeasure (probabilityMixture Q S θ) :=
    probabilityMixture_isProbabilityMeasure Q S θ hθ0.le hθ1.le
  exact integrable_of_le_of_le (measurable_llr _ _).aestronglyMeasurable
    (one_sub_rnDeriv_le_llr P _ (absolutelyContinuous_probabilityMixture_right P Q S θ hθ0 hPS))
    (llr_probabilityMixture_le P Q S θ hθ0 hθ1 hPS)
    ((integrable_const 1).sub (integrable_toReal_rnDeriv P _))
    (hS.sub (integrable_const _))

/-- An internal strengthening of the source rare-mixture integral estimate. -/
theorem integral_llr_probabilityMixture_le (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hPS : P ≪ S) (hS : Integrable (llr P S) P) :
    (∫ x, llr P (probabilityMixture Q S θ) x ∂P) ≤
      3 * squaredHellinger P Q - Real.log (1 - θ) +
      4 * squaredHellinger P Q * Real.log (1 / θ) + ∫ x, llr P S x ∂P := by
  let : IsProbabilityMeasure (probabilityMixture Q S θ) :=
    probabilityMixture_isProbabilityMeasure Q S θ hθ0.le hθ1.le
  let r := sqrtDensity Q P
  let d := fun x ↦ (1 - r x) ^ 2
  let s := fun x ↦ (S.rnDeriv P x).toReal
  let L := Real.log (1 / θ)
  have hi_r : Integrable r P := (memLp_sqrtDensity Q P).integrable one_le_two
  have hi_b : Integrable (fun x ↦ 1 - r x) P := (integrable_const 1).sub hi_r
  have hi_d : Integrable d P := ((memLp_const (1 : ℝ)).sub (memLp_sqrtDensity Q P)).integrable_sq
  have hi_s : Integrable s P := integrable_toReal_rnDeriv P S
  have hi_RS : Integrable (fun x ↦ llr P S x + s x) P := hS.add hi_s
  have hi_12 : Integrable (fun x ↦ 2 * (1 - r x) + 2 * d x) P :=
    (hi_b.const_mul 2).add (hi_d.const_mul 2)
  have hi_R : Integrable (fun x ↦ llr P S x + s x - 1) P :=
    (hS.add hi_s).sub (integrable_const 1)
  let U := fun x ↦ 2 * (1 - r x) + 2 * d x - Real.log (1 - θ) +
    4 * d x * L + (llr P S x + s x - 1)
  have hi_first : Integrable (fun x ↦ 2 * (1 - r x) + 2 * d x - Real.log (1 - θ)) P :=
    ((hi_b.const_mul 2).add (hi_d.const_mul 2)).sub (integrable_const _)
  have hi_four : Integrable (fun x ↦ 4 * d x * L) P := (hi_d.const_mul 4).mul_const L
  have hi_34 : Integrable (fun x ↦ 2 * (1 - r x) + 2 * d x - Real.log (1 - θ) + 4 * d x * L) P :=
    hi_first.add hi_four
  have hi_U : Integrable U P := hi_34.add hi_R
  have hPM := absolutelyContinuous_probabilityMixture_right P Q S θ hθ0 hPS
  have hpoint : llr P (probabilityMixture Q S θ) ≤ᵐ[P] U := by
    filter_upwards [llr_eq_neg_log_rnDeriv P _ hPM, llr_eq_neg_log_rnDeriv P S hPS,
      toReal_rnDeriv_probabilityMixture P Q S θ hθ0.le hθ1.le,
      Measure.rnDeriv_pos' hPS, Measure.rnDeriv_lt_top S P] with x hM hS' hmix hspos hstop
    dsimp [U, d, r, s, L, sqrtDensity]
    rw [hM, hS', hmix]
    exact neg_log_mix_le _ _ θ ENNReal.toReal_nonneg
      (ENNReal.toReal_pos hspos.ne' hstop.ne) hθ0 hθ1
  have hineq := integral_mono_ae (integrable_llr_probabilityMixture P Q S θ hθ0 hθ1 hPS hS)
    hi_U hpoint
  have hB : 2 * (∫ x, 1 - r x ∂P) = squaredHellinger P Q := by
    rw [integral_sub (integrable_const 1) hi_r,
      squaredHellinger_eq_two_sub_integral_sqrtDensity]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp [r]
    ring
  have hdmean : (∫ x, d x ∂P) ≤ squaredHellinger P Q := by
    have hmass := integral_toReal_rnDeriv_le_one P Q
    have hformula := squaredHellinger_eq_integral_rnDeriv_add_defect P Q
    have heq : (∫ x, d x ∂P) = ∫ x, (Real.sqrt ((Q.rnDeriv P x).toReal) - 1) ^ 2 ∂P := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ sub_sq_comm _ _
    rw [heq]
    linarith
  have hsmean : (∫ x, s x ∂P) ≤ 1 := integral_toReal_rnDeriv_le_one P S
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hθ0]; linarith)
  have hfour := mul_le_mul_of_nonneg_right hdmean (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hL)
  have hU : (∫ x, U x ∂P) =
      2 * (∫ x, 1 - r x ∂P) + 2 * (∫ x, d x ∂P) - Real.log (1 - θ) +
      4 * (∫ x, d x ∂P) * L + ((∫ x, llr P S x ∂P) + (∫ x, s x ∂P) - 1) := by
    dsimp [U]
    rw [integral_add hi_34 hi_R, integral_add hi_first hi_four,
      integral_sub hi_12 (integrable_const _),
      integral_add (hi_b.const_mul 2) (hi_d.const_mul 2),
      integral_sub hi_RS (integrable_const _), integral_add hS hi_s]
    simp only [integral_const_mul, integral_mul_const, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [hU, hB] at hineq
  dsimp [L] at hineq hfour
  nlinarith

end Probability


open Probability

theorem klDiv_probabilityMixture_ne_top (P Q S : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hKL : klDiv P S ≠ ∞) :
    klDiv P (probabilityMixture Q S θ) ≠ ∞ := by
  obtain ⟨hPS, hiS⟩ := klDiv_ne_top_iff.mp hKL
  exact klDiv_ne_top (absolutelyContinuous_probabilityMixture_right P Q S θ hθ0 hPS)
    (integrable_llr_probabilityMixture P Q S θ hθ0 hθ1 hPS hiS)

/-- The entropy-remainder proof gives coefficient three before the source's final weakening. -/
theorem toReal_klDiv_probabilityMixture_le (P Q S : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hKL : klDiv P S ≠ ∞) :
    (klDiv P (probabilityMixture Q S θ)).toReal ≤
      3 * squaredHellinger P Q - Real.log (1 - θ) +
      4 * squaredHellinger P Q * Real.log (1 / θ) + (klDiv P S).toReal := by
  let : IsProbabilityMeasure (probabilityMixture Q S θ) :=
    probabilityMixture_isProbabilityMeasure Q S θ hθ0.le hθ1.le
  obtain ⟨hPS, hiS⟩ := klDiv_ne_top_iff.mp hKL
  have hPM := absolutelyContinuous_probabilityMixture_right P Q S θ hθ0 hPS
  have hiM := integrable_llr_probabilityMixture P Q S θ hθ0 hθ1 hPS hiS
  simpa only [toReal_klDiv hPM hiM, toReal_klDiv hPS hiS, probReal_univ,
    add_sub_cancel_right] using integral_llr_probabilityMixture_le P Q S θ hθ0 hθ1 hPS hiS

/-- Source `lem:rare-mixture`, including potentially singular components Q and S.
The explicit finite-KL guard prevents totalized `toReal` from concealing infinity. -/
theorem klDiv_rareMixture_le (P Q S : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (θ ε κ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hH : squaredHellinger P Q ≤ ε) (hKL : klDiv P S ≠ ∞)
    (hκ : (klDiv P S).toReal ≤ κ) :
    klDiv P (probabilityMixture Q S θ) ≤
      ENNReal.ofReal (7 * ε - Real.log (1 - θ) + 4 * ε * Real.log (1 / θ) + κ) := by
  have hM := klDiv_probabilityMixture_ne_top P Q S θ hθ0 hθ1 hKL
  have hbound := toReal_klDiv_probabilityMixture_le P Q S θ hθ0 hθ1 hKL
  have hε : 0 ≤ ε := (squaredHellinger_nonneg P Q).trans hH
  have hL : 0 ≤ Real.log (1 / θ) := Real.log_nonneg (by rw [le_div_iff₀ hθ0]; linarith)
  have hmul := mul_le_mul_of_nonneg_right hH (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hL)
  calc
    klDiv P (probabilityMixture Q S θ) =
        ENNReal.ofReal (klDiv P (probabilityMixture Q S θ)).toReal := (ENNReal.ofReal_toReal hM).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

end SqrtDiffusion
