import SqrtDiffusion.Probability.RareMixture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact coin and scalar reduction for the December 4 upper paper,
Appendix L. Branch accuracy is a separate input to this reduction. -/

noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.Published20261204

def appendixLTheta (s acc : ℝ) : ℝ := acc^2 / (2 * Real.sqrt s)

theorem appendixLTheta_bounds {s acc : ℝ} (hs : 1 ≤ s) (ha : 0 < acc)
    (ha1 : acc ≤ 1) :
    0 < appendixLTheta s acc ∧ appendixLTheta s acc ≤ acc^2 / 2 ∧
    appendixLTheta s acc ≤ 1 / 2 := by
  have hroot : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
  have hden : 0 < 2 * Real.sqrt s := by linarith
  have ht : appendixLTheta s acc ≤ acc^2 / 2 := by
    unfold appendixLTheta
    apply (div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)).2
    nlinarith [mul_nonneg (sq_nonneg acc) (sub_nonneg.mpr hroot)]
  have ha2 : acc^2 ≤ 1 := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  exact ⟨div_pos (sq_pos_of_pos ha) hden, ht, ht.trans (by linarith)⟩

theorem appendixL_neg_log_complement_le {s acc : ℝ} (hs : 1 ≤ s)
    (ha : 0 < acc) (ha1 : acc ≤ 1) :
    -Real.log (1 - appendixLTheta s acc) ≤ acc^2 := by
  obtain ⟨hθ0, hθa, hθh⟩ := appendixLTheta_bounds hs ha ha1
  let θ := appendixLTheta s acc
  have hd : 0 < 1 - θ := by dsimp only [θ]; linarith
  have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hd)
  rw [one_div, Real.log_inv] at hlog
  have haux : (1 - θ)⁻¹ - 1 ≤ 2 * θ := by
    have he : (1 - θ)⁻¹ - 1 = θ / (1 - θ) := by field_simp; ring
    rw [he, div_le_iff₀ hd]
    change 0 < θ at hθ0
    change θ ≤ 1 / 2 at hθh
    nlinarith only [mul_nonneg hθ0.le (sub_nonneg.mpr hθh)]
  change θ ≤ acc^2 / 2 at hθa
  change -Real.log (1-θ) ≤ acc^2
  linarith only [hlog, haux, hθa]

theorem appendixL_weighted_auxiliary_cost {s η L acc : ℝ} (hs : 1 ≤ s)
    (hη : 0 ≤ η) (hL : 1 ≤ L) (ha : 0 < acc) (ha1 : acc ≤ 1) :
    appendixLTheta s acc * (s*L^2+L^3) ≤ 2*(Real.sqrt s+η*s)*L^6 := by
  obtain ⟨hθ0, _, hθh⟩ := appendixLTheta_bounds hs ha ha1
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hroot : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
  have hroot0 : 0 < Real.sqrt s := zero_lt_one.trans_le hroot
  have ha2 : acc^2 ≤ 1 := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  have hsc : appendixLTheta s acc*s ≤ Real.sqrt s := by
    calc
      appendixLTheta s acc*s = appendixLTheta s acc*(Real.sqrt s)^2 := by
        rw [Real.sq_sqrt hs0]
      _ = (acc^2/2)*Real.sqrt s := by
        unfold appendixLTheta
        field_simp [ne_of_gt hroot0]
      _ ≤ Real.sqrt s := mul_le_of_le_one_left hroot0.le (by linarith)
  have hL2 : L^2 ≤ L^6 := pow_le_pow_right₀ hL (by decide)
  have hL3 : L^3 ≤ L^6 := pow_le_pow_right₀ hL (by decide)
  have h₁ : (appendixLTheta s acc*s)*L^2 ≤ Real.sqrt s*L^6 :=
    mul_le_mul hsc hL2 (sq_nonneg L) hroot0.le
  have h₂ : appendixLTheta s acc*L^3 ≤ Real.sqrt s*L^6 :=
    mul_le_mul (hθh.trans (by linarith)) hL3 (pow_nonneg hL0 _) hroot0.le
  have h₃ : 0 ≤ η*s*L^6 := mul_nonneg (mul_nonneg hη hs0) (pow_nonneg hL0 _)
  calc
    appendixLTheta s acc*(s*L^2+L^3) =
      (appendixLTheta s acc*s)*L^2+appendixLTheta s acc*L^3 := by ring
    _ ≤ 2*(Real.sqrt s+η*s)*L^6 := by nlinarith only [h₁, h₂, h₃]

/-- Rare-mixture rate reduction. This uses the actual squared Hellinger
bound, not any reverse conversion from total variation. -/
theorem appendixL_rare_KL_of_branch_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P Q F : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure F] {s η L T acc sc K : ℝ} (hs : 1 ≤ s)
    (hη : 0 < η) (hη1 : η ≤ 1) (hL : 1 ≤ L) (hT : T ≤ L) (ha : 0 < acc)
    (ha1 : acc ≤ 1) (hK : 0 ≤ K) (hlog : Real.log (1/appendixLTheta s acc) ≤ 2*L)
    (hH : squaredHellinger P Q ≤ acc^2+L^6/η*sc^2)
    (hF : klDiv P F ≤ ENNReal.ofReal (K*(acc^2+T*sc^2))) :
    klDiv P (probabilityMixture Q F (appendixLTheta s acc)) ≤
      ENNReal.ofReal ((16+K)*L*(acc^2+L^6/η*sc^2)) := by
  let B := acc^2+L^6/η*sc^2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have haB : acc^2 ≤ B := le_add_of_nonneg_right (by positivity)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have habs : L ≤ L^6/η := by
    apply (le_div_iff₀ hη).2
    exact (mul_le_of_le_one_right hL0 hη1).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 6))
  have haux : acc^2+T*sc^2 ≤ B :=
    add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (hT.trans habs) (sq_nonneg sc))
  have hbound := hF.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left haux hK))
  have hfin : klDiv P F ≠ ⊤ := (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  have hF' : (klDiv P F).toReal ≤ K*B :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hK hB))
  obtain ⟨hθ0, _, hθh⟩ := appendixLTheta_bounds hs ha ha1
  have hθ1 : appendixLTheta s acc < 1 := hθh.trans_lt (by norm_num)
  refine (SqrtDiffusion.klDiv_rareMixture_le P Q F _ B (K*B) hθ0 hθ1 hH hfin hF').trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hbl : B ≤ L*B := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hB
  have hl₁ := appendixL_neg_log_complement_le hs ha ha1
  have hl₂ := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4*B by positivity)
  have hl₃ := mul_le_mul_of_nonneg_left hbl hK
  nlinarith only [hbl, haB, hl₁, hl₂, hl₃]

theorem appendixL_log_reciprocal_le {d s η δ acc : ℝ} (hs : 1 ≤ s)
    (hsd : s ≤ d) (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (ha : 0 < acc) (ha1 : acc ≤ 1) :
    Real.log (1 / appendixLTheta s acc) ≤ 2 * Real.log (2*d/(η*δ*acc)) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hd1 : 1 ≤ d := hs.trans hsd
  have hd : 0 < d := zero_lt_one.trans_le hd1
  have hr : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
  have hr0 : 0 < Real.sqrt s := zero_lt_one.trans_le hr
  have hrs : Real.sqrt s ≤ s := by
    calc
      Real.sqrt s = Real.sqrt s * 1 := (mul_one _).symm
      _ ≤ Real.sqrt s * Real.sqrt s := mul_le_mul_of_nonneg_left hr hr0.le
      _ = s := Real.mul_self_sqrt hs0
  have hp : 0 < η*δ*acc := mul_pos (mul_pos hη hδ) ha
  have hp' : η*δ*acc ≤ acc :=
    mul_le_of_le_one_left ha.le ((mul_le_of_le_one_right hη.le hδ1).trans hη1)
  have hbase : 2*d/acc ≤ 2*d/(η*δ*acc) := by
    apply (div_le_div_iff₀ ha hp).2
    exact mul_le_mul_of_nonneg_left hp' (by positivity)
  have hh : 1 / appendixLTheta s acc = (2*Real.sqrt s) / acc^2 := by
    unfold appendixLTheta
    field_simp [ne_of_gt hr0, ne_of_gt ha]
  have hsq : 1 / appendixLTheta s acc ≤ (2*d/acc)^2 := by
    rw [hh, div_pow]
    exact div_le_div_of_nonneg_right
      (by nlinarith only [hrs, hsd, mul_nonneg hd.le (sub_nonneg.mpr hd1)]) (sq_nonneg acc)
  have hsq' : (2*d/acc)^2 ≤ (2*d/(η*δ*acc))^2 :=
    pow_le_pow_left₀ (div_nonneg (by positivity) ha.le) hbase 2
  have hθ := (appendixLTheta_bounds hs ha ha1).1
  have hh' := Real.log_le_log (one_div_pos.mpr hθ) (hsq.trans hsq')
  rw [Real.log_pow] at hh'
  exact_mod_cast hh'

end SqrtDiffusion.Published20261204
