import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Terminal event separation for the two log-uniform constructions

Scalar proofs shared by Theorem 4.4 and Lemma 5.2 of the December 3 revision.
The two choices of normalization are different and are retained. Probability
and divergence data processing enter via the actual terminal event bounds.
-/

namespace DiffusionLower.Revision20261203

/-- Terminal event mass of a mixture with tail probability `w`. -/
def eventMixture (w background tail : ℝ) : ℝ :=
  (1 - w) * background + w * tail

private theorem eventMixture_nonneg {w bg tail : ℝ}
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hbg : 0 ≤ bg) (htail : 0 ≤ tail) :
    0 ≤ eventMixture w bg tail := by
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw1) hbg) (mul_nonneg hw htail)

private theorem eventMixture_le {w bg tail : ℝ}
    (hw : 0 ≤ w) (hbg : 0 ≤ bg) (htail : tail ≤ 1) :
    eventMixture w bg tail ≤ bg + w := by
  unfold eventMixture
  have h₁ : (1 - w) * bg ≤ 1 * bg := mul_le_mul_of_nonneg_right (by linarith) hbg
  have h₂ : w * tail ≤ w * 1 := mul_le_mul_of_nonneg_left htail hw
  linarith

private theorem small_tail_calibration {β bg tail : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 4)
    (hbg : bg ≤ β ^ 2) (htail : 1 - β ^ 2 ≤ tail) :
    β ^ 2 ≤ β ∧ (7 : ℝ) / 8 ≤ tail - bg ∧ 0 ≤ tail := by
  have hs : β ^ 2 ≤ (1 : ℝ) / 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (show 0 ≤ β + 1 / 4 by positivity)]
  have ht : β ^ 2 ≤ β := by
    nlinarith [mul_nonneg hβ0 (show 0 ≤ 1 - β by linarith)]
  exact ⟨ht, by linarith, by linarith⟩

/-- Ambient log-uniform tail: the two terminal event masses are at most
3 β and separated by at least h β / 3. -/
theorem ambient_event_mass_gap {β h bg tail : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 4) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hbg0 : 0 ≤ bg) (hbg : bg ≤ β ^ 2)
    (htail : 1 - β ^ 2 ≤ tail) (htail1 : tail ≤ 1) :
    let p := eventMixture β bg tail
    let q := eventMixture ((1 + h) * β) bg tail
    0 ≤ p ∧ q ≤ 3 * β ∧ h * β / 3 ≤ q - p := by
  obtain ⟨hβ2, hd, htail0⟩ := small_tail_calibration hβ0 hβ hbg htail
  have hw0 : 0 ≤ (1 + h) * β := by positivity
  have hw : (1 + h) * β ≤ 2 * β :=
    mul_le_mul_of_nonneg_right (by linarith) hβ0
  dsimp only
  refine ⟨eventMixture_nonneg hβ0 (by linarith) hbg0 htail0, ?_, ?_⟩
  · exact (eventMixture_le hw0 hbg0 htail1).trans (by linarith)
  · have he : eventMixture ((1 + h) * β) bg tail - eventMixture β bg tail =
        h * β * (tail - bg) := by unfold eventMixture; ring
    rw [he]
    have hp := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 3 ≤ tail - bg by linarith)
      (mul_nonneg hh hβ0)
    linarith

/-- Compact tail: the changed distribution is normalized by 1+hβ, not
obtained by simply replacing β by (1+h)β. -/
theorem compact_event_mass_gap {β h bg tail : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 4) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hbg0 : 0 ≤ bg) (hbg : bg ≤ β ^ 2)
    (htail : 1 - β ^ 2 ≤ tail) (htail1 : tail ≤ 1) :
    let p := eventMixture β bg tail
    let q := (p + h * β * tail) / (1 + h * β)
    0 ≤ p ∧ q ≤ 3 * β ∧ h * β / 3 ≤ q - p := by
  obtain ⟨hβ2, hd, htail0⟩ := small_tail_calibration hβ0 hβ hbg htail
  let p := eventMixture β bg tail
  have hp0 : 0 ≤ p := eventMixture_nonneg hβ0 (by linarith) hbg0 htail0
  have hp : p ≤ bg + β := eventMixture_le hβ0 hbg0 htail1
  have hw0 : 0 ≤ h * β := mul_nonneg hh hβ0
  have hw : h * β ≤ β := by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hh1 hβ0
  have hv : 0 < 1 + h * β := by positivity
  change 0 ≤ p ∧ (p + h * β * tail) / (1 + h * β) ≤ 3 * β ∧ _
  refine ⟨hp0, ?_, ?_⟩
  · have hwT : h * β * tail ≤ h * β * 1 := mul_le_mul_of_nonneg_left htail1 hw0
    have hn : p + h * β * tail ≤ 3 * β := by linarith
    exact (div_le_iff₀ hv).2 (hn.trans (by nlinarith [mul_nonneg hβ0 hw0]))
  · have he : (p + h * β * tail) / (1 + h * β) - p =
        (h * β * (tail - p)) / (1 + h * β) := by
        field_simp
        ring
    have he' : tail - p = (1 - β) * (tail - bg) := by dsimp [p, eventMixture]; ring
    have hn : (1 + h * β) / 3 ≤ tail - p := by
      rw [he']
      have hc : (7 : ℝ) / 8 * (1 - β) ≤ (1 - β) * (tail - bg) := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hd
          (show 0 ≤ 1 - β by linarith)
      nlinarith
    rw [he, le_div_iff₀ hv]
    have H := mul_le_mul_of_nonneg_left hn hw0
    linarith

/-- Unhalved squared Hellinger distance dominates this squared root-mass gap
at the event. Square-root sensitivity produces order h² β, not h² β². -/
theorem event_sqrt_gap_sq {β h p q : ℝ}
    (hβ : 0 < β) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hq : q ≤ 3 * β) (hgap : h * β / 3 ≤ q - p) :
    h ^ 2 * β / 108 ≤ (Real.sqrt q - Real.sqrt p) ^ 2 := by
  have hnonneg : 0 ≤ h * β / 3 := by positivity
  have hpq : p ≤ q := by linarith
  have hq0 : 0 ≤ q := hp.trans hpq
  have hs : 0 ≤ Real.sqrt q + Real.sqrt p := by positivity
  have hS : Real.sqrt q + Real.sqrt p ≤ 2 * Real.sqrt (3 * β) := by
    have h₁ := Real.sqrt_le_sqrt hq
    have h₂ := Real.sqrt_le_sqrt (hpq.trans hq)
    linarith
  have hS2 : (Real.sqrt q + Real.sqrt p) ^ 2 ≤ 12 * β := by
    calc
      _ ≤ (2 * Real.sqrt (3 * β)) ^ 2 := (sq_le_sq₀ hs (by positivity)).2 hS
      _ = 12 * β := by nlinarith [Real.sq_sqrt (show 0 ≤ 3 * β by positivity)]
  have hprod : q - p = (Real.sqrt q - Real.sqrt p) * (Real.sqrt q + Real.sqrt p) := by
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq0]
  have hlow : (h * β / 3) ^ 2 ≤ (q - p) ^ 2 :=
    (sq_le_sq₀ hnonneg (hnonneg.trans hgap)).2 hgap
  have hhigh : (q - p) ^ 2 ≤ (Real.sqrt q - Real.sqrt p) ^ 2 * (12 * β) := by
    rw [hprod, mul_pow]
    exact mul_le_mul_of_nonneg_left hS2 (sq_nonneg _)
  apply le_of_mul_le_mul_right _ hβ
  nlinarith [hlow.trans hhigh]

/-- Any common output within TV τ of both targets must have hβ≤6τ;
only the two event data-processing consequences are needed. -/
theorem tv_common_output_from_event {β h p q output τ : ℝ}
    (hgap : h * β / 3 ≤ q - p)
    (hp : |p - output| ≤ τ) (hq : |q - output| ≤ τ) :
    h * β ≤ 6 * τ := by
  have hp' := (abs_le.mp hp).1
  have hq' := (abs_le.mp hq).2
  linarith

/-- Any common output within Hellinger ε of both targets must have
h²β≤432ε² under the unhalved normalization. -/
theorem hellinger_common_output_from_event {β h p q output ε : ℝ}
    (hβ : 0 < β) (hh : 0 ≤ h) (hp : 0 ≤ p)
    (hq : q ≤ 3 * β) (hgap : h * β / 3 ≤ q - p)
    (hpE : |Real.sqrt p - Real.sqrt output| ≤ ε)
    (hqE : |Real.sqrt q - Real.sqrt output| ≤ ε) :
    h ^ 2 * β ≤ 432 * ε ^ 2 := by
  have hl := event_sqrt_gap_sq hβ hh hp hq hgap
  have hpq : p ≤ q := by linarith [show 0 ≤ h * β / 3 by positivity]
  have hd : 0 ≤ Real.sqrt q - Real.sqrt p := sub_nonneg.mpr (Real.sqrt_le_sqrt hpq)
  have hu : Real.sqrt q - Real.sqrt p ≤ 2 * ε := by
    linarith [(abs_le.mp hpE).1, (abs_le.mp hqE).2]
  have H := (sq_le_sq₀ hd (hd.trans hu)).2 hu
  nlinarith [hl.trans H]

end DiffusionLower.Revision20261203
