import DiffusionLower.Model.RevisedPromises

/-! Literal all-positive-time input classes of the combined manuscript.
The legacy `Input` structure supplies the prior, joint measurability, and its
older t≥δ error promise. These subsets strengthen that promise to every t>0,
without restricting the sampler's legal positive-time query domain.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

def AllTimeScoreError {d : ℕ} {D δ esc : ℝ} (I : Input d D δ esc) : Prop :=
  ∀ t, 0 < t → ENNReal.ofReal t *
    (∫⁻ x, ENNReal.ofReal (‖I.field t x - exactScore I.prior t x‖ ^ 2) ∂smoothed I.prior t) ≤
      ENNReal.ofReal (esc ^ 2)

def AllTimePointwiseScore {d : ℕ} {D δ esc : ℝ} (I : Input d D δ esc) : Prop :=
  ∀ t, 0 < t → ∀ x : Euc d, Real.sqrt t * ‖I.field t x - exactScore I.prior t x‖ ≤ esc

/-- The simultaneous spatial restriction of `eq:both-lipschitz`, at every
positive variance, with its actual variance-dependent modulus. -/
def AllTimePairedLipschitz (d : ℕ) (δ C : ℝ) (sTrue sApprox : Field d) : Prop :=
  ∀ t, 0 < t → ∀ x y : Euc d,
    ‖sTrue t x - sTrue t y‖ ≤ C * ((d : ℝ) / t + (d : ℝ) * δ / t ^ 2) * ‖x - y‖ ∧
    ‖sApprox t x - sApprox t y‖ ≤ C * ((d : ℝ) / t + (d : ℝ) * δ / t ^ 2) * ‖x - y‖

def allTimeScoreClass (d : ℕ) (D δ esc : ℝ) : Set (Input d D δ esc) :=
  {I | AllTimeScoreError I}

def allTimePointwiseClass (d : ℕ) (D δ esc : ℝ) : Set (Input d D δ esc) :=
  {I | AllTimePointwiseScore I}

def allTimeBothScoresClass (d : ℕ) (D δ esc C : ℝ) : Set (Input d D δ esc) :=
  {I | AllTimeScoreError I ∧ AllTimePairedLipschitz d δ C (exactScore I.prior) I.field}

def allTimePointwiseBothScoresClass (d : ℕ) (D δ esc C : ℝ) : Set (Input d D δ esc) :=
  allTimePointwiseClass d D δ esc ∩ allTimeBothScoresClass d D δ esc C

theorem allTimePointwise_implies_scoreError {d : ℕ} {D δ esc : ℝ}
    (I : Input d D δ esc) (he : 0 ≤ esc) (h : AllTimePointwiseScore I) : AllTimeScoreError I := by
  intro t ht
  let := isProbabilityMeasure_smoothed I.prior t
  have hbound (x : Euc d) : ‖I.field t x - exactScore I.prior t x‖ ^ 2 ≤ esc ^ 2 / t := by
    have hsq := (sq_le_sq₀ (by positivity) he).2 (h t ht x)
    rw [mul_pow, Real.sq_sqrt ht.le] at hsq
    exact (le_div_iff₀ ht).2 (by simpa only [mul_comm] using hsq)
  have hmono : (∫⁻ x, ENNReal.ofReal (‖I.field t x - exactScore I.prior t x‖ ^ 2)
      ∂smoothed I.prior t) ≤ ENNReal.ofReal (esc ^ 2 / t) := by
    calc
      _ ≤ ∫⁻ _ : Euc d, ENNReal.ofReal (esc ^ 2 / t) ∂smoothed I.prior t :=
        lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hbound x))
      _ = _ := by simp
  calc
    _ ≤ ENNReal.ofReal t * ENNReal.ofReal (esc ^ 2 / t) := mul_le_mul' le_rfl hmono
    _ = _ := by rw [← ENNReal.ofReal_mul ht.le]; congr 1; field_simp

theorem allTimePointwiseClass_subset {d : ℕ} {D δ esc : ℝ} (he : 0 ≤ esc) :
    allTimePointwiseClass d D δ esc ⊆ allTimeScoreClass d D δ esc := by
  intro I hI
  exact allTimePointwise_implies_scoreError I he hI

theorem allTimeBothScoresClass_subset (d : ℕ) (D δ esc C : ℝ) :
    allTimeBothScoresClass d D δ esc C ⊆ allTimeScoreClass d D δ esc := by
  intro I hI
  exact hI.1

end DiffusionLower.CurrentManuscript
