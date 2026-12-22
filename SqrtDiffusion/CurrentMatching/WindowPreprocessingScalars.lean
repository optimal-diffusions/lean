import SqrtDiffusion.CurrentMatching.WindowPreprocessingPublic

/-! Positive-part inversion, retaining infinite true expected counts. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Real Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.WindowPreprocessing
open DiffusionLower DiffusionLower.CurrentManuscript DiffusionLower.Cloud.Revised Preprocessing

theorem invert_background_ledger {N : ℕ} {mass rate blind τ p : ℝ} {Q : ℝ≥0∞}
    (hm : 0≤mass) (hr : 0<rate) (hb : 0≤blind) (hτ : 0≤τ) (hp : 0<p)
    (hLedger : ENNReal.ofReal mass≤ENNReal.ofReal rate*Q+ENNReal.ofReal blind+
      ENNReal.ofReal τ/(ENNReal.ofReal p)^N) :
    ENNReal.ofReal (max (mass-τ/p^N-blind) 0/rate)≤Q := by
  by_cases hQ : Q=∞
  · simp only [hQ,le_top]
  have hx : ENNReal.ofReal rate*Q≠∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ
  have hz : ENNReal.ofReal τ/(ENNReal.ofReal p)^N≠∞ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hp).ne')
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨hx,ENNReal.ofReal_ne_top⟩,hz⟩) hLedger
  rw [ENNReal.toReal_ofReal hm,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hx,ENNReal.ofReal_ne_top⟩) hz,
    ENNReal.toReal_add hx ENNReal.ofReal_ne_top,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal hb,ENNReal.toReal_div,
    ENNReal.toReal_ofReal hτ,ENNReal.toReal_pow,ENNReal.toReal_ofReal hp.le] at h
  have hreal : max (mass-τ/p^N-blind) 0/rate≤Q.toReal := by
    apply (div_le_iff₀ hr).2
    apply max_le
    · nlinarith
    · positivity
  exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal hQ)

def windowRate (d : ℕ) (esc κ : ℝ) : ℝ :=
  (1+1024*(log 2+2)/κ)*sqrt (currentScoreLog esc/d)

theorem windowRate_pos {d : ℕ} (hd : 1≤d) {esc κ : ℝ}
    (he : 0<esc) (he1 : esc≤1) (hκ : 0<κ) : 0<windowRate d esc κ := by
  have hL : 0<currentScoreLog esc := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    (current_window_reserves hd he he1).1
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  unfold windowRate
  have hlog : 0<log 2 := log_pos (by norm_num)
  positivity

theorem unit_positive_part_bound {d N : ℕ} (hd : 1≤d)
    {b esc κ τ : ℝ} (hb : 0<b) (hb1 : b≤1/2) (he : 0<esc) (he1 : esc≤1) (hκ : 0<κ)
    (hτ : 0≤τ) (T : PublicTwoStage d N) (S : Set (Input d d 1 esc))
    (hClass : allTimePointwiseClass d d 1 esc⊆S)
    (hTerm : ∀ I∈S, publicTerminates T I)
    (hRisk : ∀ I∈S, publicCleanLoss false T I≤τ) :
    ENNReal.ofReal (max ((1-exp (-recognitionMissRate*d))*b-τ/(1-b)^N-
      2*exp (-(falseHitRate-κ)*d)) 0/windowRate d esc κ)≤(N:ℝ≥0∞)+publicFreshCountOn T S := by
  apply invert_background_ledger (N:=N) (rate:=windowRate d esc κ)
    (mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by
      have hc := recognitionMissRate_nonneg
      have hd0 := Nat.cast_nonneg (α:=ℝ) d
      nlinarith))) hb.le)
    (windowRate_pos hd he he1 hκ) (by positivity) hτ (by linarith)
  exact public_unit_background_bound hd hb hb1 he he1 hκ T S hClass hTerm hRisk

end SqrtDiffusion.CurrentMatching.WindowPreprocessing
