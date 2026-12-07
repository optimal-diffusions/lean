import SqrtDiffusion.Algorithm.V3CorrectorPicardLag
import SqrtDiffusion.Posterior.ForwardMoments
import Mathlib.Analysis.ODE.Gronwall

/-!
# Step 1 of `prop:remaining-drift`: the candidate stays near the exact Euler trajectory

`Z^P = Z^E + F` for the coarse predictor: `coarseStoredEval = directEulerCurve + F`, with the Euler
trajectory computed from the cache `m = m̂_s^cache`.  Step 1 bounds `Ω ≳ ess sup |Ḟ|` from the residual
bound and the forward moments (`Posterior.forwardPosteriorMoments`) by Grönwall's inequality:

`‖Ḟ(τ)‖ ≤ (3+C)ε + C√K₀ + C‖F(τ)‖`,  hence  `‖F(τ)‖ ≤ A₁(e^{Cτ}-1)/C`,  `‖Ḟ‖ ≤ A₁ e^{Cτ}`,
`A₁ = (3+C)ε + C√K₀`, `C = forwardMomentsConst κ`.

The selected derivative `coarseStoredDerivative` is the right derivative at every point of
`[s, s+h)`, and the left derivative at `s+h`.  The residual is assumed for any derivative value
`d` which is a one-sided derivative of the stored curve at `u`.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Set MeasureTheory

universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ)

/-- The selected derivative `Ḟ` of the Picard correction (zero for the pure Euler predictor). -/
def coarseCorrectionDerivative (stored : CoarseStored J ι) (u : ℝ) : E :=
  match stored with
  | none => 0
  | some values => coarseSelectedCorrection hJ s h values u

theorem coarseStoredDerivative_eq_euler_add (m : E) (stored : CoarseStored J ι) (u : ℝ) :
    coarseStoredDerivative hJ s h m stored u =
      Real.exp (u - s) • m + coarseCorrectionDerivative hJ s h stored u := by
  cases stored <;> rfl

/-- The Picard correction `F = Z^P - Z^E` of the stored coarse curve. -/
def coarseCorrection (z m : E) (stored : CoarseStored J ι) (u : ℝ) : E :=
  coarseStoredEval hJ s h z m stored u - directEulerCurve s z m u

theorem coarseCorrection_eq_zero_of_none (z m : E) (u : ℝ) :
    coarseCorrection hJ s h z m (none : CoarseStored J ι) u = 0 := by
  simp [coarseCorrection]

variable {h}

theorem hasDerivWithinAt_Ici_coarseStoredEval (hh : 0 < h) (z m : E) (stored : CoarseStored J ι)
    {u : ℝ} (hu : u ∈ Ico s (s + h)) :
    HasDerivWithinAt (coarseStoredEval hJ s h z m stored)
      (coarseStoredDerivative hJ s h m stored u) (Ici u) u := by
  cases stored with
  | none =>
    have := (hasDerivAt_directEulerCurve s z m u).hasDerivWithinAt (s := Ici u)
    have e : coarseStoredEval hJ s h z m (none : CoarseStored J ι) = directEulerCurve s z m :=
      funext fun v => coarseStoredEval_none hJ s h z m v
    rw [e]
    simpa [coarseStoredDerivative] using this
  | some values =>
    by_cases hs : u < s + directCoarseStartup J h
    · exact (hasDerivAt_coarseStoredEval_startup hJ s hh z m values hs).hasDerivWithinAt
    · obtain ⟨i, hi⟩ := exists_correctorPanelActive hJ s hh (not_lt.mp hs) hu.2
      by_cases hl : u = directCoarseEndpoint J s h i.castSucc
      · subst hl
        exact hasDerivWithinAt_coarseStoredEval_selected_right hJ s hh z m values i
      · exact (hasDerivAt_coarseStoredEval_panel hJ s hh z m values i
          ⟨lt_of_le_of_ne hi.1 (Ne.symm hl), hi.2⟩).hasDerivWithinAt

theorem hasDerivWithinAt_Ici_coarseCorrection (hh : 0 < h) (z m : E) (stored : CoarseStored J ι)
    {u : ℝ} (hu : u ∈ Ico s (s + h)) :
    HasDerivWithinAt (coarseCorrection hJ s h z m stored)
      (coarseCorrectionDerivative hJ s h stored u) (Ici u) u := by
  have h1 := hasDerivWithinAt_Ici_coarseStoredEval hJ s hh z m stored hu
  have h2 := (hasDerivAt_directEulerCurve s z m u).hasDerivWithinAt (s := Ici u)
  have := h1.sub h2
  rw [coarseStoredDerivative_eq_euler_add, add_sub_cancel_left] at this
  exact this

theorem continuous_coarseCorrection (z m : E) (stored : CoarseStored J ι) :
    Continuous (coarseCorrection hJ s h z m stored) :=
  (continuous_correctorStoredEval hJ s h z m (.inr stored)).sub (continuous_directEulerCurve s z m)

theorem coarseCorrection_self (hh : 0 < h) (z m : E) (stored : CoarseStored J ι) :
    coarseCorrection hJ s h z m stored s = 0 := by
  have := correctorStoredEval_self hJ s hh z m (.inr stored)
  simp only [coarseCorrection]
  rw [sub_eq_zero, directEulerCurve_self]
  exact this

/-- If `‖Ḟ‖ ≤ Ω` on `[s,s+h)` then `‖F(u)‖ ≤ Ω (u-s)`. -/
theorem norm_coarseCorrection_le (hh : 0 < h) (z m : E) (stored : CoarseStored J ι) {Ω : ℝ}
    (hΩ : ∀ u ∈ Ico s (s + h), ‖coarseCorrectionDerivative hJ s h stored u‖ ≤ Ω) :
    ∀ u ∈ Icc s (s + h), ‖coarseCorrection hJ s h z m stored u‖ ≤ Ω * (u - s) := by
  intro u hu
  have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := coarseCorrection hJ s h z m stored)
    (f' := coarseCorrectionDerivative hJ s h stored) (C := Ω)
    (continuous_coarseCorrection hJ s z m stored).continuousOn
    (fun x hx => hasDerivWithinAt_Ici_coarseCorrection hJ s hh z m stored hx) hΩ u hu
  rwa [coarseCorrection_self hJ s hh, sub_zero] at this

/-- Lipschitz bound of the Picard correction from the bound on its selected derivative. -/
theorem norm_coarseCorrection_sub_le (hh : 0 < h) (z m : E) (stored : CoarseStored J ι) {Ω : ℝ}
    (hΩ : ∀ u ∈ Ico s (s + h), ‖coarseCorrectionDerivative hJ s h stored u‖ ≤ Ω)
    {a b : ℝ} (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ s + h) :
    ‖coarseCorrection hJ s h z m stored b - coarseCorrection hJ s h z m stored a‖ ≤ Ω * (b - a) := by
  have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := coarseCorrection hJ s h z m stored)
    (f' := coarseCorrectionDerivative hJ s h stored) (C := Ω) (a := a) (b := b)
    (continuous_coarseCorrection hJ s z m stored).continuousOn
    (fun x hx => hasDerivWithinAt_Ici_coarseCorrection hJ s hh z m stored
      ⟨ha.trans hx.1, hx.2.trans_le hb⟩)
    (fun x hx => hΩ x ⟨ha.trans hx.1, hx.2.trans_le hb⟩) b ⟨hab, le_rfl⟩
  simpa using this

section Posterior

/-- Pointwise bound of the Picard correction derivative: for a derivative value `d` of the stored
curve at `u = s+τ` with residual `‖d - m_u(Z^P(u))‖ ≤ ε`,
`‖d - e^τ m̂_s^cache‖ ≤ (3+C)ε + C√K₀ + C‖F(u)‖`. -/
theorem norm_sub_exp_smul_cache_le (prior : Measure E) [IsProbabilityMeasure prior] {κ K0 ε : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0) (z m : E)
    (stored : CoarseStored J ι)
    (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖m - Channel.posteriorMean prior s z‖ ≤ ε) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ Posterior.forwardMomentsTauStar κ) (d : E)
    (hd : ‖d - Channel.posteriorMean prior (s + τ) (coarseStoredEval hJ s h z m stored (s + τ))‖ ≤ ε) :
    ‖d - Real.exp τ • m‖ ≤ (3 + Posterior.forwardMomentsConst κ) * ε +
      Posterior.forwardMomentsConst κ * Real.sqrt K0 +
      Posterior.forwardMomentsConst κ * ‖coarseCorrection hJ s h z m stored (s + τ)‖ := by
  set C := Posterior.forwardMomentsConst κ with hC
  have hC0 : 0 ≤ C := (Posterior.forwardMomentsConst_pos κ).le
  set F := coarseCorrection hJ s h z m stored (s + τ) with hF
  have hε : 0 ≤ ε := (norm_nonneg _).trans hcache
  have hexp2 : Real.exp τ ≤ 2 := by
    have := Posterior.exp_le_of_le_forwardMomentsTauStar hκ hτ
    linarith [min_le_right (κ / 2) 1]
  have hexp1 : 1 ≤ Real.exp τ := Real.one_le_exp hτ0
  set Δ : E := F + (Real.exp τ - 1) • (m - Channel.posteriorMean prior s z) with hΔ
  have hpt : coarseStoredEval hJ s h z m stored (s + τ) =
      Posterior.channelEulerPoint prior s τ z Δ := by
    have : coarseStoredEval hJ s h z m stored (s + τ) =
        directEulerCurve s z m (s + τ) + F := by
      rw [hF, coarseCorrection]; abel
    rw [this, Posterior.channelEulerPoint, hΔ, directEulerCurve]
    simp only [add_sub_cancel_left, smul_sub]
    abel
  have hΔn : ‖Δ‖ ≤ ‖F‖ + ε := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    calc (Real.exp τ - 1) * ‖m - Channel.posteriorMean prior s z‖ ≤ 1 * ε :=
          mul_le_mul (by linarith) hcache (norm_nonneg _) (by norm_num)
      _ = ε := one_mul _
  obtain ⟨h1, -, -, -⟩ := Posterior.forwardPosteriorMoments prior s τ z Δ hκ hK0 hm hτ0 hτ
  rw [hpt] at hd
  have hsq : Real.sqrt (K0 + ‖Δ‖ ^ 2) ≤ Real.sqrt K0 + ‖Δ‖ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hK0, Real.sqrt_nonneg K0, norm_nonneg Δ]
  have hmid : ‖Channel.posteriorMean prior (s + τ) (Posterior.channelEulerPoint prior s τ z Δ) -
      Real.exp τ • Channel.posteriorMean prior s z‖ ≤ C * (Real.sqrt K0 + ‖F‖ + ε) := by
    refine h1.trans ?_
    calc C * Real.sqrt (K0 + ‖Δ‖ ^ 2) ≤ C * (Real.sqrt K0 + ‖Δ‖) :=
          mul_le_mul_of_nonneg_left hsq hC0
      _ ≤ C * (Real.sqrt K0 + ‖F‖ + ε) := by
          apply mul_le_mul_of_nonneg_left _ hC0; linarith
  have hsplit : d - Real.exp τ • m =
      (d - Channel.posteriorMean prior (s + τ) (Posterior.channelEulerPoint prior s τ z Δ)) +
      (Channel.posteriorMean prior (s + τ) (Posterior.channelEulerPoint prior s τ z Δ) -
        Real.exp τ • Channel.posteriorMean prior s z) +
      Real.exp τ • (Channel.posteriorMean prior s z - m) := by module
  rw [hsplit]
  have h3 : ‖Real.exp τ • (Channel.posteriorMean prior s z - m)‖ ≤ 2 * ε := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev]
    exact mul_le_mul hexp2 hcache (norm_nonneg _) (by norm_num)
  calc _ ≤ ‖d - Channel.posteriorMean prior (s + τ) (Posterior.channelEulerPoint prior s τ z Δ)‖ +
        ‖Channel.posteriorMean prior (s + τ) (Posterior.channelEulerPoint prior s τ z Δ) -
          Real.exp τ • Channel.posteriorMean prior s z‖ +
        ‖Real.exp τ • (Channel.posteriorMean prior s z - m)‖ := norm_add₃_le
    _ ≤ ε + C * (Real.sqrt K0 + ‖F‖ + ε) + 2 * ε := by linarith
    _ = _ := by ring


/-- The constant `A₁ = (3+C)ε + C√K₀` of Step 1. -/
def picardA1 (κ K0 ε : ℝ) : ℝ :=
  (3 + Posterior.forwardMomentsConst κ) * ε + Posterior.forwardMomentsConst κ * Real.sqrt K0

/-- The explicit bound `Ω₀ = A₁ e^C ≲ √K₀ + ε` of Step 1 (`C = forwardMomentsConst κ`). -/
def picardOmega (κ K0 ε : ℝ) : ℝ := picardA1 κ K0 ε * Real.exp (Posterior.forwardMomentsConst κ)

theorem picardA1_nonneg {κ K0 ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ picardA1 κ K0 ε := by
  have := (Posterior.forwardMomentsConst_pos κ).le
  unfold picardA1
  positivity

theorem picardOmega_nonneg {κ K0 ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ picardOmega κ K0 ε :=
  mul_nonneg (picardA1_nonneg hε) (Real.exp_pos _).le

/-- **Step 1 (Grönwall).** `‖F(u)‖ ≤ gronwallBound 0 C A₁ (u - s)` on `[s,s+h]`, from the residual bound
along the right derivatives of the stored curve. -/
theorem coarseCorrection_gronwall (prior : Measure E) [IsProbabilityMeasure prior] (hh : 0 < h)
    {κ K0 ε : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0) (z m : E) (stored : CoarseStored J ι)
    (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖m - Channel.posteriorMean prior s z‖ ≤ ε)
    (hτ : h ≤ Posterior.forwardMomentsTauStar κ)
    (hres : ∀ u ∈ Ico s (s + h), ‖coarseStoredDerivative hJ s h m stored u -
      Channel.posteriorMean prior u (coarseStoredEval hJ s h z m stored u)‖ ≤ ε) :
    ∀ u ∈ Icc s (s + h), ‖coarseCorrection hJ s h z m stored u‖ ≤
      gronwallBound 0 (Posterior.forwardMomentsConst κ) (picardA1 κ K0 ε) (u - s) := by
  refine norm_le_gronwallBound_of_norm_deriv_right_le
    (f := coarseCorrection hJ s h z m stored) (f' := coarseCorrectionDerivative hJ s h stored)
    (continuous_coarseCorrection hJ s z m stored).continuousOn
    (fun x hx => hasDerivWithinAt_Ici_coarseCorrection hJ s hh z m stored hx)
    (by rw [coarseCorrection_self hJ s hh]; simp) ?_
  intro x hx
  have hτ0 : 0 ≤ x - s := sub_nonneg.mpr hx.1
  have hτ' : x - s ≤ Posterior.forwardMomentsTauStar κ := by linarith [hx.2]
  have hd := hres x hx
  have hx' : s + (x - s) = x := by ring
  have key := norm_sub_exp_smul_cache_le hJ s prior hκ hK0 z m stored hm hcache hτ0 hτ'
    (coarseStoredDerivative hJ s h m stored x) (by rw [hx']; exact hd)
  rw [coarseStoredDerivative_eq_euler_add, add_sub_cancel_left] at key
  rw [hx'] at key
  unfold picardA1
  linarith

/-- The Grönwall bound at elapsed time `τ ≤ 1` gives `C·gronwallBound + A₁ ≤ Ω₀`. -/
theorem picard_gronwall_dot_le {κ K0 ε : ℝ} (hε : 0 ≤ ε) {x : ℝ} (hx1 : x ≤ 1) :
    Posterior.forwardMomentsConst κ *
      gronwallBound 0 (Posterior.forwardMomentsConst κ) (picardA1 κ K0 ε) x +
      picardA1 κ K0 ε ≤ picardOmega κ K0 ε := by
  have hC := Posterior.forwardMomentsConst_pos κ
  have hA := picardA1_nonneg (κ := κ) (K0 := K0) hε
  rw [gronwallBound_of_K_ne_0 hC.ne']
  have e : Posterior.forwardMomentsConst κ * (0 * Real.exp (Posterior.forwardMomentsConst κ * x) +
      picardA1 κ K0 ε / Posterior.forwardMomentsConst κ *
        (Real.exp (Posterior.forwardMomentsConst κ * x) - 1)) + picardA1 κ K0 ε =
      picardA1 κ K0 ε * Real.exp (Posterior.forwardMomentsConst κ * x) := by
    field_simp; ring
  rw [e]
  unfold picardOmega
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hA

end Posterior

end SqrtDiffusion.Algorithm.Execution
