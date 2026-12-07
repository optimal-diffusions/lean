import SqrtDiffusion.Algorithm.V3CorrectorRemainingDrift

/-!
# `prop:remaining-drift` (v3), Steps 2–4 and the assembly

For the stored coarse (or Euler) curve `Z^P = Z^E + F`, the guiding trajectory and the Gaussian
reference process at time `s+τ` (`correctorReferencePrecision`, `correctorUnclippedDrift_referenceGaussian`),
the exact remaining drift `(1+η)[m_{s+τ}(Z̃^G) - m̂^G]` has, for `0 < τ ≤ h`, the `L^p(γ_d)` bound

`(1+η)(64(1+1/c)√(a p) L + D)`,  `a = e^{2ητ}-1 ≤ 4ηh`,  `D = 3ε + (4κ_J+3) ηΩ`,

which is `≲ ε + ηJ²Ω + √(ηhp) L` (`prop:remaining-drift`, equation `eq:remaining-drift`).

* Step 1 (`Ω ≲ √K₀ + ε`) is `picard_selected_le_omega`, `picard_panel_le_omega` (in
  `V3CorrectorRemainingDrift`);
* Step 2 is `referenceAnchor_identity` (`V3CorrectorGuideIdentities`);
* Step 3 is `referenceAnchor_sub_le` below;
* Step 4 is `correctorUnclippedDrift_referenceGaussian_memLp_bound` (the Gaussian tilt estimate of
  `Oracle.exactEstimateAtAnchor_memLp_bound`);
* Step 5 is `referenceDiscrepancy_le`, via `coarseCorrectionDerivative_lag_le`.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Set MeasureTheory ProbabilityTheory

universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ}

theorem forwardMomentsConst_ge_one (κ : ℝ) : 1 ≤ Posterior.forwardMomentsConst κ := by
  have h1 := Posterior.forwardMomentsStartConst_two_le κ
  have h2 : 3 * Posterior.forwardMomentsStartConst κ + 1 ≤ Posterior.forwardMomentsConst κ :=
    le_max_left _ _
  linarith

/-- Precision bound `a = e^{2ητ} - 1 ≤ 4ητ` for `2ητ ≤ 1`. -/
theorem correctorReferencePrecision_le_v3 {η τ : ℝ} (hη : 0 < η) (hτ : 0 ≤ τ) (h1 : 2 * η * τ ≤ 1) :
    correctorReferencePrecision η τ ≤ 4 * η * τ := by
  unfold correctorReferencePrecision
  have hx : 0 ≤ 2 * η * τ := by positivity
  have := Real.abs_exp_sub_one_le (x := 2 * η * τ) (by rw [abs_of_nonneg hx]; exact h1)
  rw [abs_of_nonneg hx] at this
  have h2 := (le_abs_self _).trans this
  linarith

theorem correctorReferencePrecision_ge {η τ : ℝ} :
    2 * η * τ ≤ correctorReferencePrecision η τ := by
  unfold correctorReferencePrecision
  have := Real.add_one_le_exp (2 * η * τ)
  linarith

theorem precision_small {η τ h p R : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hτ : 0 < τ) (hτh : τ ≤ h)
    (hh1 : h ≤ 1) (hp : 0 ≤ p) (hprec : η * h * p * R ^ 2 ≤ 1 / 16) :
    correctorReferencePrecision η τ * p * R ^ 2 ≤ 1 / 4 := by
  have h2 : 2 * η * τ ≤ 1 := by nlinarith
  have ha := correctorReferencePrecision_le_v3 hη0 hτ.le h2
  have h3 : 4 * η * τ ≤ 4 * η * h := by nlinarith
  have h1 : 0 ≤ p * R ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (ha.trans h3) h1]

/-- The posterior mean at `(s+τ, Z^P(s+τ))` as an Euler point. -/
theorem coarseStoredEval_eq_channelEulerPoint (prior : Measure E) [IsProbabilityMeasure prior]
    (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (stored : CoarseStored J ι) (τ : ℝ) :
    coarseStoredEval hJ s h z m stored (s + τ) =
      Posterior.channelEulerPoint prior s τ z
        (coarseCorrection hJ s h z m stored (s + τ) +
          (Real.exp τ - 1) • (m - Channel.posteriorMean prior s z)) := by
  rw [coarseStoredEval_eq_euler_add, Posterior.channelEulerPoint]
  simp only [add_sub_cancel_left, smul_sub]
  abel

/-- The exponential moment bound `PosteriorExpMoment` implies the squared-norm form used by the
Gaussian tilt estimate. -/
theorem PosteriorExpMoment.sq_form (prior : Measure E) [IsProbabilityMeasure prior] {u : ℝ} {x : E}
    {c K : ℝ} (hc : 0 ≤ c) (hmom : Posterior.PosteriorExpMoment prior u x c K) :
    Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x) ∧
    (∫ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x) ≤ Real.exp K := by
  have hle : ∀ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2) ≤
      Real.exp (c * Posterior.channelExpMomentStatistic prior u x y) := fun y =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Posterior.forward_normSq_le_statistic prior u x y) hc)
  have hmeas : Measurable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)) :=
    (((Posterior.measurable_posteriorFluctuation (prior := prior) u x).norm.pow_const 2).const_mul
      c).exp
  have hint : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x) := by
    refine hmom.1.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hle y
  exact ⟨hint, (integral_mono hint hmom.1 hle).trans hmom.2⟩


/-- **Step 3.** The anchor `β_τ` of the Gaussian observation is within `Ω` of `e^{(1-η)τ} m̂_s^cache`:
`‖β_τ - e^{λτ} m‖ ≤ ((b-1)τ + ητ)Ω/(b²-1) ≤ Ω`. -/
theorem referenceAnchor_sub_le (hJ : 2 ≤ J) (s h η : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 2) (z m : E) (stored : CoarseStored J ι) {Ω : ℝ}
    (hΩsel : ∀ u ∈ Icc s (s + h), ‖coarseCorrectionDerivative hJ s h stored u‖ ≤ Ω)
    {τ : ℝ} (hτ : 0 < τ) (hτh : τ ≤ h) :
    ‖correctorReferenceAnchor hJ s h η z m (.inr stored) τ - Real.exp ((1 - η) * τ) • m‖ ≤ Ω := by
  have hΩ0 : 0 ≤ Ω := (norm_nonneg _).trans (hΩsel s ⟨le_rfl, by linarith⟩)
  rw [referenceAnchor_identity hJ s h η hη0 hτ z m stored, add_sub_cancel_left, norm_smul,
    norm_inv, Real.norm_of_nonneg (correctorReferencePrecision_pos hη0 hτ).le]
  set a := correctorReferencePrecision η τ with ha
  have hapos : 0 < a := correctorReferencePrecision_pos hη0 hτ
  set b := Real.exp (η * τ) with hb
  have hb1 : 1 ≤ b := Real.one_le_exp (by positivity)
  have hΩI : ∀ u ∈ Ico s (s + h), ‖coarseCorrectionDerivative hJ s h stored u‖ ≤ Ω :=
    fun u hu => hΩsel u ⟨hu.1, hu.2.le⟩
  have hF1 := norm_coarseCorrection_le hJ s hh z m stored hΩI (s + τ) ⟨by linarith, by linarith⟩
  have hF2 := norm_coarseCorrection_sub_le hJ s hh z m stored hΩI
    (a := s + (1 - η) * τ) (b := s + τ) (by nlinarith) (by nlinarith) (by linarith)
  have e1 : s + τ - (s + (1 - η) * τ) = η * τ := by ring
  rw [e1] at hF2
  have e2 : s + τ - s = τ := by ring
  rw [e2] at hF1
  set Ft := coarseCorrection hJ s h z m stored (s + τ)
  set Fl := coarseCorrection hJ s h z m stored (s + (1 - η) * τ)
  have hsplit : b • Ft - Fl = (b - 1) • Ft + (Ft - Fl) := by module
  have hn : ‖b • Ft - Fl‖ ≤ (b - 1) * (Ω * τ) + Ω * (η * τ) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hF1 (by linarith)
    · exact hF2
  have hy : η * τ ≤ b - 1 := by
    have := Real.add_one_le_exp (η * τ); linarith
  have hab : a = (b - 1) * (b + 1) := by
    rw [ha, correctorReferencePrecision_eq]; ring
  have hkey : (b - 1) * τ + η * τ ≤ a := by
    rw [hab]
    have hτ1 : τ ≤ 1 := hτh.trans hh1
    nlinarith [mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hτ1), sub_nonneg.mpr hb1]
  calc a⁻¹ * ‖b • Ft - Fl‖ ≤ a⁻¹ * (a * Ω) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hapos.le)
        refine hn.trans ?_
        nlinarith [mul_le_mul_of_nonneg_right hkey hΩ0]
    _ = Ω := by field_simp


/-- The damping factor `q = e^{-ητ}/(1+η)` satisfies `1 - 2η ≤ q ≤ 1` for `ητ ≤ η ≤ 1/2`. -/
theorem damping_factor_bounds {η τ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    1 - 2 * η ≤ (Real.exp (η * τ))⁻¹ * (1 + η)⁻¹ ∧ (Real.exp (η * τ))⁻¹ * (1 + η)⁻¹ ≤ 1 := by
  have hb : (Real.exp (η * τ))⁻¹ = Real.exp (-(η * τ)) := (Real.exp_neg _).symm
  have h1 : 1 - η * τ ≤ Real.exp (-(η * τ)) := Real.one_sub_le_exp_neg _
  have h2 : Real.exp (-(η * τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h3 : 0 < Real.exp (-(η * τ)) := Real.exp_pos _
  have hc : 1 - η ≤ (1 + η)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hc2 : (1 + η)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hc3 : 0 < (1 + η)⁻¹ := by positivity
  rw [hb]
  constructor
  · nlinarith [mul_nonneg (by nlinarith : 0 ≤ Real.exp (-(η * τ)) - (1 - η)) hc3.le]
  · nlinarith


/-- **Step 5 assembled (nodal discrepancy).** With `u⁻ = s + (1-η)τ`,
`‖m_{u⁻}(Z^P(u⁻)) - e^{-ητ} m̂^G_{s+τ}‖ ≤ 3ε + (4κ_J+3) ηΩ`: the residual at `u⁻`, the lag bound
`‖Ḟ(τ) - Ḟ(λτ)‖ ≤ 4κ_J ηΩ + 2ε`, and `|1 - e^{-ητ}/(1+η)| ≤ 2η`, `ητ ≤ η`. -/
theorem referenceDiscrepancy_le (hJ : 2 ≤ J) (s h η : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 2) (prior : Measure E) [IsProbabilityMeasure prior] (z m : E)
    (stored : CoarseStored J ι) {ε Ω : ℝ} (hε : 0 ≤ ε)
    (hres : PicardResidual hJ s h prior z m stored ε)
    (hΩsel : ∀ u ∈ Icc s (s + h), ‖coarseCorrectionDerivative hJ s h stored u‖ ≤ Ω)
    (hΩpanel : ∀ values, stored = some values → ∀ i : Fin J, ∀ y ∈ directCoarsePanel J s h i,
      ‖picardPiece hJ s h values i y‖ ≤ Ω)
    {τ : ℝ} (hτ : 0 < τ) (hτh : τ ≤ h) :
    ‖Channel.posteriorMean prior (s + (1 - η) * τ)
        (coarseStoredEval hJ s h z m stored (s + (1 - η) * τ)) -
      (Real.exp (η * τ))⁻¹ • correctorGuidingMean hJ s h η z m (.inr stored) (s + τ)‖ ≤
      3 * ε + (4 * picardMarkovConst J + 3) * η * Ω := by
  have hΩ0 : 0 ≤ Ω := (norm_nonneg _).trans (hΩsel s ⟨le_rfl, by linarith⟩)
  have hκ := picardMarkovConst_pos J hJ
  have hτ1 : τ ≤ 1 := hτh.trans hh1
  have hu : s + (1 - η) * τ ∈ Icc s (s + h) :=
    ⟨by nlinarith, by nlinarith⟩
  have hsel := hres.selected _ hu
  have eD : coarseStoredDerivative hJ s h m stored (s + (1 - η) * τ) =
      Real.exp ((1 - η) * τ) • m +
        coarseCorrectionDerivative hJ s h stored (s + (1 - η) * τ) := by
    rw [coarseStoredDerivative_eq_euler_add]
    congr 3
    ring
  rw [eD] at hsel
  have hlag := coarseCorrectionDerivative_lag_le hJ s hh hres hε hΩ0 hΩpanel hη0 hη1 hτ hτh
  have hG := guidingMean_identity hJ s h η hη0 z m stored τ
  have h1η : (1 + η) ≠ 0 := by positivity
  have hG' : correctorGuidingMean hJ s h η z m (.inr stored) (s + τ) =
      Real.exp τ • m + (1 + η)⁻¹ • (coarseCorrectionDerivative hJ s h stored (s + τ) +
        η • coarseCorrection hJ s h z m stored (s + τ)) := by
    have := congrArg (fun v => (1 + η)⁻¹ • v) hG
    simp only [smul_smul, inv_mul_cancel₀ h1η, one_smul] at this
    rw [this]
    simp only [smul_add, smul_smul]
    match_scalars <;> field_simp
  obtain ⟨hq1, hq2⟩ := damping_factor_bounds hη0 hη1 hτ hτ1
  set q := (Real.exp (η * τ))⁻¹ * (1 + η)⁻¹ with hqdef
  set Mm := Channel.posteriorMean prior (s + (1 - η) * τ)
    (coarseStoredEval hJ s h z m stored (s + (1 - η) * τ))
  set Dl := coarseCorrectionDerivative hJ s h stored (s + (1 - η) * τ)
  set Dt := coarseCorrectionDerivative hJ s h stored (s + τ)
  set Ft := coarseCorrection hJ s h z m stored (s + τ)
  have hb0 : Real.exp (η * τ) ≠ 0 := (Real.exp_pos _).ne'
  have eτ : Real.exp τ = Real.exp ((1 - η) * τ) * Real.exp (η * τ) := by
    rw [← Real.exp_add]; ring_nf
  have hsplit : Mm - (Real.exp (η * τ))⁻¹ • correctorGuidingMean hJ s h η z m (.inr stored) (s + τ) =
      (Mm - (Real.exp ((1 - η) * τ) • m + Dl)) + ((Dl - Dt) + (1 - q) • Dt - (q * η) • Ft) := by
    rw [hG', eτ, hqdef]
    match_scalars <;> field_simp <;> ring
  rw [hsplit]
  have hDt := hΩsel (s + τ) ⟨by linarith, by linarith⟩
  have hFt : ‖Ft‖ ≤ Ω * τ := by
    have := norm_coarseCorrection_le hJ s hh z m stored
      (fun u hu => hΩsel u ⟨hu.1, hu.2.le⟩) (s + τ) ⟨by linarith, by linarith⟩
    simpa using this
  have t1 : ‖Mm - (Real.exp ((1 - η) * τ) • m + Dl)‖ ≤ ε := by rw [norm_sub_rev]; exact hsel
  have t2 : ‖Dl - Dt‖ ≤ 4 * picardMarkovConst J * η * Ω + 2 * ε := by
    rw [norm_sub_rev]; exact hlag
  have t3 : ‖(1 - q) • Dt‖ ≤ 2 * η * Ω := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) hDt (norm_nonneg _) (by linarith)
  have t4 : ‖(q * η) • Ft‖ ≤ η * Ω := by
    have hq0 : 0 ≤ q := by nlinarith
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h5 : q * η ≤ 1 * η := mul_le_mul_of_nonneg_right hq2 hη0.le
    have h6 : ‖Ft‖ ≤ Ω := hFt.trans (by nlinarith)
    nlinarith [mul_le_mul h5 h6 (norm_nonneg _) (by positivity)]
  have t5 : ‖(Dl - Dt) + (1 - q) • Dt - (q * η) • Ft‖ ≤
      ‖Dl - Dt‖ + ‖(1 - q) • Dt‖ + ‖(q * η) • Ft‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have t6 := norm_add_le (Mm - (Real.exp ((1 - η) * τ) • m + Dl))
    ((Dl - Dt) + (1 - q) • Dt - (q * η) • Ft)
  nlinarith


/-- **Proposition `prop:remaining-drift`** (v3, `eq:remaining-drift`) for the stored coarse (or Euler)
predictor, in the Gaussian-reference form of the corrector program.

For `0 < τ ≤ h`, the exact remaining drift along the Gaussian reference process
`(1+η)[m_{s+τ}(Z̃^G_{s+τ}) - m̂^G_{s+τ}]` (`correctorUnclippedDrift` at the clock time of `τ`, with the
reference law `Z̃^G_{s+τ} ∼ N(Z^G(s+τ), a/b² I)` entering through `Real.sqrt a • g`, `g ∼ γ_d`) lies in
`L^p(γ_d)` with norm at most
`(1+η)(64(1+1/c)√(a p) L + 3ε + (4κ_J+3) ηΩ)`, `a = e^{2ητ}-1`, `κ_J = 4e J(J+1)`.
Since `a ≤ 4ηh`, `κ_J ≲ J²` and `1+η ≤ 3/2`, this is `≲ ε + ηJ²Ω + √(ηhp) L`.

Hypotheses: `Ω` bounds `Ḟ` (Step 1 gives `Ω₀ ≲ √K₀ + ε`, `picard_selected_le_omega`,
`picard_panel_le_omega`); `L ≥ 1` bounds `|C_u(Z^P(u))|_F`; `R` satisfies the radius conditions of
`eq:guiding-radius` in the form needed by the Gaussian tilt estimate (`8C(K₀+(Ω+ε)²)/c ≤ R²`,
`(1+C)Ω + A₁ ≤ R`, `ηhpR² ≤ 1/16`). -/
theorem remainingDrift_lp_bound (hJ : 2 ≤ J) (s h η : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 2) (prior : Measure E) [IsProbabilityMeasure prior] (z m : E)
    (stored : CoarseStored J ι) {κ K0 ε Ω L R p : ℝ} (hκ : 0 < κ) (hK0 : 1 ≤ K0) (hε : 0 ≤ ε)
    (hp : 8 ≤ p) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hhτ : h ≤ Posterior.forwardMomentsTauStar κ)
    (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖m - Channel.posteriorMean prior s z‖ ≤ ε)
    (hres : PicardResidual hJ s h prior z m stored ε)
    (hΩsel : ∀ u ∈ Icc s (s + h), ‖coarseCorrectionDerivative hJ s h stored u‖ ≤ Ω)
    (hΩpanel : ∀ values, stored = some values → ∀ i : Fin J, ∀ y ∈ directCoarsePanel J s h i,
      ‖picardPiece hJ s h values i y‖ ≤ Ω)
    (hcov : ∀ u ∈ Icc s (s + h), Real.sqrt (Posterior.frobeniusSq
      (Posterior.channelCovarianceMatrix prior u (coarseStoredEval hJ s h z m stored u))) ≤ L)
    (hR2 : 8 * (Posterior.forwardMomentsConst κ * (K0 + (Ω + ε) ^ 2)) /
      Posterior.forwardMomentsExp κ ≤ R ^ 2)
    (hRa : (1 + Posterior.forwardMomentsConst κ) * Ω + picardA1 κ K0 ε ≤ R)
    (hprec : η * h * p * R ^ 2 ≤ 1 / 16) {τ : ℝ} (hτ : 0 < τ) (hτh : τ ≤ h) :
    MemLp (fun g => correctorUnclippedDrift hJ s h η z m (.inr stored) prior
      (correctorClock η τ) (Real.sqrt (correctorReferencePrecision η τ) • g)) (ENNReal.ofReal p)
      (stdGaussian E) ∧
    eLpNorm (fun g => correctorUnclippedDrift hJ s h η z m (.inr stored) prior
      (correctorClock η τ) (Real.sqrt (correctorReferencePrecision η τ) • g)) (ENNReal.ofReal p)
      (stdGaussian E) ≤
      ENNReal.ofReal ((1 + η) * (64 * (1 + 1 / Posterior.forwardMomentsExp κ) *
        Real.sqrt (correctorReferencePrecision η τ * p) * L +
        (3 * ε + (4 * picardMarkovConst J + 3) * η * Ω))) := by
  set C := Posterior.forwardMomentsConst κ with hC
  set c := Posterior.forwardMomentsExp κ with hcdef
  have hC1 : 1 ≤ C := forwardMomentsConst_ge_one κ
  have hc0 : 0 < c := Posterior.forwardMomentsExp_pos hκ
  have hΩ0 : 0 ≤ Ω := (norm_nonneg _).trans (hΩsel s ⟨le_rfl, by linarith⟩)
  have hτ1 : τ ≤ 1 := hτh.trans hh1
  have hlam : 0 < 1 - η := by linarith
  set τ' := (1 - η) * τ with hτ'def
  have hτ'0 : 0 < τ' := by positivity
  have hτ'le : τ' ≤ τ := by have := mul_pos hη0 hτ; rw [hτ'def]; linarith
  have hτ'star : τ' ≤ Posterior.forwardMomentsTauStar κ := by linarith
  set K := C * (K0 + (Ω + ε) ^ 2) with hKdef
  have hK1 : 1 ≤ K := by
    have h1 : K0 ≤ K0 + (Ω + ε) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    calc (1 : ℝ) ≤ 1 * K0 := by linarith
      _ ≤ C * K0 := mul_le_mul hC1 le_rfl (by linarith) (by linarith)
      _ ≤ K := mul_le_mul_of_nonneg_left h1 (by linarith)
  have hΩI : ∀ u ∈ Ico s (s + h), ‖coarseCorrectionDerivative hJ s h stored u‖ ≤ Ω :=
    fun u hu => hΩsel u ⟨hu.1, hu.2.le⟩
  have hFu : ‖coarseCorrection hJ s h z m stored (s + τ')‖ ≤ Ω := by
    have := norm_coarseCorrection_le hJ s hh z m stored hΩI (s + τ') ⟨by linarith, by linarith⟩
    have e : s + τ' - s = τ' := by ring
    rw [e] at this
    refine this.trans ?_
    calc Ω * τ' ≤ Ω * 1 := mul_le_mul_of_nonneg_left (by linarith) hΩ0
      _ = Ω := mul_one _
  -- the exponential moment at the nominal point `(s+τ', Z^P(s+τ'))`
  have hexp2 : Real.exp τ' ≤ 2 := by
    have := Posterior.exp_le_of_le_forwardMomentsTauStar hκ hτ'star
    linarith [min_le_right (κ / 2) 1]
  set Δ' : E := coarseCorrection hJ s h z m stored (s + τ') +
    (Real.exp τ' - 1) • (m - Channel.posteriorMean prior s z) with hΔ'
  have hΔ'n : ‖Δ'‖ ≤ Ω + ε := by
    refine (norm_add_le _ _).trans (add_le_add hFu ?_)
    rw [norm_smul, Real.norm_of_nonneg (by linarith [Real.one_le_exp hτ'0.le])]
    calc (Real.exp τ' - 1) * ‖m - Channel.posteriorMean prior s z‖ ≤ 1 * ε :=
      mul_le_mul (by linarith) hcache (norm_nonneg _) (by norm_num)
      _ = ε := one_mul _
  have hpt := coarseStoredEval_eq_channelEulerPoint prior hJ s h z m stored τ'
  obtain ⟨hm1, hm2, -, -⟩ := Posterior.forwardPosteriorMoments prior s τ' z Δ' hκ (by linarith) hm
    hτ'0.le hτ'star
  have hmom : Posterior.PosteriorExpMoment prior (s + τ') (coarseStoredEval hJ s h z m stored (s + τ')) c K := by
    rw [hpt]
    refine hm2.mono_budget ?_
    rw [hKdef]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have := pow_le_pow_left₀ (norm_nonneg _) hΔ'n 2
    linarith
  obtain ⟨hint, hK⟩ := PosteriorExpMoment.sq_form prior hc0.le hmom
  -- anchor offset
  have hβ := referenceAnchor_sub_le hJ s h η hh hh1 hη0 hη1 z m stored hΩsel hτ hτh
  have hMm : ‖Channel.posteriorMean prior (s + τ') (coarseStoredEval hJ s h z m stored (s + τ')) -
      Real.exp τ' • m‖ ≤ picardA1 κ K0 ε + C * Ω := by
    have := norm_sub_exp_smul_cache_le hJ s prior hκ (by linarith) z m stored hm hcache hτ'0.le
      hτ'star (Channel.posteriorMean prior (s + τ')
        (coarseStoredEval hJ s h z m stored (s + τ'))) (h := h)
      (by rw [sub_self, norm_zero]; exact hε)
    refine this.trans ?_
    have : C * ‖coarseCorrection hJ s h z m stored (s + τ')‖ ≤ C * Ω :=
      mul_le_mul_of_nonneg_left hFu (by linarith)
    have e : picardA1 κ K0 ε = (3 + C) * ε + C * Real.sqrt K0 := rfl
    linarith
  have hanchor : ‖correctorReferenceAnchor hJ s h η z m (.inr stored) τ -
      Channel.posteriorMean prior (s + τ') (coarseStoredEval hJ s h z m stored (s + τ'))‖ ≤ R := by
    have hsplit : correctorReferenceAnchor hJ s h η z m (.inr stored) τ -
        Channel.posteriorMean prior (s + τ') (coarseStoredEval hJ s h z m stored (s + τ')) =
        (correctorReferenceAnchor hJ s h η z m (.inr stored) τ - Real.exp τ' • m) +
        (Real.exp τ' • m - Channel.posteriorMean prior (s + τ')
          (coarseStoredEval hJ s h z m stored (s + τ'))) := by abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev (Real.exp τ' • m)]
    linarith
  -- discrepancy
  have hD := referenceDiscrepancy_le hJ s h η hh hh1 hη0 hη1 prior z m stored hε hres hΩsel hΩpanel
    hτ hτh
  -- precision
  have hsmall := precision_small hη0 hη1 hτ hτh hh1 (by linarith) hprec
  have ha0 := correctorReferencePrecision_pos hη0 hτ
  have key := correctorUnclippedDrift_referenceGaussian_memLp_bound hJ s h z m (.inr stored) prior
    hη0 hτ p c K R (3 * ε + (4 * picardMarkovConst J + 3) * η * Ω) (by linarith) hc0 hK1
    (by linarith)
  dsimp only at key
  obtain ⟨hmemLp, hnorm⟩ := key hsmall hR2 hanchor hint hK hD
  refine ⟨hmemLp, hnorm.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hLu := hcov (s + τ') ⟨by linarith, by linarith⟩
  have hexpt : Real.exp (-c * R ^ 2 / 8) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ c * R ^ 2 := by positivity
    linarith
  have hsq : 0 ≤ Real.sqrt (correctorReferencePrecision η τ * p) := Real.sqrt_nonneg _
  have h32 : 0 ≤ 32 * (1 + 1 / c) * Real.sqrt (correctorReferencePrecision η τ * p) := by positivity
  have hfrob : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s + τ')
      (coarseStoredEval hJ s h z m stored (s + τ')))) + Real.exp (-c * R ^ 2 / 8) ≤ 2 * L := by
    linarith
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hthis := mul_le_mul_of_nonneg_left hfrob h32
  have hmain : 32 * (1 + 1 / c) * Real.sqrt (correctorReferencePrecision η τ * p) *
      (Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s + τ')
        (coarseStoredEval hJ s h z m stored (s + τ')))) + Real.exp (-c * R ^ 2 / 8)) ≤
      64 * (1 + 1 / c) * Real.sqrt (correctorReferencePrecision η τ * p) * L := by
    linarith
  exact add_le_add hmain le_rfl


/-- `Ω₀ ≤ A (√K₀ + ε)` with `A = (3+C)e^C`: the explicit form of `Ω ≲ √K₀ + ε`. -/
def remainingDriftOmegaConst (κ : ℝ) : ℝ :=
  (3 + Posterior.forwardMomentsConst κ) * Real.exp (Posterior.forwardMomentsConst κ)

theorem picardOmega_le_const {κ K0 ε : ℝ} :
    picardOmega κ K0 ε ≤ remainingDriftOmegaConst κ * (Real.sqrt K0 + ε) := by
  have hC := (Posterior.forwardMomentsConst_pos κ).le
  have hs := Real.sqrt_nonneg K0
  unfold picardOmega picardA1 remainingDriftOmegaConst
  have := (Real.exp_pos (Posterior.forwardMomentsConst κ)).le
  have h1 : (3 + Posterior.forwardMomentsConst κ) * ε +
      Posterior.forwardMomentsConst κ * Real.sqrt K0 ≤
      (3 + Posterior.forwardMomentsConst κ) * (Real.sqrt K0 + ε) := by nlinarith
  calc _ ≤ (3 + Posterior.forwardMomentsConst κ) * (Real.sqrt K0 + ε) *
        Real.exp (Posterior.forwardMomentsConst κ) := mul_le_mul_of_nonneg_right h1 this
    _ = _ := by ring

/-- The radius constant of `eq:guiding-radius` (in the form required by the Gaussian tilt estimate):
`R² ≥ C_R(κ)(K₀ + ε²)` implies both `8C(K₀+(Ω₀+ε)²)/c ≤ R²` and `(1+C)Ω₀ + A₁ ≤ R`. -/
def remainingDriftRadiusConst (κ : ℝ) : ℝ :=
  max (8 * Posterior.forwardMomentsConst κ * (1 + 2 * (remainingDriftOmegaConst κ + 1) ^ 2) /
      Posterior.forwardMomentsExp κ)
    (2 * ((1 + Posterior.forwardMomentsConst κ) * remainingDriftOmegaConst κ + 3 +
      Posterior.forwardMomentsConst κ) ^ 2)

theorem remainingDrift_radius {κ K0 ε R : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hε : 0 ≤ ε) (hR : 1 ≤ R)
    (hrad : remainingDriftRadiusConst κ * (K0 + ε ^ 2) ≤ R ^ 2) :
    8 * (Posterior.forwardMomentsConst κ * (K0 + (picardOmega κ K0 ε + ε) ^ 2)) /
        Posterior.forwardMomentsExp κ ≤ R ^ 2 ∧
      (1 + Posterior.forwardMomentsConst κ) * picardOmega κ K0 ε + picardA1 κ K0 ε ≤ R := by
  set C := Posterior.forwardMomentsConst κ with hC
  set c := Posterior.forwardMomentsExp κ with hc
  set A := remainingDriftOmegaConst κ with hA
  have hC0 : 0 < C := Posterior.forwardMomentsConst_pos κ
  have hc0 : 0 < c := Posterior.forwardMomentsExp_pos hκ
  have hA0 : 0 ≤ A := by
    have := (Real.exp_pos C).le
    rw [hA, remainingDriftOmegaConst]; positivity
  have hs := Real.sqrt_nonneg K0
  have hsq := Real.sq_sqrt hK0
  have hΩ := picardOmega_le_const (κ := κ) (K0 := K0) (ε := ε)
  have hΩ0 := picardOmega_nonneg (κ := κ) (K0 := K0) hε
  have hxy : (Real.sqrt K0 + ε) ^ 2 ≤ 2 * (K0 + ε ^ 2) := by nlinarith [sq_nonneg (Real.sqrt K0 - ε)]
  have hmax1 : 8 * C * (1 + 2 * (A + 1) ^ 2) / c ≤ remainingDriftRadiusConst κ := le_max_left _ _
  have hmax2 : 2 * ((1 + C) * A + 3 + C) ^ 2 ≤ remainingDriftRadiusConst κ := le_max_right _ _
  have hK : 0 ≤ K0 + ε ^ 2 := by positivity
  constructor
  · rw [div_le_iff₀ hc0]
    have h1 : picardOmega κ K0 ε + ε ≤ (A + 1) * (Real.sqrt K0 + ε) := by nlinarith
    have h2 : (picardOmega κ K0 ε + ε) ^ 2 ≤ (A + 1) ^ 2 * (2 * (K0 + ε ^ 2)) := by
      calc _ ≤ ((A + 1) * (Real.sqrt K0 + ε)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = (A + 1) ^ 2 * (Real.sqrt K0 + ε) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hxy (by positivity)
    have h3 : K0 + (picardOmega κ K0 ε + ε) ^ 2 ≤ (1 + 2 * (A + 1) ^ 2) * (K0 + ε ^ 2) := by
      nlinarith [sq_nonneg ε]
    have h4 : 8 * C * (1 + 2 * (A + 1) ^ 2) / c * (K0 + ε ^ 2) ≤ R ^ 2 :=
      (mul_le_mul_of_nonneg_right hmax1 hK).trans hrad
    have h5 : 8 * C * (1 + 2 * (A + 1) ^ 2) / c * (K0 + ε ^ 2) * c =
        8 * C * (1 + 2 * (A + 1) ^ 2) * (K0 + ε ^ 2) := by field_simp
    calc 8 * (C * (K0 + (picardOmega κ K0 ε + ε) ^ 2)) =
        8 * C * (K0 + (picardOmega κ K0 ε + ε) ^ 2) := by ring
      _ ≤ 8 * C * ((1 + 2 * (A + 1) ^ 2) * (K0 + ε ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 8 * C * (1 + 2 * (A + 1) ^ 2) / c * (K0 + ε ^ 2) * c := by field_simp
      _ ≤ R ^ 2 * c := mul_le_mul_of_nonneg_right h4 hc0.le
  · have h1 : (1 + C) * picardOmega κ K0 ε + picardA1 κ K0 ε ≤
        ((1 + C) * A + 3 + C) * (Real.sqrt K0 + ε) := by
      have : picardA1 κ K0 ε ≤ (3 + C) * (Real.sqrt K0 + ε) := by
        unfold picardA1; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hΩ (by positivity : (0 : ℝ) ≤ 1 + C)]
    refine h1.trans ?_
    have hB : 0 ≤ ((1 + C) * A + 3 + C) * (Real.sqrt K0 + ε) := by positivity
    have : (((1 + C) * A + 3 + C) * (Real.sqrt K0 + ε)) ^ 2 ≤ R ^ 2 := by
      calc _ = ((1 + C) * A + 3 + C) ^ 2 * (Real.sqrt K0 + ε) ^ 2 := by ring
        _ ≤ ((1 + C) * A + 3 + C) ^ 2 * (2 * (K0 + ε ^ 2)) :=
            mul_le_mul_of_nonneg_left hxy (by positivity)
        _ = 2 * ((1 + C) * A + 3 + C) ^ 2 * (K0 + ε ^ 2) := by ring
        _ ≤ remainingDriftRadiusConst κ * (K0 + ε ^ 2) := mul_le_mul_of_nonneg_right hmax2 hK
        _ ≤ R ^ 2 := hrad
    exact le_of_sq_le_sq this (by linarith)


/-- The absolute constant of `eq:remaining-drift` (a function of the exponent `κ` of the starting moment
bound only). -/
def remainingDriftConst (κ : ℝ) : ℝ :=
  192 * (1 + 1 / Posterior.forwardMomentsExp κ) + 5 +
    66 * Real.exp 1 * remainingDriftOmegaConst κ

theorem picardMarkovConst_ge_one (J : ℕ) (hJ : 2 ≤ J) : 1 ≤ picardMarkovConst J := by
  unfold picardMarkovConst
  have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp 1 - 2) (by linarith : (0 : ℝ) ≤ (J : ℝ))]

theorem remaining_final_arith {u ε P XL S D eA : ℝ} (hu : 0 ≤ u) (hε : 0 ≤ ε) (hP : 0 ≤ P)
    (hXL : 0 ≤ XL) (heA : 0 ≤ eA) (p1 : S ≤ 128 * u * XL) (p2 : D ≤ 42 * eA * P) :
    S + (3 * ε + D) ≤ 2 / 3 * ((192 * u + 5 + 66 * eA) * (ε + P + XL)) := by
  nlinarith [mul_nonneg hu hε, mul_nonneg hu hP, mul_nonneg heA hε, mul_nonneg heA hXL,
    mul_nonneg heA hP, mul_nonneg hu hXL]

/-- **`prop:remaining-drift`, final form (`eq:remaining-drift`).** Under the hypotheses of the proposition
(starting moment bound with exponent `κ` and budget `K₀ ≥ 1`, cache error `ε`, residual and covariance
bounds, radius condition `R² ≥ C_R(K₀+ε²)`, `ηhpR² ≤ c`), the exact remaining drift along the Gaussian
reference process, `(1+η)[m_{s+τ}(Z̃^G_{s+τ}) - m̂^G_{s+τ}]`, has `L^p` norm at most
`C (ε + ηJ²(√K₀+ε) + √(ηhp) L)` for every `0 < τ ≤ h`.  Here `Ω ≲ √K₀+ε` is Step 1. -/
theorem remainingDrift_lp_bound_doc (hJ : 2 ≤ J) (s h η : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (prior : Measure E) [IsProbabilityMeasure prior] (z m : E)
    (stored : CoarseStored J ι) {κ K0 ε L R p : ℝ} (hκ : 0 < κ) (hK0 : 1 ≤ K0) (hε : 0 ≤ ε)
    (hp : 8 ≤ p) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hhτ : h ≤ Posterior.forwardMomentsTauStar κ)
    (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖m - Channel.posteriorMean prior s z‖ ≤ ε)
    (hres : PicardResidual hJ s h prior z m stored ε)
    (hcov : ∀ u ∈ Icc s (s + h), Real.sqrt (Posterior.frobeniusSq
      (Posterior.channelCovarianceMatrix prior u (coarseStoredEval hJ s h z m stored u))) ≤ L)
    (hrad : remainingDriftRadiusConst κ * (K0 + ε ^ 2) ≤ R ^ 2)
    (hprec : η * h * p * R ^ 2 ≤ 1 / 16) {τ : ℝ} (hτ : 0 < τ) (hτh : τ ≤ h) :
    MemLp (fun g => correctorUnclippedDrift hJ s h η z m (.inr stored) prior
      (correctorClock η τ) (Real.sqrt (correctorReferencePrecision η τ) • g)) (ENNReal.ofReal p)
      (stdGaussian E) ∧
    eLpNorm (fun g => correctorUnclippedDrift hJ s h η z m (.inr stored) prior
      (correctorClock η τ) (Real.sqrt (correctorReferencePrecision η τ) • g)) (ENNReal.ofReal p)
      (stdGaussian E) ≤
      ENNReal.ofReal (remainingDriftConst κ *
        (ε + η * (J : ℝ) ^ 2 * (Real.sqrt K0 + ε) + Real.sqrt (η * h * p) * L)) := by
  set C := Posterior.forwardMomentsConst κ with hC
  set c := Posterior.forwardMomentsExp κ with hcdef
  set A := remainingDriftOmegaConst κ with hA
  have hc0 : 0 < c := Posterior.forwardMomentsExp_pos hκ
  have hΩ0 := picardOmega_nonneg (κ := κ) (K0 := K0) hε
  have hΩA := picardOmega_le_const (κ := κ) (K0 := K0) (ε := ε)
  have hA0 : 0 ≤ A := by
    have := (Real.exp_pos C).le
    have := (Posterior.forwardMomentsConst_pos κ).le
    rw [hA, remainingDriftOmegaConst]; positivity
  have hsel := picard_selected_le_omega hJ s hh hh1 hκ (by linarith) hm hcache hhτ hres.selected
  have hpan : ∀ values, stored = some values → ∀ i : Fin J, ∀ y ∈ directCoarsePanel J s h i,
      ‖picardPiece hJ s h values i y‖ ≤ picardOmega κ K0 ε := by
    intro values hs i y hy
    subst hs
    exact picard_panel_le_omega hJ s hh hh1 hκ (by linarith) hm hcache hhτ hres i y hy
  obtain ⟨hR2, hRa⟩ := remainingDrift_radius hκ (by linarith) hε hR hrad
  obtain ⟨hmem, hnorm⟩ := remainingDrift_lp_bound hJ s h η hh hh1 hη0 hη1 prior z m stored hκ hK0 hε
    hp hL hR hhτ hm hcache hres hsel hpan hcov hR2 hRa hprec hτ hτh
  refine ⟨hmem, hnorm.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hκJ := picardMarkovConst_le J hJ
  have hκJ1 := picardMarkovConst_ge_one J hJ
  have hX0 : 0 ≤ Real.sqrt (η * h * p) := Real.sqrt_nonneg _
  have hap : correctorReferencePrecision η τ * p ≤ (2 * Real.sqrt (η * h * p)) ^ 2 := by
    have h2 : 2 * η * τ ≤ 1 := by nlinarith
    have ha := correctorReferencePrecision_le_v3 hη0 hτ.le h2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h3 : 4 * η * τ ≤ 4 * η * h := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (ha.trans h3) (by linarith : (0 : ℝ) ≤ p)]
  have hsq : Real.sqrt (correctorReferencePrecision η τ * p) ≤ 2 * Real.sqrt (η * h * p) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hap⟩
  set X := Real.sqrt (η * h * p) with hXdef
  set Y := Real.sqrt K0 + ε with hY
  have hY0 : 0 ≤ Y := by positivity
  have hJ2 : (0 : ℝ) ≤ (J : ℝ) ^ 2 := by positivity
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hcc : 0 ≤ 1 + 1 / c := by positivity
  -- pieces
  have p1 : 64 * (1 + 1 / c) * Real.sqrt (correctorReferencePrecision η τ * p) * L ≤
      128 * (1 + 1 / c) * (X * L) := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 64 * (1 + 1 / c))
    have := mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ L)
    nlinarith
  have p2 : (4 * picardMarkovConst J + 3) * η * picardOmega κ K0 ε ≤
      42 * (Real.exp 1 * A) * (η * (J : ℝ) ^ 2 * Y) := by
    have h1 : (4 * picardMarkovConst J + 3) ≤ 7 * picardMarkovConst J := by linarith
    have h2 : 7 * picardMarkovConst J ≤ 42 * Real.exp 1 * (J : ℝ) ^ 2 := by linarith
    have h3 : picardOmega κ K0 ε ≤ A * Y := hΩA
    calc (4 * picardMarkovConst J + 3) * η * picardOmega κ K0 ε
        ≤ (42 * Real.exp 1 * (J : ℝ) ^ 2) * η * (A * Y) := by
          apply mul_le_mul _ h3 hΩ0 (by positivity)
          exact mul_le_mul_of_nonneg_right (h1.trans h2) hη0.le
      _ = 42 * (Real.exp 1 * A) * (η * (J : ℝ) ^ 2 * Y) := by ring
  have hη32 : 1 + η ≤ 3 / 2 := by linarith
  have hCf : remainingDriftConst κ = 192 * (1 + 1 / c) + 5 + 66 * (Real.exp 1 * A) := by
    unfold remainingDriftConst; ring
  have hinner : 0 ≤ ε + η * (J : ℝ) ^ 2 * Y + X * L := by positivity
  have hP : 0 ≤ η * (J : ℝ) ^ 2 * Y := by positivity
  have hXL : 0 ≤ X * L := by positivity
  have hfin : 64 * (1 + 1 / c) * Real.sqrt (correctorReferencePrecision η τ * p) * L +
      (3 * ε + (4 * picardMarkovConst J + 3) * η * picardOmega κ K0 ε) ≤
      (2 / 3 : ℝ) * (remainingDriftConst κ * (ε + η * (J : ℝ) ^ 2 * Y + X * L)) := by
    rw [hCf]
    exact remaining_final_arith hcc hε hP hXL (by positivity) p1 p2
  have hmul : (1 + η) * (64 * (1 + 1 / c) * Real.sqrt (correctorReferencePrecision η τ * p) * L +
      (3 * ε + (4 * picardMarkovConst J + 3) * η * picardOmega κ K0 ε)) ≤
      3 / 2 * ((2 / 3 : ℝ) * (remainingDriftConst κ * (ε + η * (J : ℝ) ^ 2 * Y + X * L))) := by
    refine mul_le_mul hη32 hfin ?_ (by norm_num)
    positivity
  have e : remainingDriftConst κ * (ε + η * (J : ℝ) ^ 2 * (Real.sqrt K0 + ε) +
      Real.sqrt (η * h * p) * L) =
      remainingDriftConst κ * (ε + η * (J : ℝ) ^ 2 * Y + X * L) := rfl
  rw [e]
  refine hmul.trans (le_of_eq ?_)
  ring

end SqrtDiffusion.Algorithm.Execution
