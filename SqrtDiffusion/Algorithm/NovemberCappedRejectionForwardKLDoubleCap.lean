import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLBudget

/-! Truncating the per-attempt work and capping the number of attempts
are separate operations. A pointwise relative loss of accepted submeasure
under the former gives a multiplicative domination of the *normalized*
accepted law, provided truncation never adds successful attempts. The
finite rejection loop then supplies the second survival factor. -/
open MeasureTheory InformationTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Simulation
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

theorem normalizedAccepted_dominates_screened (μ : Measure Ω)
    (base screened : Ω → Bool) (proposal : Ω → E) (r : ℝ≥0∞)
    (hsub : μ (acceptanceEvent screened) ≤ μ (acceptanceEvent base))
    (hretain : r • singleAccepted μ base proposal ≤ singleAccepted μ screened proposal) :
    r • normalizedAccepted μ base proposal ≤ normalizedAccepted μ screened proposal := by
  intro s
  simp only [normalizedAccepted,Measure.smul_apply,smul_eq_mul]
  have h := hretain s
  change r*singleAccepted μ base proposal s ≤ singleAccepted μ screened proposal s at h
  calc
    r*((μ (acceptanceEvent base))⁻¹*singleAccepted μ base proposal s) =
        (μ (acceptanceEvent base))⁻¹*(r*singleAccepted μ base proposal s) := by ac_rfl
    _ ≤ _ := mul_le_mul (ENNReal.inv_le_inv.mpr hsub) h bot_le bot_le

/-- The branch omitted by `screened` is charged proportionally under the
ideal accepted submeasure, not by a false absolute-error-to-KL argument. -/
theorem paid_screened_rejection_survival (μ : Measure Ω) [IsProbabilityMeasure μ]
    (base screened : Ω → Bool) (proposal : Ω → E) (fallback : E) (R : ℕ)
    (ha : Measurable screened) (hp : Measurable proposal)
    (hp₀ : μ (acceptanceEvent screened) ≠ 0) (r : ℝ≥0∞)
    (hsub : ∀ ω, screened ω = true → base ω = true)
    (hretain : r • singleAccepted μ base proposal ≤ singleAccepted μ screened proposal) :
    ((1-μ (rejectionEvent screened)^R)*r) • normalizedAccepted μ base proposal ≤
      outputLaw μ screened proposal fallback R := by
  have hinner := normalizedAccepted_dominates_screened μ base screened proposal r
    (measure_mono hsub) hretain
  have houter := survivingMass_smul_normalizedAccepted_le μ screened proposal fallback ha hp hp₀ R
  rw [← smul_smul]
  apply le_trans _ houter
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hinner s) bot_le

/-- Real weights suitable for the schedule theorem. The pointwise inner
loss `u` and exhaustion probability upper bound `v` are accounted
separately; their product survival is at least `1-u-v`. -/
theorem paid_two_loss_rejection_row (μ : Measure Ω) [IsProbabilityMeasure μ]
    (base screened : Ω → Bool) (proposal : Ω → E) (fallback : E) (R : ℕ)
    (ha : Measurable screened) (hp : Measurable proposal)
    (hp₀ : μ (acceptanceEvent screened) ≠ 0) {u v : ℝ}
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1)
    (hsub : ∀ ω, screened ω = true → base ω = true)
    (hretain : ENNReal.ofReal (1-u) • singleAccepted μ base proposal ≤ singleAccepted μ screened proposal)
    (houter : μ (rejectionEvent screened)^R ≤ ENNReal.ofReal v) :
    ENNReal.ofReal ((1-v)*(1-u)) • normalizedAccepted μ base proposal ≤
      outputLaw μ screened proposal fallback R := by
  refine le_trans ?_ (paid_screened_rejection_survival μ base screened proposal fallback R
    ha hp hp₀ (ENNReal.ofReal (1-u)) hsub hretain)
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr hv₁), ENNReal.ofReal_sub 1 hv₀, ENNReal.ofReal_one]
  intro s
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (tsub_le_tsub_left houter _) bot_le) bot_le

/-- If every base attempt succeeds with probability at least p, a screen
that retains at least one half of the accepted submeasure still has
one-attempt rejection probability at most exp(-p/2). -/
theorem paid_screened_acceptance_lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    (base screened : Ω → Bool) (proposal : Ω → E) (ha : Measurable screened) (hp : Measurable proposal)
    {u p : ℝ} (hu : u ≤ 1/2) (hp0 : 0 < p)
    (hbase : ENNReal.ofReal p ≤ μ (acceptanceEvent base))
    (hretain : ENNReal.ofReal (1-u) • singleAccepted μ base proposal ≤ singleAccepted μ screened proposal) :
    μ (acceptanceEvent screened) ≠ 0 ∧
    μ (rejectionEvent screened) ≤ ENNReal.ofReal (Real.exp (-(p/2))) := by
  have hr := hretain univ
  simp only [Measure.smul_apply,smul_eq_mul,singleAccepted_univ μ base proposal hp,
    singleAccepted_univ μ screened proposal hp] at hr
  have hhalf : ENNReal.ofReal (p/2) ≤ μ (acceptanceEvent screened) := by
    refine le_trans ?_ hr
    calc
      _ = ENNReal.ofReal ((1/2)*p) := by congr 1; ring
      _ = ENNReal.ofReal (1/2)*ENNReal.ofReal p := ENNReal.ofReal_mul (by norm_num)
      _ ≤ _ := mul_le_mul (ENNReal.ofReal_le_ofReal (by linarith only [hu])) hbase bot_le bot_le
  have h0 := (ENNReal.ofReal_pos.mpr (half_pos hp0)).trans_le hhalf
  have he : 1 ≤ Real.exp (-(p/2)) + p/2 := by
    have := Real.add_one_le_exp (-(p/2)); linarith only [this]
  have he' : (1:ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-(p/2))) + μ (acceptanceEvent screened) := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-(p/2))+p/2) := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal he
      _ ≤ _ := by rw [ENNReal.ofReal_add (Real.exp_pos _).le (half_pos hp0).le]; gcongr
  refine ⟨h0.ne',?_⟩
  rw [rejection_eq_one_sub μ screened ha,tsub_le_iff_right]
  exact he'

end SqrtDiffusion.Simulation
