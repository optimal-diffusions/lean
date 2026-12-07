import SqrtDiffusion.Algorithm.NovemberPaperKLConditionalExecutable

/-! The rare coin preserves the main query rate from a deterministic
fallback budget. No uncapped runtime expectation is required. -/
noncomputable section
open MeasureTheory SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
variable {d : ℕ} {W : Type*} [MeasurableSpace W]
local notation "V" => EuclideanSpace ℝ (Fin d)
variable (X : PaperPhysicalInput d) (B : PaperUniversalPredata)

theorem klAugmentedQuery_expectation_of_hard_fallback (S : Measure W) [IsProbabilityMeasure S]
    (F : W → ScoreProgram (Fin d) V) (score : ℝ → V → V)
    {Kf : ℝ} (hKf : 0 ≤ Kf)
    (hF : ∀ w, ((ScoreProgram.run score (F w)).2.length : ℝ) ≤ Kf*(X.ds*X.L^4+X.L^5)) :
    (∫⁻ w, ((ScoreProgram.run score (X.klAugmentedProgram B F w)).2.length : ℝ≥0∞)
      ∂X.klAugmentedInput B S) ≤
    ENNReal.ofReal ((paperLiteralQueryConstant B+2*Kf)*X.L^5*cappedQueryShape X.ds X.η X.L) := by
  let θ := X.fallbackWeight
  let Qm := paperLiteralQueryConstant B*X.L^5*cappedQueryShape X.ds X.η X.L
  let Qf := Kf*(X.ds*X.L^4+X.L^5)
  let p := fun (_ : V × (Fin (X.M B) → X.PaidRoundSeed B)) => ENNReal.ofReal Qm
  let q := fun (_ : W) => ENNReal.ofReal Qf
  have hL : 1 ≤ X.L := (by norm_num : (1:ℝ)≤2).trans (X.L_gt_two B).le
  have hL0 : 0 ≤ X.L := zero_le_one.trans hL
  have hd : 0 ≤ X.ds := zero_le_one.trans X.intrinsicOne
  have hη := X.etaPos
  have hC := (paperLiteralQueryConstant_pos B).le
  have hshape := (zero_le_one.trans (one_le_cappedQueryShape hd hη.le hL))
  have hp0 : 0 ≤ Qm := by dsimp only [Qm]; positivity
  have hq0 : 0 ≤ Qf := by dsimp only [Qf]; positivity
  have hp : Measurable p := measurable_const
  have hq : Measurable q := measurable_const
  have hup (w : X.KLAugmentedSeed B (W := W)) :
      ((ScoreProgram.run score (X.klAugmentedProgram B F w)).2.length : ℝ≥0∞) ≤ Sum.elim p q w := by
    cases w with
    | inl w =>
      change ((ScoreProgram.run score (X.paidProgramOnTape B w)).2.length : ℝ≥0∞) ≤ ENNReal.ofReal Qm
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (X.paidProgramOnTape_replies_bound B w (ScoreProgram.run_replies score _))
    | inr w =>
      change ((ScoreProgram.run score (F w)).2.length : ℝ≥0∞) ≤ ENNReal.ofReal Qf
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hF w)
  have hθ0 : 0 ≤ θ := X.fallbackWeight_pos.le
  have hθ1 : θ ≤ 1 := (X.fallbackWeight_lt_one B).le
  have h := X.fallbackWeight_deterministic_capped_query B hC hKf (Qm := Qm) (Qf := Qf) le_rfl le_rfl
  calc
    _ ≤ ∫⁻ w, Sum.elim p q w ∂X.klAugmentedInput B S := lintegral_mono hup
    _ = ENNReal.ofReal (1-θ)*ENNReal.ofReal Qm + ENNReal.ofReal θ*ENNReal.ofReal Qf := by
      rw [klAugmentedInput,paidBranch_lintegral _ _ _ _ _ hp hq]
      simp only [θ,p,q,lintegral_const,measure_univ,mul_one]
    _ = ENNReal.ofReal ((1-θ)*Qm+θ*Qf) := by
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hθ1), ← ENNReal.ofReal_mul hθ0,
        ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ1) hp0) (mul_nonneg hθ0 hq0)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal h

end SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
