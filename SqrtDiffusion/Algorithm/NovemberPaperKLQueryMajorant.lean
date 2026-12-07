import SqrtDiffusion.Algorithm.NovemberPaperKLActualConclusion

/-! A genuine measurable, integrable query majorant on the same tape.
The expected query bound also holds as an upper expectation, independent
of how an interpreter's trace type is encoded as a measurable space. -/
noncomputable section
open MeasureTheory Set
open SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
open CappedFORS
variable {d : ℕ} (X : PaperPhysicalInput d) (B : PaperUniversalPredata)
local notation "V" => EuclideanSpace ℝ (Fin d)

def finalKLQueryMajorant (C : ℝ) :
    X.KLAugmentedSeed B (W := X.PaperFORSTape C) → ℝ≥0∞ :=
  Sum.elim
    (fun _ => ENNReal.ofReal (paperLiteralQueryConstant B * X.L^5 * cappedQueryShape X.ds X.η X.L))
    (fun _ => ENNReal.ofReal (hardQueryCoeff C (Real.exp (-2)) * (X.ds*X.L^4+X.L^5)))

theorem finalKLQueryMajorant_measurable (C : ℝ) : Measurable (X.finalKLQueryMajorant B C) :=
  measurable_const.sumElim measurable_const

theorem finalKLQueryMajorant_pointwise (C : ℝ) (hC : 1≤C)
    (score : ℝ → V → V) (w : X.KLAugmentedSeed B (W := X.PaperFORSTape C)) :
    ((ScoreProgram.run score (X.finalKLProgram B C w)).2.length : ℝ≥0∞) ≤
      X.finalKLQueryMajorant B C w := by
  rw [←ENNReal.ofReal_natCast]
  cases w with
  | inl w =>
    exact ENNReal.ofReal_le_ofReal (X.paidProgramOnTape_replies_bound B w (ScoreProgram.run_replies score _))
  | inr w => exact ENNReal.ofReal_le_ofReal (X.paperFORSProgram_count C hC score w)

theorem finalKLQueryMajorant_expected (C : ℝ) (hC : 1≤C) :
    (∫⁻ w, X.finalKLQueryMajorant B C w ∂X.finalKLInput B C) ≤
      ENNReal.ofReal ((paperLiteralQueryConstant B+2*hardQueryCoeff C (Real.exp (-2)))*
        X.L^5*cappedQueryShape X.ds X.η X.L) := by
  let Qm := paperLiteralQueryConstant B*X.L^5*cappedQueryShape X.ds X.η X.L
  let Kf := hardQueryCoeff C (Real.exp (-2))
  let Qf := Kf*(X.ds*X.L^4+X.L^5)
  let θ := X.fallbackWeight
  have hKf : 0≤Kf := (hardQueryCoeff_pos hC (Real.exp_pos (-2))).le
  have hL : 1≤X.L := (by norm_num : (1:ℝ)≤2).trans (X.L_gt_two B).le
  have hds := zero_le_one.trans X.intrinsicOne
  have hL0 := zero_le_one.trans hL
  have hη := X.etaPos
  have hShape := zero_le_one.trans (one_le_cappedQueryShape hds hη.le hL)
  have hCm := (paperLiteralQueryConstant_pos B).le
  have hj := X.fallbackWeight_deterministic_capped_query B hCm hKf
    (Qm:=Qm) (Qf:=Qf) le_rfl le_rfl
  have h0 : 0≤Qm := by dsimp only [Qm]; positivity
  have hf : 0≤Qf := by dsimp only [Qf]; positivity
  have hθ0 : 0≤θ := X.fallbackWeight_pos.le
  have hθ1 : θ≤1 := (X.fallbackWeight_lt_one B).le
  calc
    _ = ENNReal.ofReal (1-θ)*ENNReal.ofReal Qm+ENNReal.ofReal θ*ENNReal.ofReal Qf := by
      rw [finalKLInput,klAugmentedInput,finalKLQueryMajorant,
        paidBranch_lintegral _ _ _ _ _ measurable_const measurable_const]
      simp only [θ,Qm,Qf,Kf,lintegral_const,measure_univ,mul_one]
    _ = ENNReal.ofReal ((1-θ)*Qm+θ*Qf) := by
      rw [←ENNReal.ofReal_mul (sub_nonneg.mpr hθ1),←ENNReal.ofReal_mul hθ0,
        ←ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ1) h0) (mul_nonneg hθ0 hf)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hj

end SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
