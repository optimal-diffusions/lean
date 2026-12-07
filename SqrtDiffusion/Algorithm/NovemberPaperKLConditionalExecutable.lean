import SqrtDiffusion.Algorithm.NovemberPaperRareKLPaidBranch

/-! Conditional assembly of the two branches of the manuscript KL variant.
The external fallback is an actual seed-driven score program; only its own
KL inequality and oracle-work guarantees are left as explicit inputs. -/
noncomputable section
open MeasureTheory Set InformationTheory
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d : ℕ} {W : Type*} [MeasurableSpace W]
local notation "V" => EuclideanSpace ℝ (Fin d)

namespace PaperPhysicalInput
variable (X : PaperPhysicalInput d) (B : PaperUniversalPredata)

abbrev KLAugmentedSeed := (V × (Fin (X.M B) → X.PaidRoundSeed B)) ⊕ W

def klAugmentedInput (S : Measure W) : Measure (X.KLAugmentedSeed B (W := W)) :=
  paidBranchInput (X.paidInputLaw B) S X.fallbackWeight

def klAugmentedProgram (F : W → ScoreProgram (Fin d) V) : X.KLAugmentedSeed B (W := W) → ScoreProgram (Fin d) V :=
  paidBranchProgram (X.paidProgramOnTape B) F

theorem klAugmentedOutput_exact (S : Measure W) (F : W → ScoreProgram (Fin d) V)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (hF : Measurable (fun w => (ScoreProgram.run score (F w)).1)) :
    (X.klAugmentedInput B S).map (fun w => (ScoreProgram.run score (X.klAugmentedProgram B F w)).1) =
      probabilityMixture (X.algorithmOutput B score hs)
        (S.map (fun w => (ScoreProgram.run score (F w)).1)) X.fallbackWeight := by
  let p := fun w => (ScoreProgram.run score (X.paidProgramOnTape B w)).1
  let q := fun w => (ScoreProgram.run score (F w)).1
  have he : (fun w => (ScoreProgram.run score (X.klAugmentedProgram B F w)).1) = Sum.elim p q := by
    funext w
    cases w <;> rfl
  rw [he,klAugmentedInput,paidBranch_map_output _ _ _ _ _
    (X.paidProgramOnTape_measurable B score hs) hF]
  rw [show (X.paidInputLaw B).map p = X.algorithmOutput B score hs from X.paidProgramOnTape_outputLaw B score hs]

theorem klAugmentedQuery_tail (S : Measure W) [IsProbabilityMeasure S]
    (F : W → ScoreProgram (Fin d) V) (score : ℝ → V → V) :
    X.klAugmentedInput B S
      {w | paperLiteralQueryConstant B*X.L^5*cappedQueryShape X.ds X.η X.L <
        ((ScoreProgram.run score (X.klAugmentedProgram B F w)).2.length : ℝ)} ≤ ENNReal.ofReal (X.ξ^2) := by
  let p := fun w => ((ScoreProgram.run score (X.paidProgramOnTape B w)).2.length : ℝ)
  let q := fun w => ((ScoreProgram.run score (F w)).2.length : ℝ)
  have he : (fun w => ((ScoreProgram.run score (X.klAugmentedProgram B F w)).2.length : ℝ)) =
      Sum.elim p q := by
    funext w
    cases w <;> rfl
  have eqSet : {w | paperLiteralQueryConstant B*X.L^5*cappedQueryShape X.ds X.η X.L <
        ((ScoreProgram.run score (X.klAugmentedProgram B F w)).2.length : ℝ)} =
      {w | paperLiteralQueryConstant B*X.L^5*cappedQueryShape X.ds X.η X.L < Sum.elim p q w} := by
    ext w
    exact iff_of_eq (congrArg (fun t => paperLiteralQueryConstant B*X.L^5*cappedQueryShape X.ds X.η X.L < t)
      (congrFun he w))
  rw [eqSet,klAugmentedInput]
  refine (paidBranch_tail (X.paidInputLaw B) S X.fallbackWeight p q _ ?_).trans
    (ENNReal.ofReal_le_ofReal X.fallbackWeight_le_accuracy)
  intro w
  exact X.paidProgramOnTape_replies_bound B w (ScoreProgram.run_replies score _)

theorem klAugmentedQuery_expectation (S : Measure W) [IsProbabilityMeasure S]
    (F : W → ScoreProgram (Fin d) V) (score : ℝ → V → V)
    {Kf : ℝ} (hKf : 0 ≤ Kf)
    (hcost : Measurable (fun w => (ScoreProgram.run score (F w)).2.length))
    (hF : (∫⁻ w, ((ScoreProgram.run score (F w)).2.length : ℝ≥0∞) ∂S) ≤
      ENNReal.ofReal (Kf*(X.ds*X.L^2+X.L^3))) :
    (∫⁻ w, ((ScoreProgram.run score (X.klAugmentedProgram B F w)).2.length : ℝ≥0∞)
      ∂X.klAugmentedInput B S) ≤
    ENNReal.ofReal ((paperLiteralQueryConstant B+2*Kf)*X.L^5*cappedQueryShape X.ds X.η X.L) := by
  let θ := X.fallbackWeight
  let Qm := paperLiteralQueryConstant B*X.L^5*cappedQueryShape X.ds X.η X.L
  let Qf := Kf*(X.ds*X.L^2+X.L^3)
  let p := fun (_ : V × (Fin (X.M B) → X.PaidRoundSeed B)) => ENNReal.ofReal Qm
  let q := fun w => ((ScoreProgram.run score (F w)).2.length : ℝ≥0∞)
  have hL : 1 ≤ X.L := (by norm_num : (1:ℝ)≤2).trans (X.L_gt_two B).le
  have hL0 : 0 ≤ X.L := zero_le_one.trans hL
  have hd : 0 ≤ X.ds := zero_le_one.trans X.intrinsicOne
  have hη := X.etaPos
  have hC := (paperLiteralQueryConstant_pos B).le
  have hshape := (zero_le_one.trans (one_le_cappedQueryShape hd hη.le hL))
  have hp0 : 0 ≤ Qm := by dsimp only [Qm]; positivity
  have hq0 : 0 ≤ Qf := by dsimp only [Qf]; positivity
  have hp : Measurable p := measurable_const
  have hq : Measurable q := (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp hcost
  have hup (w : X.KLAugmentedSeed B (W := W)) :
      ((ScoreProgram.run score (X.klAugmentedProgram B F w)).2.length : ℝ≥0∞) ≤ Sum.elim p q w := by
    cases w with
    | inl w =>
      change ((ScoreProgram.run score (X.paidProgramOnTape B w)).2.length : ℝ≥0∞) ≤ ENNReal.ofReal Qm
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (X.paidProgramOnTape_replies_bound B w (ScoreProgram.run_replies score _))
    | inr w => exact le_rfl
  have hθ0 : 0 ≤ θ := X.fallbackWeight_pos.le
  have hθ1 : θ ≤ 1 := (X.fallbackWeight_lt_one B).le
  have h := X.fallbackWeight_instrumented_expected_query B hC hKf (Qm := Qm) (Qf := Qf) le_rfl le_rfl
  calc
    _ ≤ ∫⁻ w, Sum.elim p q w ∂X.klAugmentedInput B S := lintegral_mono hup
    _ = ENNReal.ofReal (1-θ)*ENNReal.ofReal Qm + ENNReal.ofReal θ*(∫⁻ w, q w ∂S) := by
      rw [klAugmentedInput,paidBranch_lintegral _ _ _ _ _ hp hq]
      simp only [θ,p,lintegral_const,measure_univ,mul_one]
    _ ≤ ENNReal.ofReal (1-θ)*ENNReal.ofReal Qm + ENNReal.ofReal θ*ENNReal.ofReal Qf := by
      gcongr
    _ = ENNReal.ofReal ((1-θ)*Qm+θ*Qf) := by
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hθ1), ← ENNReal.ofReal_mul hθ0,
        ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ1) hp0) (mul_nonneg hθ0 hq0)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal h

theorem klAugmentedInput_isProbability (S : Measure W) [IsProbabilityMeasure S] :
    IsProbabilityMeasure (X.klAugmentedInput B S) :=
  paidBranchInput_isProbability _ _ X.fallbackWeight_pos.le (X.fallbackWeight_lt_one B).le

/-- Identifies the forward KL target and the output of the very same augmented
program whose expected work and high-probability work are bounded above. -/
theorem klAugmented_forward_KL (S : Measure W) [IsProbabilityMeasure S]
    (F : W → ScoreProgram (Fin d) V)
    {H A : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A) (hacc : PaperUniformPhysicalAccuracy B H)
    (prior : Measure V) [IsProbabilityMeasure prior]
    (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal (d:ℝ))
    (hd : Channel.intrinsicDimension (Fintype.card (Fin d)) X.δ prior.support ≤ X.ds)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (εsc : ℝ)
    (hraw : ∀ t ∈ Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance t) *
      (∫⁻ z, ENNReal.ofReal (‖score (Oracle.noiseVariance t) z -
        Oracle.physicalScore prior t z‖^2) ∂Oracle.physicalOutputLaw prior t) ≤
        ENNReal.ofReal (εsc^2))
    (hF : Measurable (fun w => (ScoreProgram.run score (F w)).1))
    (hKLfinite : klDiv (gaussianVarianceTarget prior X.δ)
      (S.map (fun w => (ScoreProgram.run score (F w)).1)) ≠ ∞)
    (hKL : (klDiv (gaussianVarianceTarget prior X.δ)
      (S.map (fun w => (ScoreProgram.run score (F w)).1))).toReal ≤ A*(X.ξ^2+X.L*εsc^2)) :
    klDiv (gaussianVarianceTarget prior X.δ)
      ((X.klAugmentedInput B S).map (fun w => (ScoreProgram.run score (X.klAugmentedProgram B F w)).1)) ≤
        ENNReal.ofReal ((15*H+2+A)*X.L*(X.ξ^2+X.L^6/X.η*(εsc^2))) := by
  rw [X.klAugmentedOutput_exact B S F score hs hF]
  let _ : IsProbabilityMeasure (S.map (fun w => (ScoreProgram.run score (F w)).1)) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  exact paper_physical_rare_KL_transfer B hH hA hacc X prior hm hd score hs εsc hraw
    X.fallbackWeight X.fallbackWeight_pos X.fallbackWeight_le_accuracy le_rfl _ hKLfinite hKL

end PaperPhysicalInput
end SqrtDiffusion.NovemberGridPadding.SinglePath
