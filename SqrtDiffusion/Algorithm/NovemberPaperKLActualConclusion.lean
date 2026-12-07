import SqrtDiffusion.Algorithm.NovemberPaperKLActualAssembly

/-! The augmented program's accuracy is conditional only on an explicit
source-chain inequality. The query conclusions for the same interpreted
program are unconditional, including the literal pointwise hard cap. -/
noncomputable section
open MeasureTheory Set InformationTheory
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
open CappedFORS
variable {d : ℕ} (X : PaperPhysicalInput d) (B : PaperUniversalPredata)
local notation "V" => EuclideanSpace ℝ (Fin d)

def finalKLInput (C : ℝ) : Measure (X.KLAugmentedSeed B (W := X.PaperFORSTape C)) :=
  X.klAugmentedInput B (X.paperFORSLaw C)

def finalKLProgram (C : ℝ) (w : X.KLAugmentedSeed B (W := X.PaperFORSTape C)) : ScoreProgram (Fin d) V :=
  X.klAugmentedProgram B (X.paperFORSProgram C) w

theorem finalKLInput_isProbability (C : ℝ) : IsProbabilityMeasure (X.finalKLInput B C) :=
  X.klAugmentedInput_isProbability B (X.paperFORSLaw C)

theorem finalKL_query_expectation (C : ℝ) (hC : 1≤C) (score : ℝ → V → V) :
    (∫⁻ w, ((ScoreProgram.run score (X.finalKLProgram B C w)).2.length : ℝ≥0∞)
      ∂X.finalKLInput B C) ≤
    ENNReal.ofReal ((paperLiteralQueryConstant B+2*hardQueryCoeff C (Real.exp (-2)))*
      X.L^5*cappedQueryShape X.ds X.η X.L) :=
  X.klAugmentedQuery_expectation_of_hard_fallback B (X.paperFORSLaw C) (X.paperFORSProgram C) score
    (hardQueryCoeff_pos hC (Real.exp_pos (-2))).le (X.paperFORSProgram_count C hC score)

theorem finalKL_query_tail (C : ℝ) (score : ℝ → V → V) :
    X.finalKLInput B C
      {w | paperLiteralQueryConstant B*X.L^5*cappedQueryShape X.ds X.η X.L <
        ((ScoreProgram.run score (X.finalKLProgram B C w)).2.length : ℝ)} ≤ ENNReal.ofReal (X.ξ^2) :=
  X.klAugmentedQuery_tail B (X.paperFORSLaw C) (X.paperFORSProgram C) score

theorem finalKL_query_hard (C : ℝ) (hC : 1≤C)
    (w : X.KLAugmentedSeed B (W := X.PaperFORSTape C))
    (z : V) (trace : List (ScoreEvent (Fin d))) (ht : ScoreProgram.Replies (X.finalKLProgram B C w) z trace) :
    (trace.length:ℝ) ≤ max (paperLiteralQueryConstant B*X.L^5*cappedQueryShape X.ds X.η X.L)
      (hardQueryCoeff C (Real.exp (-2))*(X.ds*X.L^4+X.L^5)) := by
  cases w with
  | inl w =>
    exact (X.paidProgramOnTape_replies_bound B w ht).trans (le_max_left _ _)
  | inr w =>
    exact (paidFiniteFORS_replies_hard_query_shape X hC (Real.exp_pos (-2)) _ _ w _ _ ht).trans
      (le_max_right _ _)

theorem finalKL_accuracy_of_source (C : ℝ)
    {H A : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A) (hacc : PaperUniformPhysicalAccuracy B H)
    (prior : Measure V) [IsProbabilityMeasure prior]
    (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal (d:ℝ))
    (hd : Channel.intrinsicDimension (Fintype.card (Fin d)) X.δ prior.support ≤ X.ds)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (εsc : ℝ)
    (hraw : ∀ t ∈ Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance t) *
      (∫⁻ z, ENNReal.ofReal (‖score (Oracle.noiseVariance t) z -
        Oracle.physicalScore prior t z‖^2) ∂Oracle.physicalOutputLaw prior t) ≤
        ENNReal.ofReal (εsc^2))
    (hFin : klDiv (gaussianVarianceTarget prior X.δ) (X.paperFORSUncut C score) ≠ ∞)
    (hKL : (klDiv (gaussianVarianceTarget prior X.δ) (X.paperFORSUncut C score)).toReal ≤
      A*(X.ξ^2+X.L*εsc^2)) :
    klDiv (gaussianVarianceTarget prior X.δ)
      ((X.finalKLInput B C).map (fun w => (ScoreProgram.run score (X.finalKLProgram B C w)).1)) ≤
        ENNReal.ofReal ((15*H+3+A)*X.L*(X.ξ^2+X.L^6/X.η*(εsc^2))) := by
  have hw := X.paperFORSProgram_cap_KL C score hs prior hFin
  have hef : (klDiv (gaussianVarianceTarget prior X.δ)
      ((X.paperFORSLaw C).map (fun w => (ScoreProgram.run score (X.paperFORSProgram C w)).1))).toReal ≤
        (A+1)*(X.ξ^2+X.L*εsc^2) := by
    have hh := add_le_add_left hKL (X.ξ^2)
    have hL : 0 ≤ X.L := zero_le_one.trans ((by norm_num : (1:ℝ)≤2).trans (X.L_gt_two B).le)
    nlinarith only [hw.2, hKL, mul_nonneg hL (sq_nonneg εsc)]
  have Hbound := X.klAugmented_forward_KL B (X.paperFORSLaw C) (X.paperFORSProgram C)
    hH (show 0≤A+1 by linarith) hacc prior hm hd score hs εsc hraw
    (X.paperFORSProgram_value_measurable C score hs) hw.1 hef
  exact Hbound.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))

end SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
