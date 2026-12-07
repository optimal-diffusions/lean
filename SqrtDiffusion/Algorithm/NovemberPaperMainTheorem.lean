import SqrtDiffusion.Algorithm.NovemberPaperPaidExecutableLaw
import SqrtDiffusion.Algorithm.NovemberPaperExecutableHellinger

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Probability SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

abbrev PaperUniformPhysicalAccuracy (B : PaperUniversalPredata) (H : ℝ) : Prop :=
  ∀ {d : ℕ} (X : PaperPhysicalInput d)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior],
    (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal (d:ℝ) →
    Channel.intrinsicDimension (Fintype.card (Fin d)) X.δ prior.support ≤ X.ds →
    ∀ (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hscore : Measurable (Function.uncurry score)) (εsc : ℝ),
      (∀ t ∈ Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance t) *
        (∫⁻ z,ENNReal.ofReal (‖score (Oracle.noiseVariance t) z - Oracle.physicalScore prior t z‖^2)
          ∂Oracle.physicalOutputLaw prior t) ≤ ENNReal.ofReal (εsc^2)) →
      squaredHellinger (gaussianVarianceTarget prior X.δ) (X.algorithmOutput B score hscore) ≤
        H*(X.ξ^2+X.L^6/X.η*(εsc^2))

abbrev PaperCountedPhysicalAccuracy (B : PaperUniversalPredata) (K : ℝ) : Prop :=
  ∀ {d : ℕ} (X : PaperPhysicalInput d)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior],
    (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal (d:ℝ) →
    Channel.intrinsicDimension (Fintype.card (Fin d)) X.δ prior.support ≤ X.ds →
    ∀ (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hscore : Measurable (Function.uncurry score)) (εsc : ℝ),
      (∀ t ∈ Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance t) *
        (∫⁻ z,ENNReal.ofReal (‖score (Oracle.noiseVariance t) z - Oracle.physicalScore prior t z‖^2)
          ∂Oracle.physicalOutputLaw prior t) ≤ ENNReal.ofReal (εsc^2)) →
      let out := (X.paidInputLaw B).map (fun w => (ScoreProgram.run score (X.paidProgramOnTape B w)).1)
      letI : IsProbabilityMeasure out := (Measure.isProbabilityMeasure_map_iff
        (X.paidProgramOnTape_measurable B score hscore).aemeasurable).mpr inferInstance
      squaredHellinger (gaussianVarianceTarget prior X.δ) out ≤ K*(X.ξ^2+X.L^6/X.η*(εsc^2))

abbrev PaperCountedPhysicalQueries (B : PaperUniversalPredata) (K : ℝ) : Prop :=
  ∀ {d : ℕ} (X : PaperPhysicalInput d)
    (w : EuclideanSpace ℝ (Fin d) × (Fin (X.M B) → X.PaidRoundSeed B))
    (y : EuclideanSpace ℝ (Fin d)) (trace : List (ScoreEvent (Fin d))),
    Replies (X.paidProgramOnTape B w) y trace →
    (trace.length : ℝ) ≤ K*X.L^5*cappedQueryShape X.ds X.η X.L

/-- Existence of one pre-data family and one constant, where accuracy and
deterministic queries refer to the exact same program and finite tapes. -/
theorem assemble_paper_counted_sampler
    (hacc : ∃ B H, 0 < H ∧ PaperUniformPhysicalAccuracy B H) :
    ∃ B K, 0 < K ∧ PaperCountedPhysicalAccuracy B K ∧ PaperCountedPhysicalQueries B K := by
  obtain ⟨B,H,hH,H_acc⟩ := hacc
  let Q := PaperPhysicalInput.paperLiteralQueryConstant B
  let K := max H Q
  refine ⟨B,K,hH.trans_le (le_max_left _ _),?_,?_⟩
  · intro d X prior _ hm hd score hs εsc hraw out
    have hpos : 0 < X.η := X.etaPos
    have hacc0 : 0 ≤ X.ξ^2+X.L^6/X.η*(εsc^2) := by positivity
    have he : out = X.algorithmOutput B score hs := X.paidProgramOnTape_outputLaw B score hs
    have Hbound := H_acc X prior hm hd score hs εsc hraw
    simp only [squaredHellinger] at Hbound ⊢
    rw [he]
    exact Hbound.trans (mul_le_mul_of_nonneg_right (le_max_left H Q) hacc0)
  · intro d X w y trace runR
    have hL : 0 ≤ X.L := (by norm_num : (0:ℝ)≤2).trans (X.L_gt_two B).le
    have hshape : 0 ≤ cappedQueryShape X.ds X.η X.L := by
      unfold cappedQueryShape
      have hη : 0 < X.η := X.etaPos
      have hd : 0 ≤ X.ds := zero_le_one.trans X.intrinsicOne
      positivity
    exact (X.paidProgramOnTape_replies_bound B w runR).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right H Q) (by positivity)) hshape)
theorem paper_counted_sampler_main_theorem :
    ∃ B K, 0 < K ∧ PaperCountedPhysicalAccuracy B K ∧ PaperCountedPhysicalQueries B K :=
  assemble_paper_counted_sampler paper_executable_hellinger_uniform

end SqrtDiffusion.NovemberGridPadding.SinglePath
