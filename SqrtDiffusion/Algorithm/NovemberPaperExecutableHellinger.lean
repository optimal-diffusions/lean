import SqrtDiffusion.Algorithm.NovemberPaperChosenHellinger

/-! All constants of the physical Hellinger statement are chosen before
dimension, target, cutoff, tolerance, dissipation and learned score. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

theorem paper_executable_hellinger_uniform :
    ∃ B : PaperUniversalPredata, ∃ K : ℝ, 0 < K ∧
      ∀ {d : ℕ} (X : PaperPhysicalInput d)
        (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior],
        (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal (d:ℝ) →
        Channel.intrinsicDimension (Fintype.card (Fin d)) X.δ prior.support ≤ X.ds →
        ∀ (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (hscore : Measurable (Function.uncurry score)) (εsc : ℝ),
          (∀ t ∈ Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance t) *
            (∫⁻ z,ENNReal.ofReal (‖score (Oracle.noiseVariance t) z - Oracle.physicalScore prior t z‖^2)
              ∂Oracle.physicalOutputLaw prior t) ≤ ENNReal.ofReal (εsc^2)) →
          squaredHellinger (gaussianVarianceTarget prior X.δ) (X.algorithmOutput B score hscore) ≤
            K*(X.ξ^2+X.L^6/X.η*(εsc^2)) := by
  obtain ⟨C₀,_,hChoice⟩ := exists_paper_universal_predata
  obtain ⟨B,_⟩ := hChoice (C := C₀) le_rfl
  let CB := deterministicScoreBase 1 B.schedule.source.step*B.C*
    ((paperPredictorCubic B.CJ B.Cr B.Cm+1)+B.C)*(3+1/Real.log 2)
  let K := 38+|20*CB+128|
  have hK : 0 < K := by
    dsimp only [K]
    positivity
  refine ⟨B,K,hK,?_⟩
  intro d X prior _ hmom hintr score hscore εsc hraw
  have h38 : (38:ℝ) ≤ K := le_add_of_nonneg_right (abs_nonneg _)
  have h20 : 20*CB+128 ≤ K := (le_abs_self _).trans (le_add_of_nonneg_left (by norm_num))
  have hscoreTerm : 0 ≤ X.L^6/X.η*(εsc^2) := by
    have hL : 0 ≤ X.L := le_trans (by norm_num : (0:ℝ)≤2) (X.L_gt_two B).le
    have hη : 0 < X.η := X.etaPos
    positivity
  calc
    _ ≤ 38*X.ξ^2+(20*CB+128)*X.L^6/X.η*(εsc^2) :=
      paper_exact_hellinger_of_predata B X prior hmom hintr score hscore εsc hraw
    _ = 38*X.ξ^2+(20*CB+128)*(X.L^6/X.η*(εsc^2)) := by ring
    _ ≤ K*X.ξ^2+K*(X.L^6/X.η*(εsc^2)) :=
      add_le_add (mul_le_mul_of_nonneg_right h38 (sq_nonneg _))
        (mul_le_mul_of_nonneg_right h20 hscoreTerm)
    _ = _ := by ring

end SqrtDiffusion.NovemberGridPadding.SinglePath
