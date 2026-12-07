import SqrtDiffusion.Algorithm.NovemberFORSLocalBudgetSum

/-! Uniform assembly of the manuscript KL statement. The conditional
interface isolates the sole local analytic inequality and fixes all
constants before the data, parameter regime, and learned field. -/
noncomputable section
open MeasureTheory Set InformationTheory
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open CappedFORS

abbrev PaperKLLocalProof (A M : ℝ) : Prop :=
  ∀ {d : ℕ} (X : PaperPhysicalInput d)
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π],
    (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ) →
    Channel.intrinsicDimension (Fintype.card (Fin d)) X.δ π.support ≤ X.ds →
    ∀ (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hs : Measurable (Function.uncurry score)) (εsc : ℝ),
      (∀ u∈Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance u)*
        PaperPhysicalInput.forsRawLoss π score u ≤ ENNReal.ofReal (εsc^2)) →
      let k := X.forsCount (X.forsReserve A)
      ∀ i < k, heatRowKL π score hs (X.forsClock k (i+1),X.forsClock k i) ≤
        ENNReal.ofReal (M*(X.forsLocalFailure A+X.localPhysicalScoreCharge π score k i))

abbrev PaperKLForwardGuarantee (C : ℝ) (B : PaperUniversalPredata) (K : ℝ) : Prop :=
  ∀ {d : ℕ} (X : PaperPhysicalInput d)
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π],
    (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ) →
    Channel.intrinsicDimension (Fintype.card (Fin d)) X.δ π.support ≤ X.ds →
    ∀ (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (_hs : Measurable (Function.uncurry score)) (εsc : ℝ),
      (∀ u∈Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance u)*
        PaperPhysicalInput.forsRawLoss π score u ≤ ENNReal.ofReal (εsc^2)) →
      klDiv (gaussianVarianceTarget π X.δ)
        ((X.finalKLInput B C).map (fun w => (ScoreProgram.run score (X.finalKLProgram B C w)).1)) ≤
          ENNReal.ofReal (K*X.L*(X.ξ^2+X.L^6/X.η*(εsc^2)))

abbrev PaperKLQueryGuarantee (C : ℝ) (B : PaperUniversalPredata) (K : ℝ) : Prop :=
  ∀ {d : ℕ} (X : PaperPhysicalInput d)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      let Q := X.L^5*cappedQueryShape X.ds X.η X.L
      (∫⁻ w, ((ScoreProgram.run score (X.finalKLProgram B C w)).2.length : ℝ≥0∞)
        ∂X.finalKLInput B C) ≤ ENNReal.ofReal (K*Q) ∧
      X.finalKLInput B C {w | K*Q < ((ScoreProgram.run score (X.finalKLProgram B C w)).2.length : ℝ)} ≤
        ENNReal.ofReal (X.ξ^2)

theorem paper_KL_uniform_of_local {A M : ℝ} (hA : 0≤A) (hM : 0≤M)
    (hrows : PaperKLLocalProof A M) :
    ∃ (C : ℝ) (B : PaperUniversalPredata) (K : ℝ), 1≤C ∧ 0<K ∧
      PaperKLForwardGuarantee C B K ∧ PaperKLQueryGuarantee C B K := by
  obtain ⟨B,H,hH,hacc⟩ := paper_executable_hellinger_uniform
  let C := PaperPhysicalInput.forsMeshCoeff A
  have hC : 1≤C := (PaperPhysicalInput.fors_coeffs hA).2.1
  let kA := 15*H+4+8*M
  let kQ := PaperPhysicalInput.paperLiteralQueryConstant B + 2*hardQueryCoeff C (Real.exp (-2))
  let K := max kA kQ
  have hkA : 0<kA := by dsimp only [kA]; positivity
  have hK : 0<K := hkA.trans_le (le_max_left _ _)
  refine ⟨C,B,K,hC,hK,?_,?_⟩
  · intro d X π _ hm hd score hs εsc hraw
    have hl := X.finalKL_local_sum_from_rows π score hs εsc hraw hA hM
      (hrows X π hm hd score hs εsc hraw)
    have hh := X.finalKL_accuracy_of_local_sum B C hC hH.le (show 0≤8*M by positivity)
      hacc π hm hd score hs εsc hraw hl
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    have hL : 0≤X.L := (by norm_num : (0:ℝ)≤2).trans (X.L_gt_two B).le
    have hη := X.etaPos
    have hn : 0≤X.L*(X.ξ^2+X.L^6/X.η*(εsc^2)) := by positivity
    have hh' := mul_le_mul_of_nonneg_right (le_max_left kA kQ) hn
    simpa only [mul_assoc] using hh'
  · intro d X score Q
    have hL : 1≤X.L := (by norm_num : (1:ℝ)≤2).trans (X.L_gt_two B).le
    have hL0 := zero_le_one.trans hL
    have hs : 0≤cappedQueryShape X.ds X.η X.L :=
      zero_le_one.trans (one_le_cappedQueryShape (zero_le_one.trans X.intrinsicOne) X.etaPos.le hL)
    have hQ : 0≤Q := mul_nonneg (pow_nonneg hL0 _) hs
    have hker := mul_le_mul_of_nonneg_right (le_max_right kA kQ) hQ
    constructor
    · exact (X.finalKL_query_expectation B C hC score).trans (ENNReal.ofReal_le_ofReal (by
        simpa only [Q,kQ,mul_assoc] using hker))
    · have hkq : PaperPhysicalInput.paperLiteralQueryConstant B ≤ K :=
        (le_add_of_nonneg_right (by
          have h := hardQueryCoeff_pos hC (Real.exp_pos (-2))
          positivity)).trans (le_max_right kA kQ)
      refine (measure_mono ?_).trans (X.finalKL_query_tail B C score)
      intro w hw
      have h := (mul_le_mul_of_nonneg_right hkq hQ).trans_lt (show K*Q <
        ((ScoreProgram.run score (X.finalKLProgram B C w)).2.length : ℝ) from hw)
      simpa only [Q,mul_assoc,Set.mem_ofPred_eq] using h

end SqrtDiffusion.NovemberGridPadding.SinglePath
