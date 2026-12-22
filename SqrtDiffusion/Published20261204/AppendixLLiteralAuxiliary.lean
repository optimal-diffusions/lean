import SqrtDiffusion.Published20261204.AppendixLPublishedClock
import SqrtDiffusion.Published20261204.UncutCCDRKLFromRows
import SqrtDiffusion.Published20261204.UncutCCDRFullCost
import SqrtDiffusion.Published20261204.UncutCCDRExactCount

/-! Published Theorem L.2: literal (R=4d/\varepsilon^2) and printed
geometric mesh, uncapped physical CCDR executed to first acceptance.
Only the tape-dependent first-zero representation is finite. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Digestion SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
open SqrtDiffusion.Simulation.CCDR
open scoped ENNReal
namespace SqrtDiffusion.Published20261204
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

private def literalL2MeshCoeff : ℝ := PaperPhysicalInput.forsMeshCoeff sourceNumericalMesh
private def literalL2Scale : ℝ := 4*literalL2MeshCoeff+1
private def literalL2CostCoeff : ℝ :=
  max (literalL2Scale*(2/poissonPaidRate+1))
    ((sharpRowExpCoeff*literalL2Scale+1)/poissonPaidRate)
private def literalL2KLConst : ℝ := 1+8*physicalFORSKLAbsoluteConstant
private def literalL2Constant : ℝ := max literalL2KLConst literalL2CostCoeff

/-- The quantitative guarantee of the published uncapped auxiliary, with
one true raw-query sampler chosen before the prior or learned score.
The measurable budget controls the same raw count on that sampler's tape. -/
theorem exists_published_theorem_L2_literal_concrete :
    ∃ K : ℝ, 0 < K ∧
      ∀ (d : ℕ), 1 ≤ d →
      ∀ (s η δ ε ell : ℝ), 1 ≤ s → s ≤ d → 0 < η → η ≤ 1 →
        0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 → 1 ≤ ell →
        Real.log (2*(d:ℝ)/(η*δ*ε)) ≤ ell →
      ∃ A : CountedSampler d,
        (∃ m : ℕ, ∃ uInit : ℝ, ∃ clock : ℕ → ℝ × ℝ,
          A = trueUncutCountedSampler d m uInit clock) ∧
        ∃ budget : A.Tape → ℝ≥0∞,
        @Measurable A.Tape ℝ≥0∞ A.tapeMeasurable _ budget ∧
        ((let : MeasurableSpace A.Tape := A.tapeMeasurable
          ∫⁻ w, budget w ∂A.tapeLaw) ≤ ENNReal.ofReal (K*(s*ell^2+ell^3))) ∧
        (∀ (score : ℝ → V[d] → V[d]) (w : A.Tape),
          ((ScoreProgram.run score (A.program w)).2.length:ℝ≥0∞) ≤ budget w) ∧
        (∀ w y tr, Replies (A.program w) y tr → ∀ e ∈ tr, δ ≤ e.1.variance) ∧
        ∀ (π : Measure (V[d])) [IsProbabilityMeasure π],
          (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ) →
          intrinsic π δ ≤ s →
          ∀ (score : ℝ → V[d] → V[d]), Measurable (Function.uncurry score) →
          ∀ εsc : ℝ, HeatScoreRisk π δ score εsc →
          klDiv (gaussianVarianceTarget π δ) (A.outputLaw score) ≤
            ENNReal.ofReal (K*(ε^2+appendixLHeatWidth d δ ε*εsc^2)) ∧
          (let : MeasurableSpace A.Tape := A.tapeMeasurable
           let N := fun w : A.Tape => (ScoreProgram.run score (A.program w)).2.length
           Measurable N ∧ Integrable (fun w => (N w:ℝ)) A.tapeLaw ∧
             (∫ w, (N w:ℝ) ∂A.tapeLaw) ≤ K*(s*ell^2+ell^3)) ∧
          ∀ α : ℝ, 0 < α → α ≤ 1 →
            A.tapeLaw {w | K*(s*ell^2+ell^3+Real.log (1/α)) <
              ((ScoreProgram.run score (A.program w)).2.length:ℝ)} ≤ ENNReal.ofReal α := by
  let K := literalL2Constant
  have hM := physicalFORSKLAbsoluteConstant_nonneg
  have hK : 0 < K :=
    (show 0 < literalL2KLConst by unfold literalL2KLConst; linarith).trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro d hd s η δ ε ell hs hsd hη hη1 hδ hδ1 hε hε1 hL hLog
  have hd0 : 0 < d := by omega
  have hN0 : 0 ≤ sourceNumericalMesh := by unfold sourceNumericalMesh; positivity
  let C := literalL2MeshCoeff
  let P := literalL2Scale
  let m := appendixLRowCount d δ ε (2*C) s ell
  let S := PaperPhysicalInput.forsLogCoeff sourceNumericalMesh * ell
  let c := appendixLTime d δ ε m
  let T := appendixLHeatWidth d δ ε
  let F := s*ell^2+ell^3
  let A := trueUncutCountedSampler d m (c 0) (fun j => (c j,c (j+1)))
  have hT : 0 < T := appendixLHeatWidth_pos hd hδ hδ1 hε hε1
  have hc (j : ℕ) := appendixLTime_le_succ (d := d) (m := m) (j := j) hT.le
  have hV (j : ℕ) : δ ≤ Oracle.noiseVariance (c j) :=
    appendixLTime_noiseVariance_ge hδ hT.le
  obtain ⟨hm,hS,herr,hmCount,hRatio,hSum,hMesh⟩ :=
    appendixLPublishedMesh_calibration hd hη hη1 hδ hδ1 hε hε1 hs hsd hL hN0 hLog
  have hm' : 0 < m := hm
  have hmCount' : (m:ℝ) ≤ P*F := hmCount
  have hC : 1 ≤ C := (PaperPhysicalInput.fors_coeffs hN0).2.1
  have hP : 0 ≤ P := by unfold P literalL2Scale; linarith only [hC]
  have hF : 0 ≤ F := by
    exact add_nonneg (mul_nonneg (zero_le_one.trans hs) (sq_nonneg ell))
      (pow_nonneg (zero_le_one.trans hL) _)
  have hRate := poissonPaidRate_pos
  have hAexp := sharpRowExpCoeff_pos
  let U := 2/poissonPaidRate+1
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hKmean : P*U ≤ K :=
    (le_max_left (P*U) ((sharpRowExpCoeff*P+1)/poissonPaidRate)).trans (le_max_right _ _)
  have hKtail : (sharpRowExpCoeff*P+1)/poissonPaidRate ≤ K :=
    (le_max_right (P*U) ((sharpRowExpCoeff*P+1)/poissonPaidRate)).trans (le_max_right _ _)
  have hKkl : literalL2KLConst ≤ K := le_max_left _ _
  let budget : A.Tape → ℝ≥0∞ := fun w => (trueUncutTapeBudget w : ℝ≥0∞)
  have hRawCount (score : ℝ → V[d] → V[d]) (w : A.Tape) :
      ((ScoreProgram.run score (A.program w)).2.length:ℝ≥0∞) ≤ budget w := by
    unfold budget trueUncutTapeBudget
    exact_mod_cast (trueUncutCountedSampler_raw_cost d m (c 0) (fun j => (c j,c (j+1))) score w)
  have hmul : (m:ℝ)*U ≤ K*F := calc
    _ ≤ (P*F)*U := mul_le_mul_of_nonneg_right hmCount' hU
    _ = (P*U)*F := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hKmean hF
  refine ⟨A,⟨m,c 0,(fun j => (c j,c (j+1))),rfl⟩,budget,?_,?_,hRawCount,?_,?_⟩
  · change Measurable (fun w : TrueUncutTape d m => (trueUncutTapeBudget w:ℝ≥0∞))
    have h := trueUncutTapeBudget_measurable (d := d) (k := m)
    fun_prop
  · refine (trueUncutTapeBudget_expected d m).trans ?_
    have h2 : 0 ≤ 2/poissonPaidRate := by positivity
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add h2 zero_le_one,
      ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    exact ENNReal.ofReal_le_ofReal hmul
  · intro w y tr hw
    exact trueUncutCountedSampler_raw_domain d m (c 0) (fun j => (c j,c (j+1))) δ
      (fun j => ⟨hV j,hV (j+1)⟩) w hw
  · intro π _ hMom hin score hscore εsc hrisk
    have hR : 0 < appendixLInitialVariance d ε := appendixLInitialVariance_pos hd0 hε
    have hzero : c 0 = heatClock (appendixLInitialVariance d ε) := appendixLTime_zero hd0 hδ hε hm'
    have hEnd : c m = -Real.log δ/2 := appendixLTime_last d δ ε m
    have hInit : klDiv (Oracle.physicalOutputLaw π (c 0)) (physicalGaussianStart d (c 0)) ≤
        ENNReal.ofReal (ε^2/8) := by
      have hscale : Oracle.noiseScale (c 0) = Real.sqrt (appendixLInitialVariance d ε) := by
        rw [hzero,Oracle.noiseScale_eq_sqrt,noiseVariance_heatClock hR]
      rw [physicalOutputLaw_eq_gaussianVarianceTarget,physicalGaussianStart,hscale,
        ← gaussianVarianceTarget_dirac_zero,hzero,noiseVariance_heatClock hR]
      exact appendixLInitialGaussian_KL hd0 hε π hMom
    have hLoss (j : ℕ) : PaperPhysicalInput.forsRawLoss π score (c j) ≠ ⊤ ∧
        Oracle.noiseVariance (c j)*(PaperPhysicalInput.forsRawLoss π score (c j)).toReal ≤ εsc^2 := by
      have hp : 0 < Oracle.noiseVariance (c j) := Real.exp_pos _
      have h := hrisk.at_time (hV j)
      change ENNReal.ofReal (Oracle.noiseVariance (c j)) *
        PaperPhysicalInput.forsRawLoss π score (c j) ≤ ENNReal.ofReal (εsc^2) at h
      constructor
      · intro htop
        have hb := h.trans_lt ENNReal.ofReal_lt_top
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hp)] at hb
        exact lt_irrefl _ hb
      · have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
        simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le,
          ENNReal.toReal_ofReal (sq_nonneg εsc)] using hb
    have hcharge : (∑ j ∈ Finset.range m, uncutHeatCharge π score (c j) (c (j+1))) ≤
        8*T*εsc^2 := by
      simpa only [uncutHeatCharge,appendixLClock,mul_div_assoc,add_comm,c,m,C,T,literalL2MeshCoeff] using
        (appendixLClockScore_charge (fun u => (PaperPhysicalInput.forsRawLoss π score u).toReal)
          hRatio.le hSum (fun j _ => (hLoss j).2))
    have hQ0 : 0 ≤ 8*T*εsc^2 := mul_nonneg (mul_nonneg (by norm_num) hT.le) (sq_nonneg εsc)
    have hKL := trueUncutCountedSampler_KL_of_mesh_score d m π score hscore c hc
      (fun j hj => appendixLTime_lt_succ hT hj) (Nat.cast_nonneg d) hMom
      hδ hs hin hS (div_nonneg (sq_nonneg ε) (by norm_num)) hQ0 hEnd hInit
      hMesh (fun j _ => (hLoss j).1) hcharge
    have hmErr : (m:ℝ)*Real.exp (-S) ≤ ε^2/2 := by
      exact (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg m)).trans_eq
        (appendixLLocalTolerance_mul (ε := ε) hm')
    have hKLscale :
        ε^2/8+physicalFORSKLAbsoluteConstant*((m:ℝ)*Real.exp (-S)+8*T*εsc^2) ≤
          K*(ε^2+T*εsc^2) := by
      have hTE : 0 ≤ T*εsc^2 := mul_nonneg hT.le (sq_nonneg _)
      have heq : 0 ≤ physicalFORSKLAbsoluteConstant*ε^2 := mul_nonneg hM (sq_nonneg ε)
      calc
        _ ≤ literalL2KLConst*(ε^2+T*εsc^2) := by
          unfold literalL2KLConst
          nlinarith only [mul_le_mul_of_nonneg_left hmErr hM,hTE,heq,sq_nonneg ε]
        _ ≤ _ := mul_le_mul_of_nonneg_right hKkl (add_nonneg (sq_nonneg ε) hTE)
    have hMeas := trueUncutCountedSampler_raw_count_measurable d m (c 0)
      (fun j => (c j,c (j+1))) score hscore
    have hOrd := trueUncutCountedSampler_raw_mean_integrable d m (c 0)
      (fun j => (c j,c (j+1))) score hscore
    refine ⟨hKL.trans (ENNReal.ofReal_le_ofReal hKLscale),⟨hMeas,hOrd.1,hOrd.2.trans hmul⟩,?_⟩
    intro α hα hα1
    let t := Real.log (1/α)
    have ht : 0 ≤ t := Real.log_nonneg (by rw [le_div_iff₀ hα]; simpa using hα1)
    have htailScale : (sharpRowExpCoeff*(m:ℝ)+t)/poissonPaidRate ≤ K*(F+t) := by
      calc
        _ ≤ ((sharpRowExpCoeff*P+1)/poissonPaidRate)*(F+t) := by
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ hRate.le
          nlinarith only [mul_le_mul_of_nonneg_left hmCount' hAexp.le,
            ht,hF,mul_nonneg hAexp.le (mul_nonneg hP ht)]
        _ ≤ _ := mul_le_mul_of_nonneg_right hKtail (add_nonneg hF ht)
    refine (measure_mono (fun w hw => htailScale.trans_lt hw)).trans ?_
    have H := trueUncutCountedSampler_query_tail d m (c 0) (fun j => (c j,c (j+1))) score t
    have htα : Real.exp (-t) = α := by
      dsimp only [t]
      rw [one_div,Real.log_inv,neg_neg,Real.exp_log hα]
    exact H.trans_eq (by rw [htα])

/-- Compatibility interface, forgetting only the concrete tape identity. -/
theorem exists_published_theorem_L2_literal :
    ∃ K : ℝ, 0 < K ∧
      ∀ (d : ℕ), 1 ≤ d →
      ∀ (s η δ ε ell : ℝ), 1 ≤ s → s ≤ d → 0 < η → η ≤ 1 →
        0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 → 1 ≤ ell →
        Real.log (2*(d:ℝ)/(η*δ*ε)) ≤ ell →
      ∃ A : CountedSampler d, ∃ budget : A.Tape → ℝ≥0∞,
        @Measurable A.Tape ℝ≥0∞ A.tapeMeasurable _ budget ∧
        ((let : MeasurableSpace A.Tape := A.tapeMeasurable
          ∫⁻ w, budget w ∂A.tapeLaw) ≤ ENNReal.ofReal (K*(s*ell^2+ell^3))) ∧
        (∀ (score : ℝ → V[d] → V[d]) (w : A.Tape),
          ((ScoreProgram.run score (A.program w)).2.length:ℝ≥0∞) ≤ budget w) ∧
        (∀ w y tr, Replies (A.program w) y tr → ∀ e ∈ tr, δ ≤ e.1.variance) ∧
        ∀ (π : Measure (V[d])) [IsProbabilityMeasure π],
          (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ) →
          intrinsic π δ ≤ s →
          ∀ (score : ℝ → V[d] → V[d]), Measurable (Function.uncurry score) →
          ∀ εsc : ℝ, HeatScoreRisk π δ score εsc →
          klDiv (gaussianVarianceTarget π δ) (A.outputLaw score) ≤
            ENNReal.ofReal (K*(ε^2+appendixLHeatWidth d δ ε*εsc^2)) ∧
          (let : MeasurableSpace A.Tape := A.tapeMeasurable
           let N := fun w : A.Tape => (ScoreProgram.run score (A.program w)).2.length
           Measurable N ∧ Integrable (fun w => (N w:ℝ)) A.tapeLaw ∧
             (∫ w, (N w:ℝ) ∂A.tapeLaw) ≤ K*(s*ell^2+ell^3)) ∧
          ∀ α : ℝ, 0 < α → α ≤ 1 →
            A.tapeLaw {w | K*(s*ell^2+ell^3+Real.log (1/α)) <
              ((ScoreProgram.run score (A.program w)).2.length:ℝ)} ≤ ENNReal.ofReal α := by
  obtain ⟨K,hK,h⟩ := exists_published_theorem_L2_literal_concrete
  refine ⟨K,hK,?_⟩
  intro d hd s η δ ε ell hs hsd hη hη1 hδ hδ1 hε hε1 hL hLog
  obtain ⟨A,_,hA⟩ := h d hd s η δ ε ell hs hsd hη hη1 hδ hδ1 hε hε1 hL hLog
  exact ⟨A,hA⟩

end SqrtDiffusion.Published20261204
