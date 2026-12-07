import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLSharpCost
import SqrtDiffusion.Algorithm.NovemberPaperKLTheorem
import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLSharpMeasurableCost

/-! The actual auxiliary algorithm at the manuscript calibration. Its
score error is multiplied by the true physical clock width T, not the
larger query logarithm L (which can grow solely through eta). Both the
sharp expected and all-confidence costs pertain to the identical execution. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000
open MeasureTheory InformationTheory Set SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
open CappedFORS
variable {d : ℕ} (X : PaperPhysicalInput d)
local notation "V" => EuclideanSpace ℝ (Fin d)

def auxiliaryFORSPhysicalMesh : ℝ := forsMeshCoeff sourceNumericalMesh

theorem auxiliaryFORSPhysicalMesh_one : 1≤auxiliaryFORSPhysicalMesh :=
  (fors_coeffs (show 0 ≤ sourceNumericalMesh by unfold sourceNumericalMesh; positivity)).2.1

theorem paperFORSProgram_KL_sharp_time (π : Measure V) [IsProbabilityMeasure π]
    (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ))
    (hd : Channel.intrinsicDimension (Fintype.card (Fin d)) X.δ π.support ≤ X.ds)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (εsc : ℝ)
    (hraw : ∀ u∈Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance u)*forsRawLoss π score u ≤ ENNReal.ofReal (εsc^2)) :
    let C := auxiliaryFORSPhysicalMesh
    let F := (X.paperFORSLaw C).map (fun w => (ScoreProgram.run score (X.paperFORSProgram C w)).1)
    klDiv (gaussianVarianceTarget π X.δ) F ≤
      ENNReal.ofReal ((2+8*physicalFORSKLAbsoluteConstant)*(X.ξ^2+X.T*εsc^2)) := by
  intro C F
  let A := sourceNumericalMesh
  let M := physicalFORSKLAbsoluteConstant
  let k := X.paperFORSCount C
  let G := X.forsReserve A
  let τ := X.forsLocalFailure A
  let charge := X.localPhysicalScoreCharge π score k
  have hA : 0≤A := by dsimp only [A,sourceNumericalMesh]; positivity
  have hM : 0≤M := physicalFORSKLAbsoluteConstant_nonneg
  have hT := X.fors_horizon_pos
  have hX := sq_nonneg X.ξ
  have hE := mul_nonneg hT.le (sq_nonneg εsc)
  obtain ⟨hG,hK,hτ,_,hKτ,_,_⟩ := X.fors_schedule_valid hA
  have hG' : 1≤G := hG
  have hk : 0<k := hK
  have hτ0 : 0≤τ := hτ.le
  have ht : (k:ℝ)*τ ≤ X.ξ^2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k : (k:ℝ) ≤ ((k+1:ℕ):ℝ)) hτ0).trans hKτ
  have hrow := paperKL_approximate_rows hA paperKL_exact_clip X π hm hd score hs εsc hraw
  have hsumRaw := X.fors_two_neighbor_score_charge (G:=G) hG'
    (fun u => (forsRawLoss π score u).toReal)
    (e:=εsc) (fun u hu=>(X.fors_raw_score_contract π score εsc hraw u hu).2)
  have hsum : (∑ i ∈ Finset.range k, charge i) ≤ 8*X.T*εsc^2 := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact hsumRaw
  have hcharge (i : ℕ) : 0≤charge i := X.localPhysicalScoreCharge_nonneg π score hG' i
  have hbudget : (∑ i ∈ Finset.range k, heatRowKL π score hs (X.forsClock k (i+1),X.forsClock k i)) ≤
      ENNReal.ofReal (M*(X.ξ^2+8*X.T*εsc^2)) := by
    calc
      _ ≤ ∑ i ∈ Finset.range k, ENNReal.ofReal (M*(τ+charge i)) :=
        Finset.sum_le_sum fun i hi => hrow i (Finset.mem_range.mp hi)
      _ = ENNReal.ofReal (M*((k:ℝ)*τ+∑ i ∈ Finset.range k,charge i)) := by
        rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ =>
          mul_nonneg hM (add_nonneg hτ0 (hcharge i))),
          ←Finset.mul_sum,Finset.sum_add_distrib]
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add ht hsum) hM)
  have hε0 : 0<X.ξ^2 := sq_pos_of_pos X.xiPos
  have hε1 : X.ξ^2≤1 := by
    nlinarith only [X.xiLt,X.xiPos,mul_nonneg X.xiPos.le (sub_nonneg.mpr X.xiLt.le)]
  have hbud0 : 0≤M*(X.ξ^2+8*X.T*εsc^2) := by positivity
  have H := X.forsPaidKL_from_local π hm score hs hk _ (X.ξ^2) hbud0 hε0 hε1 hbudget
  let out := (X.paperFORSLaw C).map (fun w => (ScoreProgram.run score (X.paperFORSProgram C w)).1)
  have clock_eq : (fun i : Fin k => X.forsPaidClock k i.val)=(fun i => X.paperFORSClock C i.val) :=
    funext fun i => (X.paperFORSClock_eq_paidClock C i.val).symm
  dsimp only at H
  rw [clock_eq] at H
  change klDiv (gaussianVarianceTarget π X.δ) out ≠ ⊤ ∧
    (klDiv (gaussianVarianceTarget π X.δ) out).toReal ≤ X.ξ^2/2+M*(X.ξ^2+8*X.T*εsc^2)+X.ξ^2 at H
  rw [← ENNReal.ofReal_toReal H.1]
  refine ENNReal.ofReal_le_ofReal (H.2.trans ?_)
  nlinarith only [hX,hE,mul_nonneg hM hX]

/-- Accuracy and the two cost clauses, on one actual sampler. The single
mesh coefficient and the displayed prefactors are absolute. -/
theorem paper_counted_auxiliary_fors_theorem (π : Measure V) [IsProbabilityMeasure π]
    (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ))
    (hd : Channel.intrinsicDimension (Fintype.card (Fin d)) X.δ π.support ≤ X.ds)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (εsc : ℝ)
    (hraw : ∀ u∈Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance u)*forsRawLoss π score u ≤ ENNReal.ofReal (εsc^2)) :
    let C := auxiliaryFORSPhysicalMesh
    let F := (X.paperFORSLaw C).map (fun w => (ScoreProgram.run score (X.paperFORSProgram C w)).1)
    let cost := fun w => (ScoreProgram.run score (X.paperFORSProgram C w)).2.length
    let Q := X.ds*X.L^2+X.L^3
    let K := sharpAuxQueryCoeff C
    klDiv (gaussianVarianceTarget π X.δ) F ≤ ENNReal.ofReal ((2+8*physicalFORSKLAbsoluteConstant)*(X.ξ^2+X.T*εsc^2)) ∧
    Measurable cost ∧ Integrable (fun w => (cost w:ℝ)) (X.paperFORSLaw C) ∧
    (∫ w, (cost w:ℝ) ∂X.paperFORSLaw C) ≤ K*Q ∧
    ∀ ζ : ℝ, 0<ζ → (X.paperFORSLaw C) {w | K*(Q+Real.log (1/ζ)) < (cost w : ℝ)} ≤ ENNReal.ofReal ζ := by
  intro C F cost Q K
  have hC : 1≤C := auxiliaryFORSPhysicalMesh_one
  have hμ := X.paperFORSProgram_sharp_cost C hC score
  have hmc : Measurable cost := measurable_paidFiniteFORS_run_count 1 X.a score hs (fun i=>X.paperFORSClock C i.val)
  have hmr : Measurable (fun w => (cost w:ℝ)) := by fun_prop
  have hpc : 0 ≤ᵐ[X.paperFORSLaw C] (fun w => (cost w:ℝ)) := .of_forall fun w=>Nat.cast_nonneg _
  have hmoment : (∫⁻ w, ENNReal.ofReal (cost w:ℝ) ∂X.paperFORSLaw C) ≤ ENNReal.ofReal (K*Q) := by
    simpa only [ENNReal.ofReal_natCast] using hμ.1
  have hK : 0≤K := (le_of_lt (one_div_pos.mpr SqrtDiffusion.Simulation.CCDR.poissonPaidRate_pos)).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hL := (paper_query_log_bounds X.hAmbient X.etaPos X.etaLe X.deltaPos X.deltaLe X.xiPos X.xiLt).1
  have hL' := zero_le_one.trans hL
  have hd' := zero_le_one.trans X.intrinsicOne
  have hQ : 0≤Q := by dsimp only [Q]; positivity
  refine ⟨X.paperFORSProgram_KL_sharp_time π hm hd score hs εsc hraw,hmc,
    ⟨hmr.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hpc).mpr (hmoment.trans_lt ENNReal.ofReal_lt_top)⟩,?_,hμ.2⟩
  rw [integral_eq_lintegral_of_nonneg_ae hpc hmr.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmoment).trans_eq (ENNReal.toReal_ofReal (mul_nonneg hK hQ))

end SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
