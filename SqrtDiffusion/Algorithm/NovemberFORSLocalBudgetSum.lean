import SqrtDiffusion.Algorithm.NovemberPaperKLFromLocal
import SqrtDiffusion.Algorithm.NovemberFORSSourceSchedule

/-! Sums the exact per-row form of CCDR's two-neighbor score charge on
the manuscript clock, with the local truncation tolerance chosen first. -/
noncomputable section
open MeasureTheory Set InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
open CappedFORS
variable {d : ℕ} (X : PaperPhysicalInput d)
local notation "V" => EuclideanSpace ℝ (Fin d)

def localPhysicalScoreCharge (π : Measure V) [IsProbabilityMeasure π]
    (score : ℝ → V → V) (K i : ℕ) : ℝ :=
  (X.forsIncrement K i * (X.forsVariance K (i+1)/X.forsVariance K i)) *
      (forsRawLoss π score (X.forsClock K (i+1))).toReal +
    X.forsIncrement K i * (forsRawLoss π score (X.forsClock K i)).toReal

theorem localPhysicalScoreCharge_nonneg (π : Measure V) [IsProbabilityMeasure π]
    (score : ℝ → V → V) {G : ℝ} (hG : 1≤G) (i : ℕ) :
    0 ≤ X.localPhysicalScoreCharge π score (X.forsCount G) i := by
  let k := X.forsCount G
  have hk := X.forsCount_pos (zero_lt_one.trans_le hG)
  have hInc : 0 ≤ X.forsIncrement k i := by
    rw [X.forsIncrement_formula]
    exact mul_nonneg (X.forsVariance_pos k i).le (X.forsStepRatio_pos hk).le
  unfold localPhysicalScoreCharge
  have hV := (X.forsVariance_pos k (i+1)).le
  have hV' := (X.forsVariance_pos k i).le
  positivity

theorem finalKL_local_sum_from_rows (π : Measure V) [IsProbabilityMeasure π]
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (εsc : ℝ)
    (hraw : ∀ u∈Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance u) *
      forsRawLoss π score u ≤ ENNReal.ofReal (εsc^2))
    {A M : ℝ} (hA : 0≤A) (hM : 0≤M)
    (hrow : let k := X.forsCount (X.forsReserve A)
      ∀ i < k, heatRowKL π score hs (X.forsClock k (i+1),X.forsClock k i) ≤
        ENNReal.ofReal (M*(X.forsLocalFailure A+X.localPhysicalScoreCharge π score k i))) :
    let k := X.paperFORSCount (forsMeshCoeff A)
    (∑ i ∈ Finset.range k, heatRowKL π score hs (X.forsClock k (i+1),X.forsClock k i)) ≤
      ENNReal.ofReal (8*M*(X.ξ^2+X.L*εsc^2)) := by
  let G := X.forsReserve A
  let k := X.forsCount G
  let τ := X.forsLocalFailure A
  obtain ⟨hG,hk,hτ,_,hKτ,_,_⟩ := X.fors_schedule_valid hA
  have hKτ' : (k:ℝ)*τ ≤ X.ξ^2 := by
    have le' : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ k
    exact (mul_le_mul_of_nonneg_right le' hτ.le).trans hKτ
  have hscoreN := (X.fors_two_neighbor_score_charge hG
    (fun u => (forsRawLoss π score u).toReal)
    (fun u hu => (X.fors_raw_score_contract π score εsc hraw u hu).2))
  have hscore : (∑ i ∈ Finset.range k, X.localPhysicalScoreCharge π score k i) ≤ 8*X.T*εsc^2 := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact hscoreN
  have hT : X.T ≤ X.L := (paper_query_horizon_bounds X.hAmbient X.etaPos X.etaLe
    X.deltaPos X.deltaLe X.xiPos (X.xiLt.le.trans (by norm_num))).2
  change (∑ i ∈ Finset.range k, heatRowKL π score hs (X.forsClock k (i+1),X.forsClock k i)) ≤ _
  calc
    _ ≤ ∑ i ∈ Finset.range k, ENNReal.ofReal (M*(τ+X.localPhysicalScoreCharge π score k i)) :=
      Finset.sum_le_sum (fun i hi => hrow i (Finset.mem_range.mp hi))
    _ = ENNReal.ofReal (M*((k:ℝ)*τ+∑ i ∈ Finset.range k, X.localPhysicalScoreCharge π score k i)) := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg hM (add_nonneg hτ.le (X.localPhysicalScoreCharge_nonneg π score hG i))),
        ←Finset.mul_sum,Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hsT := mul_le_mul_of_nonneg_right hT (sq_nonneg εsc)
      have hx := mul_nonneg hM (sq_nonneg X.ξ)
      have H := mul_le_mul_of_nonneg_left (add_le_add hKτ' hscore) hM
      nlinarith only [H,hx,mul_le_mul_of_nonneg_left hsT hM]

end SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
