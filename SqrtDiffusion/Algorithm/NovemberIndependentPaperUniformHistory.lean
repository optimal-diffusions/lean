import SqrtDiffusion.Algorithm.NovemberIndependentPaperBudgetHistory

/-! Dimension-uniform form of the calibrated numerical budget. The
threshold is selected from a scalar lemma, *before* the Euclidean index
type or the data are quantified. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

abbrev PaperNumericalRight (C I Cq CPic CJ Cr Cm Csp c : ℝ) : Prop :=
  ∀ {d dstar η δ ξ ch : ℝ}, 1 ≤ d → 0 ≤ dstar → dstar ≤ d →
      0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 → 0 < ξ → ξ < 1/4 →
      0 < ch → ch ≤ 1 → 1/ch ≤ I*C^3 →
      let L := paperQueryLog d η δ ξ
      let T := paperQueryHorizon d δ ξ
      let D := dstar+L
      let x := C*L
      let σ := ch/(4*x)
      let N := paperGridCount T D σ
      let J := paperGridDepth T D σ η
      let K := Nat.ceil (CPic*x)
      let q := Nat.ceil (Cq*x)
      let p := fullHorizonPaidCount (paperPaidRows Cr Cm η) (paperPaidDepth CJ η)
      ∀ m : ℕ, m ≤ N →
        paperNumericalCount N J K q p D Csp x c + ENNReal.ofReal (paperCorrectorNumerical m x)
          ≤ ENNReal.ofReal (ξ^2)

abbrev PaperHistoryRight (C I Cq CPic CJ Cr Cm Csp c cs : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {d dstar η δ ξ ch a b M : ℝ}, 2 ≤ d → 1 ≤ dstar → dstar ≤ d → 0 < η → η ≤ 1 →
      0 < δ → δ ≤ 1 → 0 < ξ → ξ < 1/4 → 0 < ch → ch ≤ 1 → cs*ch ≤ 1 → 1/ch ≤ I*C^3 →
      b-a = paperQueryHorizon d δ ξ → 0 ≤ M →
      ∀ (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (oracle : ℝ × (EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι),
      (∀ u ∈ Icc a b, (∫⁻ z,learnedErrorSq prior oracle u z ∂Channel.outputLaw prior u) ≤ ENNReal.ofReal M) →
      let L := paperQueryLog d η δ ξ
      let T := paperQueryHorizon d δ ξ
      let D := dstar+L
      let x := C*L
      let σ := ch/(4*x)
      let N := paperGridCount T D σ
      let J := paperGridDepth T D σ η
      let K := Nat.ceil (CPic*x)
      let q := Nat.ceil (Cq*x)
      let p := fullHorizonPaidCount (paperPaidRows Cr Cm η) (paperPaidDepth CJ η)
      let CB := deterministicScoreBase cs ch*C*((paperPredictorCubic CJ Cr Cm+1)+C)*(3+1/Real.log 2)
      ∀ m : ℕ, m ≤ N →
        actualHistoryCharge N J K q p prior oracle a b D C L η cs ch Csp c (ENNReal.ofReal M) +
          ENNReal.ofReal (paperCorrectorNumerical m x) ≤ ENNReal.ofReal (ξ^2+CB*L^6/η*M)

theorem paper_history_right_of_uniform_numerical
    {C I Cq CPic CJ Cr Cm Csp c cs : ℝ} (hC : 1 ≤ C)
    (hJ : 0 ≤ CJ) (hr : 0 ≤ Cr) (hm : 0 ≤ Cm)
    (hc : 0 < c) (hcs : 0 < cs) (hcs2 : cs ≤ 2)
    (hNum : PaperNumericalRight C I Cq CPic CJ Cr Cm Csp c) :
    PaperHistoryRight C I Cq CPic CJ Cr Cm Csp c cs := by
  intro ι _ d e η δ ξ ch a b M hd he hed hη hη1 hδ hδ1 hξ hξ4 hch hch1 hunit hInv hSpan hM prior prob oracle hMSE L T D x σ N J K q p CB m hmN
  change b-a = T at hSpan
  have hd1 : 1 ≤ d := by linarith only [hd]
  have hgeom := paper_log_scales hd he hed hη hη1 hδ hδ1 hξ hξ4.le hC hch hch1
  have hTdef : (1/2)*Real.log (d/(δ*ξ^2)) = T := by dsimp only [T,paperQueryHorizon]; ring
  rw [hTdef] at hgeom
  obtain ⟨hL2,hT1,hTL,hD,hx1,_,hσ,hCount⟩ := hgeom
  change 2 < L at hL2
  have hL : 1 ≤ L := by linarith only [hL2]
  have hT0 : 0 < T := zero_lt_one.trans hT1
  have hab : a < b := sub_pos.mp (hSpan.symm ▸ hT0)
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hN0 : (0:ℝ) < N := (show (0:ℝ)<1 by norm_num).trans_le (hCount.trans (Nat.le_ceil _))
  have hN := Nat.cast_pos.mp hN0
  have hCap : ∀ (s : Site N) (hs : s.val < N), x*η*(step ((b-a)/(N:ℝ)) (capacity J s.val hs))*D ≤ ch := by
    intro s hs
    rw [hSpan]
    let j := capacity J s.val hs
    have hdim := paper_candidate_in_range hT0 hD0 hσ hCount (capacity_mem (J := J) hs).1
    have hh := optimized_parameter_check hT0 hD hch hx0 hη hη1 hCount hdim.1 hdim.2
    simp only [step,cells,Nat.cast_pow,Nat.cast_ofNat]
    change x*η*((2:ℝ)^j*paperFineStep T D σ)*D ≤ ch
    exact hh.2.2.2.2
  have hσa : cs*η ≤ 2 := (mul_le_of_le_one_right hcs.le hη1).trans hcs2
  have HH := actualHistoryCharge_le_weighted (K := K) (q := q) (p := p) (Csp := Csp) hN prior oracle
    hab hη hcs hσa hC hL hch hunit hc _ hMSE hCap
  have hNum' := hNum hd1 (zero_le_one.trans he) hed hη hη1 hδ hδ1 hξ hξ4 hch hch1 hInv m hmN
  have hSch := paper_query_log_bounds hd1 hη hη1 hδ hδ1 hξ hξ4
  have heExp := hed.trans hSch.2.1
  have hPow := (coarse_step_rounding hT0 hD hσ hη hη1 hCount).2.2.2
  have hJPow : (2:ℝ)^J ≤ 2*Real.sqrt (e+L) :=
    hPow.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  have hJbase := paper_grid_depth_le (zero_le_one.trans he) hL heExp hJPow
  have hJup : (J:ℝ)+1 ≤ (3+1/Real.log 2)*L := by linarith only [hJbase,hL]
  let P := paperPredictorCubic CJ Cr Cm
  have hP0 : 0 ≤ P := by dsimp only [P,paperPredictorCubic]; positivity
  have hPB : (p:ℝ) ≤ P*L^3 := paperPaidCount_le_cubic hJ hr hm hSch.2.2.1 hSch.2.2.2
  have hPup : (p:ℝ)+1 ≤ (P+1)*L^3 := by nlinarith only [hPB,one_le_pow₀ hL (n := 3)]
  let A := deterministicScoreBase cs ch
  have hA0 : 0 ≤ A := by dsimp [A,deterministicScoreBase]; positivity
  have hG0 : (0:ℝ) ≤ 3+1/Real.log 2 := by have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity
  have hSc := actualScoreCoefficients_le p hcs hch hx0.le hη
  have hFinal := paper_ledger_budget_log6 (J := (J:ℝ)+1) (P := (p:ℝ)+1) (A := A) (M := M) (ξ := ξ)
    (cSel := A*x^2/η) (cPred := A*((p:ℝ)+1)*x/η)
    hL hx0.le hT0.le (by positivity) (by positivity) hη (zero_le_one.trans hC)
    (by positivity : 0 ≤ P+1) hG0 le_rfl hPup hTL hJup hA0 hM le_rfl le_rfl _ hNum'
  calc
    _ ≤ (paperNumericalCount N J K q p D Csp x c +
      ENNReal.ofReal (((J:ℝ)+1)*T)*((ENNReal.ofReal (actualSelectorCoeff cs ch x η)+
        actualTapeCoeff p x η ch)*ENNReal.ofReal M))+ENNReal.ofReal (paperCorrectorNumerical m x) := by
      rw [← hSpan]
      exact add_le_add HH le_rfl
    _ = (paperNumericalCount N J K q p D Csp x c+ENNReal.ofReal (paperCorrectorNumerical m x)) +
      ENNReal.ofReal (((J:ℝ)+1)*T)*((ENNReal.ofReal (actualSelectorCoeff cs ch x η)+
        actualTapeCoeff p x η ch)*ENNReal.ofReal M) := by ring
    _ ≤ _ := (add_le_add le_rfl (mul_le_mul' le_rfl
      (mul_le_mul' (add_le_add hSc.1 hSc.2) le_rfl))).trans hFinal


end SqrtDiffusion.NovemberGridPadding.SinglePath
