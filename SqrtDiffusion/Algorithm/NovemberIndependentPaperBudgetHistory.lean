import SqrtDiffusion.Algorithm.NovemberIndependentPaperBudgetLedger

/-! Direct scalar lowering of the right-hand side of
`paperExactHistory_badCount_of_common_margins`. The deterministic score
assumption is used only at actual clock times; site cardinality does not
multiply the learned error. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

local instance independentBudgetHistoryAllowed (N J i j : ℕ) : Decidable (Allowed N J i j) := by
  unfold Allowed
  infer_instance

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Literal summand of the exact-history theorem, including its two
deterministic selector-clock integrals and the paid-cache/mesh charges. -/
def actualHistoryCharge (N J K q p : ℕ) (prior : Measure E) [IsProbabilityMeasure prior] (oracle : ℝ × E → E)
    (a b D C L η cs ch Csp c : ℝ) (err : ℝ≥0∞) : ℝ≥0∞ :=
  let x := C*L
  let σ := ch/(4*x)
  let hf := (b-a)/(N:ℝ)
  ∑ s : Site N, if s.val < N then
    gaussianSiteSourceBudget J q prior oracle a b (cs*η) σ D (16+C) x x (2*c*x) c s+
      ∑ j : Level J, if Allowed N J s.val j.val then
        actualRetNum K D Csp x + (actualPredNum p x + ENNReal.ofReal (step hf j.val)*(actualTapeCoeff p x η ch*err))
      else 0 else 0

theorem actualHistoryCharge_le_weighted {N J K q p : ℕ} (hN : 0 < N)
    (prior : Measure E) [IsProbabilityMeasure prior] (oracle : ℝ × E → E)
    {a b D C L η cs ch Csp c : ℝ} (hab : a < b) (hη : 0 < η) (hcs : 0 < cs)
    (hσa : cs*η ≤ 2) (hC : 1 ≤ C) (hL : 1 ≤ L) (hch : 0 < ch)
    (hunit : cs*ch ≤ 1) (hc : 0 < c) (err : ℝ≥0∞)
    (hMSE : ∀ u ∈ Icc a b, (∫⁻ z, learnedErrorSq prior oracle u z ∂Channel.outputLaw prior u) ≤ err)
    (hcap : ∀ (s : Site N) (hs : s.val < N), (C*L)*η*(step ((b-a)/(N:ℝ)) (capacity J s.val hs))*D ≤ ch) :
    let x := C*L
    actualHistoryCharge N J K q p prior oracle a b D C L η cs ch Csp c err ≤
      paperNumericalCount N J K q p D Csp x c +
        ENNReal.ofReal (((J:ℝ)+1)*(b-a))*
          ((ENNReal.ofReal (actualSelectorCoeff cs ch x η) + actualTapeCoeff p x η ch)*err) := by
  intro x
  let hf := (b-a)/(N:ℝ)
  have hhf : 0 ≤ hf := div_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg N)
  let σ := ch/(4*x)
  let R := gaussianSiteSourceBudget (N := N) J q prior oracle a b (cs*η) σ D (16+C) x x (2*c*x) c
  have hlocal : ∀ (s : Site N), s.val < N → R s ≤ actualSelectorNum q x c+
      ENNReal.ofReal (availableWeight J hf s)*(ENNReal.ofReal (actualSelectorCoeff cs ch x η)*err) := by
    intro s hs
    rw [availableWeight,dite_eq_left hs]
    exact gaussianSiteSourceBudget_at_paper_scale prior oracle hab hη hcs hσa hC hL hch hunit hc err hMSE s hs (hcap s hs)
  have hs := paper_sum_live_candidate_ledger hhf _ (actualRetNum K D Csp x+actualPredNum p x)
    _ (actualTapeCoeff p x η ch) err hlocal
  have he : (N:ℝ)*hf = b-a := by dsimp only [hf]; field_simp
  rw [he] at hs
  simpa only [actualHistoryCharge, paperNumericalCount, actualSelectorNum, actualRetNum, actualPredNum,
    R, hf, σ, ← add_assoc] using hs

/-- The score coefficient is fixed before problem data, for any fixed
chosen confidence and source step. No smallness is demanded of the MSE. -/
def deterministicScoreBase (cs ch : ℝ) : ℝ :=
  (1+Real.exp 274)*9216/(cs*ch^2) + (1024^2+Real.exp 2*256^2)/ch

theorem actualScoreCoefficients_le (p : ℕ) {cs ch x η : ℝ}
    (hcs : 0 < cs) (hch : 0 < ch) (hx : 0 ≤ x) (hη : 0 < η) :
    let A := deterministicScoreBase cs ch
    ENNReal.ofReal (actualSelectorCoeff cs ch x η) ≤ ENNReal.ofReal (A*x^2/η) ∧
    actualTapeCoeff p x η ch ≤ ENNReal.ofReal (A*((p:ℝ)+1)*x/η) := by
  intro A
  let S := (1+Real.exp 274)*9216/(cs*ch^2)
  let P := (1024^2+Real.exp 2*256^2)/ch
  have hS0 : 0 ≤ S := by unfold S; positivity
  have hP0 : 0 ≤ P := by unfold P; positivity
  have hS : S ≤ A := le_add_of_nonneg_right hP0
  have hP : P ≤ A := le_add_of_nonneg_left hS0
  constructor
  · apply ENNReal.ofReal_le_ofReal
    calc
      _ = S*x^2/η := by unfold S actualSelectorCoeff; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hS (sq_nonneg _)) hη.le
  · calc
      _ = ENNReal.ofReal (((1024^2+(p:ℝ)*Real.exp 2*256^2)/ch)*x/η) := by
        unfold actualTapeCoeff
        rw [← ENNReal.ofReal_natCast p]
        simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
        congr 1
        field_simp
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_right _ hη.le
        apply mul_le_mul_of_nonneg_right _ hx
        have h1 : (1024^2+(p:ℝ)*Real.exp 2*256^2)/ch ≤ P*((p:ℝ)+1) := by
          unfold P
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ hch.le
          nlinarith only [Nat.cast_nonneg p (α := ℝ),(Real.exp_pos 2).le]
        exact h1.trans (mul_le_mul_of_nonneg_right hP (by positivity))

/-- Instantiate the finite sum and score coefficient. The only probability
bound on the right beyond scheduling is the deterministic-time score MSE.
The corrector loss belongs to the same ξ² reserve, not an extra term.
Here `b-a=T` allows direct substitution of the actual physical clocks. -/
theorem paper_actual_history_budget {I Cq CPic CJ Cr Cm Csp c cs : ℝ}
    (hI : 0 ≤ I) (hQ : 1 ≤ Cq) (hPic : 0 ≤ CPic) (hJ : 0 ≤ CJ) (hr : 0 ≤ Cr) (hm : 0 ≤ Cm)
    (hsp : 1 ≤ Csp) (hc : 0 < c) (hcs : 0 < cs) (hcs2 : cs ≤ 2) :
    ∃ Cstar : ℝ, 1 ≤ Cstar ∧ ∀ {C d dstar η δ ξ ch a b M : ℝ}, Cstar ≤ C →
      2 ≤ d → 1 ≤ dstar → dstar ≤ d → 0 < η → η ≤ 1 →
      0 < δ → δ ≤ 1 → 0 < ξ → ξ < 1/4 → 0 < ch → ch ≤ 1 → cs*ch ≤ 1 → 1/ch ≤ I*C^3 →
      b-a = paperQueryHorizon d δ ξ → 0 ≤ M →
      ∀ (prior : Measure E) [IsProbabilityMeasure prior] (oracle : ℝ × E → E),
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
          ENNReal.ofReal (paperCorrectorNumerical m x) ≤ ENNReal.ofReal (ξ^2+CB*L^6/η*M) := by
  obtain ⟨Cs,hCs,hNum⟩ := paper_actual_numerical_budget hI hQ hPic hJ hr hm hsp hc
  refine ⟨Cs,hCs,?_⟩
  intro C d e η δ ξ ch a b M hCmin hd he hed hη hη1 hδ hδ1 hξ hξ4 hch hch1 hunit hInv hSpan hM prior prob oracle hMSE L T D x σ N J K q p CB m hmN
  change b-a = T at hSpan
  have hC := hCs.trans hCmin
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
  have hNum' := hNum hCmin hd1 (zero_le_one.trans he) hed hη hη1 hδ hδ1 hξ hξ4 hch hch1 hInv m hmN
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
