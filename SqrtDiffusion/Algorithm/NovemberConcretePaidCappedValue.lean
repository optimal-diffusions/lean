import SqrtDiffusion.Algorithm.NovemberConcretePaidRound

/-! Pointwise identity of the capped paid execution and the state recursion
that uses the mathematical physical endpoints. Terminal padding and fallback
are identical on every tape and for every score. -/
noncomputable section
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {N J d q : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

set_option backward.isDefEq.respectTransparency false in
theorem concretePaidCapped_run_value {a b : ℝ} (hab : a < b) (hN : 0 < N)
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (ca C ε hf σa σh : ℝ) (m Jp r : ℕ) (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (radius : Addr N J → ℝ) (n : ℕ) (x : State N V) (scale : V → V)
    (gsel : ℕ → Fin q → V) (g : ℕ → Fin (fullHorizonPaidCount m Jp) → V)
    (tape : ∀ (_l : ℕ) (k : Addr N J),
      (paperPaidRowPlan hab hN η ca m Jp r hm hr radius (fun _ _ => 0 : ℝ → V → V)).Seeds a b η C ε k)
    (score : ℝ → V → V) :
    let F := paperPaidRowPlan hab hN η ca m Jp r hm hr radius score
    let advance := fun (l : ℕ) (v : State N V) =>
      if hv : v.1.val < N then
        let j := selectAt (J := J) hv hf σa σh (uniformClock a b v.1)
          (Function.uncurry (Oracle.normalizedField score)) v.2 (gsel l)
        (nextSite v.1 j,F.readEndpoint a b η C ε score (v.1,j) ((v.2,g l),tape l (v.1,j)))
      else v
    let y := cappedStateValue advance n 0 x
    (ScoreProgram.run score (concretePaidCapped hab hN η ca C ε hf σa σh m Jp r hm hr
      radius n x scale gsel g tape)).1 = if y.1 = terminal N then scale y.2 else 0 := by
  intro F advance y
  unfold concretePaidCapped cappedScoreResult
  simp only [run_map]
  have hLive (l : ℕ) (v : State N V) (_hn : v.1 ≠ terminal N) :
      (ScoreProgram.run score (if hv : v.1.val < N then
        concretePaidRound hab hN η ca C ε hf σa σh m Jp r hm hr radius v hv
          (gsel l) (g l) (fun j => tape l (v.1,j)) else .done v)).1 = advance l v := by
    by_cases hv : v.1.val < N
    · simp only [dite_eq_left hv, advance]
      exact concretePaidRound_run hab hN hη hη1 ca C ε hf σa σh m Jp r hm hr
        radius v hv (gsel l) (g l) (fun j => tape l (v.1,j)) score
    · simp only [dite_eq_right hv, advance, ScoreProgram.run]
  rw [cappedScoreState_run_value _ advance score hLive]

end SqrtDiffusion.NovemberGridPadding.SinglePath
