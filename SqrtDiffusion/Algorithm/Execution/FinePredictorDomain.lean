import SqrtDiffusion.Algorithm.Execution.FinePredictorTrace
import SqrtDiffusion.Algorithm.ExactFullReservation

/-! # Actual fine-predictor query times and exact-schedule specialization -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ)

theorem fineNode_time (hh : 0 < h) (j : Fin (J - 1)) :
    s < fineNode hJ s h j ∧ fineNode hJ s h j ≤ s + h := by
  have hm := lobattoNode_mem hJ s (s + h) (by linarith) (fineFreshIndex hJ j)
  have hs := lobattoNode_strictMono hJ s (s + h) (by linarith)
    (show (⟨0, by omega⟩ : Fin J) < fineFreshIndex hJ j by simp [Fin.lt_def])
  simpa only [lobattoNode_first, fineNode] using And.intro hs hm.2

theorem run_finePredictor_query_times (hh : 0 < h) (z : E) (score : ℝ → E → E) (K : ℕ)
    (q : Oracle.ScoreEvaluation (ι := ι))
    (hq : q ∈ (run score (finePredictorProgram hJ s h z K)).2.map Prod.fst) :
    q.time ∈ Set.Icc s (s + h) := by
  rw [run_finePredictor_queries] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨le_rfl, by dsimp; linarith⟩
  · obtain ⟨row, hrow, hqrow⟩ := List.mem_flatten.mp hq
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hrow
    subst row
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hqrow
    exact ⟨(fineNode_time hJ s h hh j).1.le, (fineNode_time hJ s h hh j).2⟩

end SqrtDiffusion.Algorithm.Execution

namespace SqrtDiffusion.Parameters.Common

theorem two_le_J (p : Common) : 2 ≤ p.J := by
  have hb : 1 < p.constants.C0 * p.L1 := by
    nlinarith [p.constants.one_le_C0, p.one_lt_L1]
  have hj := p.J_bounds.1
  by_contra hn
  have hh : p.J ≤ 1 := by omega
  have hc : (p.J : ℝ) ≤ 1 := by exact_mod_cast hh
  linarith

theorem noiseVariance_uMin (p : Common) : Oracle.noiseVariance p.uMin = p.T := by
  unfold Oracle.noiseVariance uMin
  convert Real.exp_log p.T_pos using 1
  congr 1
  ring

theorem noiseVariance_uMax (p : Common) : Oracle.noiseVariance p.uMax = p.problem.delta := by
  unfold Oracle.noiseVariance uMax
  convert Real.exp_log p.problem.delta_pos using 1
  congr 1
  ring

theorem noiseVariance_mem (p : Common) {u : ℝ} (hu : u ∈ Set.Icc p.uMin p.uMax) :
    Oracle.noiseVariance u ∈ Set.Icc p.problem.delta p.T := by
  rw [← p.noiseVariance_uMax, ← p.noiseVariance_uMin]
  constructor <;> apply Real.exp_le_exp.mpr <;> linarith [hu.1, hu.2]

end SqrtDiffusion.Parameters.Common

namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ schedule.hC)

/-- Fine routing uses the literal original interval length, including shortened strips. -/
abbrev ExactFinePredictorAddress :=
  {v : ExactPotentialAddress schedule x hx0 hx1 //
    ((exactGrid schedule x hx0 hx1).intervalView v).length ≤ schedule.hF}

def exactFinePredictorProgram (v : ExactFinePredictorAddress schedule x hx0 hx1)
    (z : ExactControllerValue data) :
    ScoreProgram (Fin data.d) (ExactControllerValue data × FineStored schedule.common.J (Fin data.d)) :=
  finePredictorProgram schedule.common.two_le_J
    ((exactGrid schedule x hx0 hx1).intervalView v.val).left
    ((exactGrid schedule x hx0 hx1).intervalView v.val).length z schedule.common.J

theorem exactFinePredictor_call_count (v : ExactFinePredictorAddress schedule x hx0 hx1)
    (z : ExactControllerValue data) :
    ExactCalls (1 + schedule.common.J * (schedule.common.J - 1))
      (exactFinePredictorProgram schedule x hx0 hx1 v z) :=
  finePredictorProgram_exactCalls _ _ _ _ _

theorem exactFinePredictor_query_domain (v : ExactFinePredictorAddress schedule x hx0 hx1)
    (z : ExactControllerValue data) (score : ℝ → ExactControllerValue data → ExactControllerValue data)
    (q : Oracle.ScoreEvaluation (ι := Fin data.d))
    (hq : q ∈ (run score (exactFinePredictorProgram schedule x hx0 hx1 v z)).2.map Prod.fst) :
    q.time ∈ Set.Icc schedule.common.uMin schedule.common.uMax ∧
      q.variance ∈ Set.Icc data.delta schedule.common.T := by
  have hb := (exactGrid schedule x hx0 hx1).intervalView_bounds schedule.hF_pos (by decide : 1 ≤ 3) v.val
  have hh : 0 < ((exactGrid schedule x hx0 hx1).intervalView v.val).length := by
    dsimp [InitialCell.length]
    linarith [hb.2.1]
  have ht := run_finePredictor_query_times schedule.common.two_le_J _ _ hh z score
    schedule.common.J q hq
  have htime : q.time ∈ Set.Icc schedule.common.uMin schedule.common.uMax := by
    constructor
    · exact hb.1.trans ht.1
    · have he : ((exactGrid schedule x hx0 hx1).intervalView v.val).left +
          ((exactGrid schedule x hx0 hx1).intervalView v.val).length =
          ((exactGrid schedule x hx0 hx1).intervalView v.val).right := by
        dsimp [InitialCell.length]; ring
      exact (ht.2.trans_eq he).trans hb.2.2
  exact ⟨htime, schedule.common.noiseVariance_mem htime⟩

end SqrtDiffusion.Algorithm
