import SqrtDiffusion.CurrentUpper.CorrectorScoreProgram

/-! The literal parametrix corrector performs exactly n physical score
evaluations at legal rescaled times and points on every tape and reply history. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Corrector.November

def correctorScoreProgram (d n : ℕ) (s eta R H : ℝ) (gamma force : ℝ → E d) (seed : Seed d n) :
    ScoreProgram (Fin d) (E d) :=
  compileClippedDrift s eta R force (parametrixProgram d n eta eta H gamma seed)

theorem correctorScoreProgram_exactCalls (d n : ℕ) (s eta R H : ℝ)
    (gamma force : ℝ → E d) (seed : Seed d n) :
    ScoreProgram.ExactCalls n (correctorScoreProgram d n s eta R H gamma force seed) :=
  compileClippedDrift_exactCalls s eta R force (parametrixProgram_exactCalls d n eta eta H gamma seed)

theorem correctorScoreProgram_legal (d n : ℕ) (s eta R H : ℝ) (hH : 0≤H)
    (gamma force : ℝ → E d) (seed : Seed d n) :
    ScorePanelLegal s H (correctorScoreProgram d n s eta R H gamma force seed) :=
  compileClippedDrift_legal s eta R H force (parametrixProgram_legal d n eta eta H hH gamma seed)

theorem correctorScoreProgram_run (d n : ℕ) (s eta R H : ℝ) (gamma force : ℝ → E d)
    (score : ℝ → E d → E d) (seed : Seed d n) :
    let g:=clipField R (scoreResidual eta force (fun u y => SqrtDiffusion.Oracle.normalizedField score (s+u) y))
    ScoreProgram.run score (correctorScoreProgram d n s eta R H gamma force seed)=
      ((DriftProgram.run g (parametrixProgram d n eta eta H gamma seed)).1,
        (DriftProgram.run g (parametrixProgram d n eta eta H gamma seed)).2.map (physicalDriftTraceEvent s score)) :=
  compileClippedDrift_run s eta R force score _

theorem correctorScoreProgram_value (d n : ℕ) (s eta R H : ℝ) (gamma force : ℝ → E d)
    (score : ℝ → E d → E d) (seed : Seed d n) :
    (ScoreProgram.run score (correctorScoreProgram d n s eta R H gamma force seed)).1=
      (PhysicalTime.execute d n
        (clipField R (scoreResidual eta force (fun u y => SqrtDiffusion.Oracle.normalizedField score (s+u) y)))
        eta eta H gamma seed).2.1 := by
  rw [correctorScoreProgram_run]
  exact parametrixProgram_value d n _ eta eta H gamma seed

theorem ScorePanelLegal.run_mem {d : ℕ} {A : Type*} {s H : ℝ} {program : ScoreProgram (Fin d) A}
    (h : ScorePanelLegal s H program) (score : ℝ → E d → E d)
    (e : ScoreEvent (Fin d)) (he : e∈(ScoreProgram.run score program).2) : e.1.time∈Icc s (s+H) := by
  induction program with
  | done a => exact False.elim (List.not_mem_nil he)
  | call q next ih =>
    change e∈(q,score q.variance q.physicalPoint)::(ScoreProgram.run score (next (score q.variance q.physicalPoint))).2 at he
    rcases List.mem_cons.mp he with he|he
    · subst e
      exact h.1
    · exact ih _ (h.2 _) he

theorem correctorScoreProgram_cutoff {d n : ℕ} {s eta R H δ : ℝ} (hH : 0≤H)
    (hδ : 0<δ) (hend : s+H≤-Real.log δ/2) (gamma force : ℝ → E d)
    (score : ℝ → E d → E d) (seed : Seed d n)
    (e : ScoreEvent (Fin d)) (he : e∈(ScoreProgram.run score
      (correctorScoreProgram d n s eta R H gamma force seed)).2) :
    0<e.1.variance ∧ δ≤e.1.variance ∧
      e.1.physicalPoint=SqrtDiffusion.Oracle.noiseScale e.1.time • e.1.point := by
  have ht:=(correctorScoreProgram_legal d n s eta R H hH gamma force seed).run_mem score e he
  refine ⟨Real.exp_pos _,?_,rfl⟩
  change δ≤Real.exp (-2*e.1.time)
  rw [← Real.exp_log hδ]
  apply Real.exp_le_exp.mpr
  linarith only [ht.2,hend]

end SqrtDiffusion.CurrentUpper
