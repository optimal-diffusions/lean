import SqrtDiffusion.Algorithm.NovemberPaperCappedFORSMeasurable

/-! The length of the *actual* raw-score trace is measurable in the initial
point and the finite tape whenever the raw score is jointly measurable.
This is separate from the score-independent measurable majorant. -/
noncomputable section
open MeasureTheory SqrtDiffusion.Algorithm.Execution ScoreProgram
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem factorProduct_run_count (B u τ : ℝ) (score : ℝ → V → V)
    (g x D : V) (ws : List (FactorSeed d)) :
    (ScoreProgram.run score (factorProduct B u τ g x D ws)).2.length = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp [factorProduct,factorProgram,ScoreProgram.run_bind,ScoreProgram.run,ih,Nat.add_comm]

theorem measurable_attempts_run_count {n : ℕ} (B u τ : ℝ) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (g D z : Ω → V)
    (hg : Measurable g) (hD : Measurable D)
    (ws : List (Ω → AttemptTape d n)) (hw : ∀ w ∈ ws, Measurable w) :
    Measurable (fun v => (ScoreProgram.run score (attempts B u τ n (g v) (D v) (z v)
      (ws.map (fun w => packAttempt (w v))))).2.length) := by
  induction ws with
  | nil => exact measurable_const
  | cons w ws ih =>
    let prior := fun v => (ScoreProgram.run score (attempts B u τ n (g v) (D v) (z v)
      (ws.map (fun a => packAttempt (a v))))).2.length
    have hprior : Measurable prior := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
    let X := fun v => g v + Real.sqrt τ • (w v).1
    have hw₁ := hw w (by simp)
    have hX : Measurable X := by dsimp only [X]; fun_prop
    let raw := List.ofFn (fun i : Fin n => fun v => (w v).2.2.1 i)
    have hn (j : ℕ) (f : Ω → FactorTape d) (hf : f ∈ raw.take j) : Measurable f := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hf)
      exact (measurable_pi_apply i).comp hw₁.snd.snd.fst
    let prob := fun j v => (ScoreProgram.run score (factorProduct B u τ (g v) (X v) (D v)
      ((raw.take j).map (fun f => packFactor (f v))))).1
    have hprob (j : ℕ) : Measurable (prob j) :=
      measurable_factor_product_run B u τ score hs g X D hg hX hD (raw.take j) (hn j)
    have hall := measurable_family_nat (fun v => (w v).2.1) prob hw₁.snd.fst hprob
    have hgate : Measurable (fun v => if (w v).2.2.2 ≤ prob (w v).2.1 v then 0 else prior v) :=
      Measurable.ite (measurableSet_le hw₁.snd.snd.snd hall) measurable_const hprior
    have hcap : MeasurableSet {v | (w v).2.1 ≤ n} :=
      (Set.to_countable {j : ℕ | j ≤ n}).measurableSet.preimage hw₁.snd.fst
    have hm : Measurable (fun v => if (w v).2.1 ≤ n then
        (w v).2.1 + (if (w v).2.2.2 ≤ prob (w v).2.1 v then 0 else prior v) else prior v) :=
      Measurable.ite hcap (hw₁.snd.fst.add hgate) hprior
    convert hm using 1
    funext v
    have hlist (j : ℕ) : (packAttempt (w v)).factors.take j =
        (raw.take j).map (fun f => packFactor (f v)) := by
      simp only [packAttempt,raw,List.map_take,List.map_ofFn,Function.comp_def]
    rw [List.map_cons,attempts]
    have hlen : (packAttempt (w v)).factors.length = n := by simp [packAttempt]
    simp only [hlen,and_self,show (packAttempt (w v)).poisson = (w v).2.1 by rfl]
    by_cases hc : (w v).2.1 ≤ n
    · simp only [hc,ite_true,ScoreProgram.run_bind,List.length_append,factorProduct_run_count,
        List.length_take,hlen,min_eq_left hc]
      congr 1
      rw [hlist]
      change (ScoreProgram.run score (if (w v).2.2.2 ≤ prob (w v).2.1 v then
        .done (X v) else attempts B u τ n (g v) (D v) (z v)
          (ws.map (fun f => packAttempt (f v))))).2.length = _
      split <;> rfl
    · simp only [hc,ite_false,prior]

theorem measurable_row_run_count {n : ℕ} (B uHot uCool : ℝ) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (y : Ω → V) (hy : Measurable y)
    (ws : List (Ω → AttemptTape d n)) (hw : ∀ w ∈ ws, Measurable w) :
    Measurable (fun v => (ScoreProgram.run score (rowProgram B uHot uCool n (y v)
      (ws.map (fun w => packAttempt (w v))))).2.length) := by
  let raw := fun v => score (Oracle.noiseVariance uHot) (y v)
  have hraw : Measurable raw := hs.comp (measurable_const.prodMk hy)
  let g := fun v => y v+(Oracle.noiseVariance uHot-Oracle.noiseVariance uCool) • raw v
  let D := fun v => y v+Oracle.noiseVariance uHot • raw v
  have hg : Measurable g := by dsimp only [g]; fun_prop
  have hD : Measurable D := by dsimp only [D]; fun_prop
  have hm := measurable_attempts_run_count B uCool (pairVariance uHot uCool) score hs g D y hg hD ws hw
  have hvar (x : V) : (physicalQuery uHot x).variance = Oracle.noiseVariance uHot := rfl
  simpa only [rowProgram,ScoreProgram.run,physicalQuery_point,hvar,g,D,raw,List.length_cons] using
    hm.add_const 1

/-- Joint measurability in arbitrary measurable initial-point and tape coordinates. -/
theorem measurable_fullProgram_run_count {R n : ℕ} (B : ℝ) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (k : ℕ) (clock : Fin k → ℝ × ℝ)
    (y : Ω → V) (hy : Measurable y) (rows : Ω → Fin k → Fin R → AttemptTape d n)
    (hrows : Measurable rows) :
    Measurable (fun v => (ScoreProgram.run score (fullProgram B n (y v) (packRows clock (rows v)))).2.length) := by
  induction k generalizing y with
  | zero => exact measurable_const
  | succ k ih =>
    let ws : List (Ω → AttemptTape d n) := List.ofFn (fun j => fun v => rows v 0 j)
    have hws : ∀ w ∈ ws, Measurable w := by
      intro w hw
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
      exact (measurable_pi_apply j).comp ((measurable_pi_apply 0).comp hrows)
    let p := fun v => rowProgram B (clock 0).1 (clock 0).2 n (y v)
      (List.ofFn (fun j => packAttempt (rows v 0 j)))
    have hv : Measurable (fun v => (ScoreProgram.run score (p v)).1) := by
      simpa only [p,ws,List.map_ofFn,Function.comp_def] using
        measurable_row_run B (clock 0).1 (clock 0).2 score hs y hy ws hws
    have hcount : Measurable (fun v => (ScoreProgram.run score (p v)).2.length) := by
      simpa only [p,ws,List.map_ofFn,Function.comp_def] using
        measurable_row_run_count B (clock 0).1 (clock 0).2 score hs y hy ws hws
    have htail : Measurable (fun (v : Ω) (i : Fin k) => rows v i.succ) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hrows
    have hrest := ih (fun i => clock i.succ) (fun v => (ScoreProgram.run score (p v)).1) hv
      (fun v i => rows v i.succ) htail
    convert hcount.add hrest using 1
    funext v
    simp only [packRows,List.ofFn_succ,fullProgram,ScoreProgram.run_bind,List.length_append,p,Pi.add_apply]

theorem measurable_paidFiniteFORS_run_count {k R n : ℕ} (B uInit : ℝ) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (clock : Fin k → ℝ × ℝ) :
    Measurable (fun w : FullTape d k R n =>
      (ScoreProgram.run score (paidFiniteFORS B uInit clock w)).2.length) :=
  measurable_fullProgram_run_count B score hs k clock _ ((measurable_const_smul _).comp measurable_fst)
    Prod.snd measurable_snd

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
