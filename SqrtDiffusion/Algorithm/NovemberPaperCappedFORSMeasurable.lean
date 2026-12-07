import SqrtDiffusion.Algorithm.NovemberPaperCappedFORSTape

/-! Measurability of the raw-score interpreter on the independent finite
tape, not merely of its abstract accepted-density counterpart. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Algorithm.Execution ScoreProgram
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem measurable_family_nat {Y : Type*} [MeasurableSpace Y] (i : Ω → ℕ)
    (f : ℕ → Ω → Y) (hi : Measurable i) (hf : ∀ j, Measurable (f j)) :
    Measurable (fun w => f (i w) w) := by
  intro A hA
  have he : (fun w => f (i w) w) ⁻¹' A = ⋃ j : ℕ, (i ⁻¹' {j}) ∩ (f j ⁻¹' A) := by
    ext w
    constructor
    · intro hw
      exact mem_iUnion.mpr ⟨i w, rfl, hw⟩
    · intro hw
      obtain ⟨j,hj,hf'⟩ := mem_iUnion.mp hw
      change i w = j at hj
      change f (i w) w ∈ A
      rw [hj]
      exact hf'
  rw [he]
  exact MeasurableSet.iUnion fun j => (hi (measurableSet_singleton j)).inter (hf j hA)

theorem measurable_factor_run (B u τ : ℝ) (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (g x D : Ω → V) (w : Ω → FactorTape d) (hg : Measurable g) (hx : Measurable x)
    (hD : Measurable D) (hw : Measurable w) :
    Measurable (fun v => (ScoreProgram.run score (factorProgram B u τ (g v) (x v) (D v)
      (packFactor (w v)))).1) := by
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hda : Continuous adot := by unfold adot; fun_prop
  have hdb : Continuous bdot := by unfold bdot; fun_prop
  let zz := fun v => Real.sqrt (τ/2) • (w v).2.1
  let anchor := fun v => g v+Real.sqrt (τ/2) • (w v).2.2
  let p := fun v => a (w v).1 • x v + (1-a (w v).1) • anchor v + b (w v).1 • zz v
  let vel := fun v => adot (w v).1 • (x v-anchor v) + bdot (w v).1 • zz v
  have hzz : Measurable zz := by dsimp only [zz]; fun_prop
  have han : Measurable anchor := by dsimp only [anchor]; fun_prop
  have hp : Measurable p := by
    dsimp only [p]
    exact ((ha.measurable.comp hw.fst).smul hx).add
      ((measurable_const.sub (ha.measurable.comp hw.fst)).smul han) |>.add
      ((hb.measurable.comp hw.fst).smul hzz)
  have hvel : Measurable vel := by
    dsimp only [vel]
    exact ((hda.measurable.comp hw.fst).smul (hx.sub han)).add ((hdb.measurable.comp hw.fst).smul hzz)
  have hread : Measurable (fun v => score (Oracle.noiseVariance u) (p v)) :=
    hs.comp (measurable_const.prodMk hp)
  have he : (fun v => (ScoreProgram.run score (factorProgram B u τ (g v) (x v) (D v)
      (packFactor (w v)))).1) =
    fun v => (B+max (-B) (min B ((Oracle.noiseVariance u)⁻¹ *
      inner ℝ (vel v) (p v+Oracle.noiseVariance u • score (Oracle.noiseVariance u) (p v)-D v))))/(2*B) := by
    funext v
    simp only [factorProgram,packFactor,ScoreProgram.run,physicalQuery_point]
    rfl
  rw [he]
  fun_prop

theorem measurable_factor_product_run (B u τ : ℝ) (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (g x D : Ω → V) (hg : Measurable g) (hx : Measurable x) (hD : Measurable D)
    (ws : List (Ω → FactorTape d)) (hw : ∀ w ∈ ws, Measurable w) :
    Measurable (fun v => (ScoreProgram.run score (factorProduct B u τ (g v) (x v) (D v)
      (ws.map (fun w => packFactor (w v))))).1) := by
  induction ws with
  | nil => exact measurable_const
  | cons w ws ih =>
    have h₁ := measurable_factor_run B u τ score hs g x D w hg hx hD (hw w (by simp))
    have h₂ := ih (fun y hy => hw y (by simp only [List.mem_cons]; exact Or.inr hy))
    simp only [List.map_cons,factorProduct,ScoreProgram.run_bind,ScoreProgram.run]
    convert h₁.mul h₂ using 1

theorem measurable_attempts_run {n : ℕ} (B u τ : ℝ) (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (g D z : Ω → V) (hg : Measurable g) (hD : Measurable D) (hz : Measurable z)
    (ws : List (Ω → AttemptTape d n)) (hw : ∀ w ∈ ws, Measurable w) :
    Measurable (fun v => (ScoreProgram.run score (attempts B u τ n (g v) (D v) (z v)
      (ws.map (fun w => packAttempt (w v))))).1) := by
  induction ws with
  | nil => exact hz
  | cons w ws ih =>
    have hws : ∀ y ∈ ws, Measurable y := fun y hy => hw y (by simp only [List.mem_cons]; exact Or.inr hy)
    let prior := fun v => (ScoreProgram.run score (attempts B u τ n (g v) (D v) (z v)
      (ws.map (fun w => packAttempt (w v))))).1
    let X := fun v => g v+Real.sqrt τ • (w v).1
    have hw₁ := hw w (by simp)
    have hX : Measurable X := by dsimp only [X]; fun_prop
    let raw := List.ofFn (fun i : Fin n => fun v => (w v).2.2.1 i)
    have hn (j : ℕ) (f : Ω → FactorTape d) (hf : f ∈ raw.take j) : Measurable f := by
      have hf' := List.mem_of_mem_take hf
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf'
      exact (measurable_pi_apply i).comp hw₁.snd.snd.fst
    let prob := fun j v => (ScoreProgram.run score (factorProduct B u τ (g v) (X v) (D v)
      ((raw.take j).map (fun x => packFactor (x v))))).1
    have hprob : ∀ j, Measurable (prob j) :=
      fun j => measurable_factor_product_run B u τ score hs g X D hg hX hD (raw.take j) (hn j)
    have hall := measurable_family_nat (fun v => (w v).2.1) prob hw₁.snd.fst hprob
    have hf : Measurable (fun v => if (w v).2.2.2 ≤ prob (w v).2.1 v then X v else prior v) :=
      Measurable.ite (measurableSet_le hw₁.snd.snd.snd hall) hX (ih hws)
    have hcond : MeasurableSet {v | (w v).2.1 ≤ n} := (Set.to_countable {j : ℕ | j ≤ n}).measurableSet.preimage hw₁.snd.fst
    have hm : Measurable (fun v => if (w v).2.1 ≤ n then
        (if (w v).2.2.2 ≤ prob (w v).2.1 v then X v else prior v) else prior v) :=
      Measurable.ite hcond hf (ih hws)
    convert hm using 1
    funext v
    have hlist (j : ℕ) : (List.take j (packAttempt (w v)).factors) =
        (raw.take j).map (fun x => packFactor (x v)) := by
      simp only [packAttempt,raw,List.map_take,List.map_ofFn,Function.comp_def]
    simp only [List.map_cons, attempts,packAttempt,List.length_ofFn,and_self]
    by_cases hh : (w v).2.1 ≤ n
    · rw [ite_eq_left hh,ite_eq_left hh]
      simp only [ScoreProgram.run_bind]
      have hProbEq : (ScoreProgram.run score (factorProduct B u τ (g v) (X v) (D v)
          (List.take (w v).2.1 (packAttempt (w v)).factors))).1 = prob (w v).2.1 v := by
        rw [hlist]
      change (ScoreProgram.run score (if (w v).2.2.2 ≤ (ScoreProgram.run score
        (factorProduct B u τ (g v) (X v) (D v) (List.take (w v).2.1 (packAttempt (w v)).factors))).1
        then .done (X v) else attempts B u τ n (g v) (D v) (z v)
          (ws.map (fun w => packAttempt (w v))))).1 = _
      rw [hProbEq]
      split <;> rfl
    · rw [ite_eq_right hh,ite_eq_right hh]
      rfl


theorem measurable_row_run {n : ℕ} (B uHot uCool : ℝ) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (y : Ω → V) (hy : Measurable y)
    (ws : List (Ω → AttemptTape d n)) (hw : ∀ w ∈ ws, Measurable w) :
    Measurable (fun v => (ScoreProgram.run score (rowProgram B uHot uCool n (y v)
      (ws.map (fun w => packAttempt (w v))))).1) := by
  let raw := fun v => score (Oracle.noiseVariance uHot) (y v)
  have hraw : Measurable raw := hs.comp (measurable_const.prodMk hy)
  let g := fun v => y v+(Oracle.noiseVariance uHot-Oracle.noiseVariance uCool) • raw v
  let D := fun v => y v+Oracle.noiseVariance uHot • raw v
  have hg : Measurable g := by dsimp only [g]; fun_prop
  have hD : Measurable D := by dsimp only [D]; fun_prop
  have H := measurable_attempts_run B uCool (pairVariance uHot uCool) score hs g D y hg hD hy ws hw
  have hvar (x : V) : (physicalQuery uHot x).variance = Oracle.noiseVariance uHot := rfl
  simpa only [rowProgram,ScoreProgram.run,physicalQuery_point,hvar,g,D,raw] using H

theorem measurable_tape_row {n R : ℕ} (B uHot uCool : ℝ) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) :
    Measurable (fun w : V × (Fin R → AttemptTape d n) =>
      (ScoreProgram.run score (rowProgram B uHot uCool n w.1
        (List.ofFn (fun j => packAttempt (w.2 j))))).1) := by
  let tape : List ((V × (Fin R → AttemptTape d n)) → AttemptTape d n) :=
    List.ofFn (fun j => fun w => w.2 j)
  have h : ∀ f ∈ tape, Measurable f := by
    intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    exact (measurable_pi_apply j).comp measurable_snd
  simpa only [tape,List.map_ofFn,Function.comp_def] using measurable_row_run B uHot uCool score hs Prod.fst measurable_fst tape h

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
