import SqrtDiffusion.Algorithm.Execution.FiniteListMeasurable
import SqrtDiffusion.Simulation.NestedOneCoinSubdivisionOracle

/-! # Natural full-data one-coin record maps

All five original record coordinates, including ordered weights and sites,
retain their existing product/list spaces. Fallbacks are observations only.
Contract independently reviewed by sec6_source and released by root.
-/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace

namespace DiffusionLower.Companion.OneCoinRecords
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Simulation
open SqrtDiffusion.Simulation.OneCoin
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]

/-- Appending a recorded site preserves the natural finite-product coproduct. -/
theorem list_snoc {X : Type v} [MeasurableSpace X] {xs : Ω → List X} {x : Ω → X}
    (hxs : Measurable xs) (hx : Measurable x) : Measurable (fun w => xs w ++ [x w]) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · have he : (fun w => xs w ++ [x w]) = (fun _ : Ω => ([] : List X)) :=
      funext fun w => isEmptyElim (x w)
    rw [he]
    exact measurable_const
  let x0 : X := Classical.choice hX
  let f (n : ℕ) (w : Ω) : List X := List.ofFn fun i : Fin (n + 1) =>
    Fin.lastCases (x w) (fun j => (xs w)[j.val]?.getD (x w)) i
  have hm (n : ℕ) : Measurable (f n) := by
    apply (measurable_finiteList_ofFn (n + 1)).comp
    apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last] using hx
    · have hget : Measurable (fun p : List X × X => p.1[j.val]?.getD p.2) := by
        have he : (fun p : List X × X => p.1[j.val]?.getD p.2) =
            fun p => if j.val < p.1.length then p.1[j.val]?.getD x0 else p.2 := by
          funext p
          by_cases hj : j.val < p.1.length <;> simp [hj]
        rw [he]
        exact Measurable.ite (measurableSet_lt measurable_const
          (measurable_finiteList_length.comp measurable_fst))
          ((measurable_finiteList_getD j.val x0).comp measurable_fst) measurable_snd
      simpa only [Fin.lastCases_castSucc, Function.comp_def] using hget.comp (hxs.prodMk hx)
  have he (w : Ω) : f (xs w).length w = xs w ++ [x w] := by
    dsimp only [f]
    rw [List.ofFn_succ_last]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    congr 1
    have hget : (fun j : Fin (xs w).length => (xs w)[j.val]?.getD (x w)) =
        fun j => (xs w)[j.val] := by
      funext j
      rw [List.getElem?_eq_getElem j.isLt]
      rfl
    rw [hget, List.ofFn_getElem]
  simpa only [he] using measurable_nat_cases (fun w => (xs w).length)
    (measurable_finiteList_length.comp hxs) f hm

/-- Explicit incomplete-prefix observations; source completed statistics remain untouched. -/
def zeroRecord (d : ℕ) : Record d := (0, 0, [], 0, [])
def zeroExecution (d : ℕ) : Bool × Record d := (false, zeroRecord d)
def zeroSubdivision (d : ℕ) : SubdivisionResult d := (0, [])

variable {d : ℕ}

/-- Literal backwards-skeleton record update, including its chronological sites. -/
def skeletonUpdate (eta t u : ℝ) (q : StepSeed d) (inner : Record d) (value : E d) : Record d :=
  let w := Real.sqrt (2 * t / eta) * ⟪value, q.2⟫
  (inner.1 + Real.sqrt (2 * eta * (t - u)) • q.2,
    1 + w * inner.2.1, w :: inner.2.2.1, inner.2.2.2.1 + 1,
    inner.2.2.2.2 ++ [(u, inner.1)])

theorem skeleton_update {eta t u : Ω → ℝ} {q : Ω → StepSeed d}
    {inner : Ω → Record d} {value : Ω → E d}
    (he : Measurable eta) (ht : Measurable t) (hu : Measurable u)
    (hq : Measurable q) (hi : Measurable inner) (hv : Measurable value) :
    Measurable (fun a => skeletonUpdate (eta a) (t a) (u a) (q a) (inner a) (value a)) := by
  have hw : Measurable (fun a => Real.sqrt (2 * t a / eta a) * ⟪value a, (q a).2⟫) :=
    ((ht.const_mul 2).div he).sqrt.mul (hv.inner hq.snd)
  exact (hi.fst.add ((((he.const_mul 2).mul (ht.sub hu)).sqrt).smul hq.snd)).prodMk
    ((measurable_const.add (hw.mul hi.snd.fst)).prodMk
      ((measurable_finiteList_cons hw hi.snd.snd.fst).prodMk
        ((hi.snd.snd.snd.fst.add_const 1).prodMk
          (list_snoc hi.snd.snd.snd.snd (hu.prodMk hi.fst)))))

/-- Literal one-coin decision, retaining the source record on rejection. -/
def executionUpdate (coin : GaussianCoinSeed) (fallback : E d) (r : Record d) : Bool × Record d :=
  let accepted := decide (gaussianCoin coin ≤ acceptance r.2.1)
  (accepted, (if accepted then r.1 else fallback), r.2)

theorem execution_update {coin : Ω → GaussianCoinSeed} {fallback : Ω → E d} {r : Ω → Record d}
    (hc : Measurable coin) (hf : Measurable fallback) (hr : Measurable r) :
    Measurable (fun a => executionUpdate (coin a) (fallback a) (r a)) := by
  have hacc : Measurable (fun a => decide (gaussianCoin (coin a) ≤ acceptance (r a).2.1)) := by
    apply measurable_to_bool
    have he : (fun a => decide (gaussianCoin (coin a) ≤ acceptance (r a).2.1)) ⁻¹' {true} =
        {a | gaussianCoin (coin a) ≤ acceptance (r a).2.1} := by ext a; simp
    rw [he]
    exact measurableSet_le (measurable_gaussianCoin.comp hc)
      ((measurable_const : Measurable (fun _ : Ω => (1 : ℝ))).min
        ((measurable_const : Measurable (fun _ : Ω => (0 : ℝ))).max (hr.snd.fst.sub_const (1/2))))
  have hs : MeasurableSet {a | decide (gaussianCoin (coin a) ≤ acceptance (r a).2.1) = true} :=
    hacc (measurableSet_singleton true)
  exact hacc.prodMk ((Measurable.ite hs hr.fst hf).prodMk hr.snd)

theorem subdivision_cons {head : Ω → Bool × Record d} {tail : Ω → SubdivisionResult d}
    (hh : Measurable head) (ht : Measurable tail) :
    Measurable (fun a => ((tail a).1, head a :: (tail a).2) : Ω → SubdivisionResult d) :=
  ht.fst.prodMk (measurable_finiteList_cons hh ht.snd)

end DiffusionLower.Companion.OneCoinRecords
