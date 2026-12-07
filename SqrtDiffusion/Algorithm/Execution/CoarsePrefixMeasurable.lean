import SqrtDiffusion.Algorithm.Execution.PrefixDataMeasurable
import SqrtDiffusion.Algorithm.Execution.CoarsePrefixCount

/-! # Jointly measurable short-circuit output and variable-length score trace -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
open scoped RealInnerProductSpace
universe u v
variable {ι : Type u} [Fintype ι] {α : Type v} [MeasurableSpace α]
local notation "E" => EuclideanSpace ℝ ι

omit [Fintype ι] in
/-- Fixed finite concatenation stays in the genuine coproduct trace space. -/
theorem measurable_scoreTrace_two_blocks {N : ℕ}
    {a b : α → ScoreEvent ι} {f g : α → Fin N → ScoreEvent ι}
    (ha : Measurable a) (hb : Measurable b)
    (hf : ∀ i, Measurable (fun x => f x i)) (hg : ∀ i, Measurable (fun x => g x i)) :
    Measurable (fun x => (a x :: List.ofFn (f x)) ++ (b x :: List.ofFn (g x))) := by
  let row (x : α) (k : Fin 2) : Fin (N + 1) → ScoreEvent ι :=
    if k = 0 then Fin.cases (motive := fun _ => ScoreEvent ι) (a x) (f x)
    else Fin.cases (motive := fun _ => ScoreEvent ι) (b x) (g x)
  have hr (k : Fin 2) (i : Fin (N + 1)) : Measurable (fun x => row x k i) := by
    dsimp [row]
    split
    · exact Fin.cases ha hf i
    · exact Fin.cases hb hg i
  have hm := measurable_scoreTrace_rows (Nat.succ_pos N) hr
  simpa [row, List.ofFn_succ, Fin.cases_zero, Fin.cases_succ] using hm

theorem measurable_finishCoarsePrefix {N : ℕ} (z cache : α → E) (v L ell : α → ℝ)
    (r0 r1 : α → Tests.ExactMomentRun (ι := ι) N)
    (hz : Measurable z) (hc : Measurable cache) (hv : Measurable v)
    (hL : Measurable L) (hell : Measurable ell) (h0 : Measurable r0) (h1 : Measurable r1) :
    Measurable (fun a => finishCoarsePrefix (z a) (cache a) (v a) (L a) (ell a) (r0 a) (r1 a)) := by
  have hmix : Measurable (fun a => (Tests.runExactMixedTimeStored (z a) (v a) (r0 a) (r1 a)).statistic) := by
    exact ((hv.sub measurable_const).mul ((hz.sub (measurable_momentNominal.comp h0)).inner
      (measurable_momentOffset.comp h1))).sub
      (((hv.pow_const 2).sub measurable_const).div_const 2 |>.mul
        ((measurable_momentTrace.comp h1).sub (measurable_momentTrace.comp h0)))
  exact Measurable.ite (measurableSet_le (measurable_momentStatistic.comp h1) hL)
    (Measurable.ite (measurableSet_le hmix hell)
      (measurable_ready hc h0 h1 hmix) (measurable_mixedRejected hc h0 h1 hmix))
    (measurable_lookaheadRejected hc h0 h1)

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (hscore : Measurable (Function.uncurry score))
variable (s h δ L ell : α → ℝ) (z : α → EuclideanSpace ℝ ι)
variable (N : ℕ) (g0 g1 : α → Fin N → EuclideanSpace ℝ ι)
variable (hs : Measurable s) (hh : Measurable h) (hδ : Measurable δ)
variable (hL : Measurable L) (hell : Measurable ell) (hz : Measurable z)
variable (hg0 : Measurable g0) (hg1 : Measurable g1)

include hscore hs hδ hz hg0 in
theorem measurable_prefixBaseline :
    Measurable (fun a => prefixBaseline score (s a) (z a) (δ a) N (g0 a)) := by
  have hc := (Oracle.measurable_normalizedField hscore).comp (hs.prodMk hz)
  exact measurable_runCachedMoment_data score hscore s (fun _ => 1) δ z _ _ N g0
    hs measurable_const hδ hz hc hc hg0

include hscore hs hh hz in
theorem measurable_prefixEuler : Measurable (fun a => prefixEuler score (s a) (h a) (z a)) := by
  have hc := (Oracle.measurable_normalizedField hscore).comp (hs.prodMk hz)
  unfold prefixEuler Predictor.directEulerCurve
  exact hz.add (((hs.add (hh.const_mul 3)).sub hs).exp.sub measurable_const |>.smul hc)

include hscore hs hh hδ hz hg1 in
theorem measurable_prefixLookahead :
    Measurable (fun a => prefixLookahead score (s a) (h a) (z a) (δ a) N (g1 a)) := by
  exact measurable_runMoment_data score hscore (fun a => s a + 3 * h a)
    (fun a => Real.exp (3 * h a)) δ _ _ N g1
    (hs.add (hh.const_mul 3)) ((hh.const_mul 3).exp) hδ
    (measurable_prefixEuler score hscore s h z hs hh hz)
    ((Oracle.measurable_normalizedField hscore).comp (hs.prodMk hz)) hg1

include hscore hs hh hδ hL hell hz hg0 hg1 in
theorem measurable_coarsePrefix_result :
    Measurable (fun a => (run score (coarsePrefixProgram (s a) (h a) (z a)
      (δ a) (L a) (ell a) N (g0 a) (g1 a))).1) := by
  have hc := (Oracle.measurable_normalizedField hscore).comp (hs.prodMk hz)
  have h0 := measurable_prefixBaseline score hscore s δ z N g0 hs hδ hz hg0
  have h1 := measurable_prefixLookahead score hscore s h δ z N g1 hs hh hδ hz hg1
  simp only [run_coarsePrefixProgram, apply_ite Prod.fst]
  exact Measurable.ite (measurableSet_le (measurable_momentStatistic.comp h0) hL)
    (measurable_finishCoarsePrefix z _ _ L ell _ _ hz hc ((hh.const_mul 3).exp) hL hell h0 h1)
    (measurable_startRejected hc h0)

include hscore hs hh hδ hL hz hg0 hg1 in
theorem measurable_coarsePrefix_trace :
    Measurable (fun a => (run score (coarsePrefixProgram (s a) (h a) (z a)
      (δ a) (L a) (ell a) N (g0 a) (g1 a))).2) := by
  have h0 := measurable_prefixBaseline score hscore s δ z N g0 hs hδ hz hg0
  have ht := hs.add (hh.const_mul 3)
  have hx := measurable_prefixEuler score hscore s h z hs hh hz
  have he0 := measurable_scoreEvent_mk score hscore s z hs hz
  have he1 := measurable_scoreEvent_mk score hscore _ _ ht hx
  have hp0 := measurable_momentProbeEvent score hscore s δ z N g0 hs hδ hz hg0
  have hp1 := measurable_momentProbeEvent score hscore _ δ _ N g1 ht hδ hx hg1
  simp only [run_coarsePrefixProgram, apply_ite Prod.snd]
  exact Measurable.ite (measurableSet_le (measurable_momentStatistic.comp h0) hL)
    (measurable_scoreTrace_two_blocks he0 he1 hp0 hp1)
    (measurable_scoreTrace_head he0 hp0)

include hscore hs hh hδ hL hell hz hg0 hg1 in
theorem measurable_coarsePrefix_run :
    Measurable (fun a => run score (coarsePrefixProgram (s a) (h a) (z a)
      (δ a) (L a) (ell a) N (g0 a) (g1 a))) :=
  (measurable_coarsePrefix_result score hscore s h δ L ell z N g0 g1 hs hh hδ hL hell hz hg0 hg1).prodMk
    (measurable_coarsePrefix_trace score hscore s h δ L ell z N g0 g1 hs hh hδ hL hz hg0 hg1)

end SqrtDiffusion.Algorithm.Execution
