import SqrtDiffusion.Algorithm.Execution.CoarseRoundMeasurable

/-! # Full-data measurability of the actual finite coarse loop -/
noncomputable section
set_option maxHeartbeats 1000000
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram MeasureTheory
universe u v
variable {ι : Type u} [Fintype ι] {α : Type v} [MeasurableSpace α]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h Cstar δ L : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (hscore : Measurable (Function.uncurry score))

include hscore in
theorem measurable_coarseLoop_run (n : ℕ) {z m : α → E} {previous : α → CoarseStored J ι}
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable previous)
    {gs : α → Fin n → Posterior.HullIndex J → Fin J → E} (hg : Measurable gs) :
    Measurable (fun a => run score (coarseLoopProgram hJ s h Cstar (z a) (m a) δ L n (gs a) (previous a))) := by
  classical
  induction n generalizing previous with
  | zero => exact (measurable_const.prodMk (hp.prodMk measurable_const)).prodMk measurable_const
  | succ n ih =>
    let values (a : α) := coarseRoundValues hJ s h (z a) (m a) score (previous a)
    have hv : Measurable values := measurable_coarseRoundValues hJ s h score hscore hz hm hp
    have hn := measurable_coarseRoundEvents hJ s h score hscore hz hm hp
    have hb := measurable_coarseAuxBlock_run hJ s h Cstar δ L score hscore hz hm hv
      ((measurable_pi_apply 0).comp hg)
    have ht := ih (measurable_someCoarse hv)
      (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hg)
    have hrecord := hv.prodMk hb.fst
    have hy := (ht.fst.fst.prodMk (ht.fst.snd.fst.prodMk
      (measurable_finiteList_cons hrecord ht.fst.snd.snd))).prodMk
      (measurable_finiteList_append hn (measurable_finiteList_append hb.snd ht.snd))
    have hno : Measurable (fun a =>
        ((false, some (values a), [(values a,
          (run score (coarseAuxBlockProgram hJ s h Cstar (z a) (m a) δ L (values a) (gs a 0))).1)]),
        coarseRoundEvents hJ s h (z a) (m a) score (previous a) ++
          (run score (coarseAuxBlockProgram hJ s h Cstar (z a) (m a) δ L (values a) (gs a 0))).2)) :=
      (measurable_const.prodMk ((measurable_someCoarse hv).prodMk
        (measurable_finiteList_cons hrecord measurable_const))).prodMk
        (measurable_finiteList_append hn hb.snd)
    have hguard : MeasurableSet {a | (run score
        (coarseAuxBlockProgram hJ s h Cstar (z a) (m a) δ L (values a) (gs a 0))).1.1 = true} :=
      (measurableSet_singleton true).preimage hb.fst.fst
    simpa only [run_coarseLoop_succ, values, Function.comp_def, Set.mem_singleton_iff] using (@Measurable.ite _ _ _ _ _ _ _ (fun _ => Classical.propDecidable _) hguard hy hno)

omit hJ s h Cstar δ L score hscore [Fintype ι] in
theorem measurable_coarsePrefixCache :
    Measurable (CoarsePrefixResult.cache (J := J) (ι := ι)) := by
  have hdata : Measurable (fun p : PrefixData J ι => match p with
      | .inl x => x.1 | .inr (.inl x) => x.1
      | .inr (.inr (.inl x)) => x.1 | .inr (.inr (.inr x)) => x.1) :=
    measurable_fst.sumElim (measurable_fst.sumElim (measurable_fst.sumElim measurable_fst))
  have ht := hdata.comp (comap_measurable (prefixDataEquiv J (ι := ι)))
  convert ht using 1
  funext pr
  cases pr <;> rfl

omit hJ s h Cstar δ L score hscore [Fintype ι] in
theorem measurable_coarsePrefixUsedSeeds {g0 g1 : α → Fin J → E} {pr : α → CoarsePrefixResult J ι}
    (h0 : Measurable g0) (h1 : Measurable g1) (hp : Measurable pr) :
    Measurable (fun a => (pr a).usedSeeds (g0 a) (g1 a)) := by
  exact (measurable_finiteList_cons h0 (measurable_finiteList_cons h1 measurable_const)).ite
    ((measurableSet_singleton true).preimage (measurable_startPassed.comp hp))
    (measurable_finiteList_cons h0 measurable_const)

include hscore in
theorem measurable_coarsePrecorrector_run (ell : ℝ) {z : α → E}
    {g0 g1 : α → Fin J → E} {gs : α → Fin J → Posterior.HullIndex J → Fin J → E}
    (hz : Measurable z) (h0 : Measurable g0) (h1 : Measurable g1) (hg : Measurable gs) :
    Measurable (fun a => run score (coarsePrecorrectorProgram hJ s h Cstar (z a) δ L ell (g0 a) (g1 a) (gs a))) := by
  classical
  let pr (a : α) := run score (coarsePrefixProgram s h (z a) δ L ell J (g0 a) (g1 a))
  have hp : Measurable pr := measurable_coarsePrefix_run score hscore
    (fun _ : α => s) (fun _ : α => h) (fun _ : α => δ) (fun _ : α => L) (fun _ : α => ell)
    z J g0 g1 measurable_const measurable_const measurable_const measurable_const measurable_const hz h0 h1
  have hc := measurable_coarsePrefixCache.comp hp.fst
  have hu := measurable_coarsePrefixUsedSeeds h0 h1 hp.fst
  have hl := measurable_coarseLoop_run hJ s h Cstar δ L score hscore J hz hc
    (measurable_const (a := (none : CoarseStored J ι))) hg
  have hy := (hp.fst.prodMk (hu.prodMk hl.fst)).prodMk (measurable_finiteList_append hp.snd hl.snd)
  have hn : Measurable (fun a => (((pr a).1, (pr a).1.usedSeeds (g0 a) (g1 a),
      (false, (none : CoarseStored J ι), ([] : List (CoarseRoundRecord J ι)))), (pr a).2)) := by
    exact (hp.fst.prodMk (hu.prodMk measurable_const)).prodMk hp.snd
  have hguard : MeasurableSet {a | (pr a).1.isReady = true} :=
    (measurableSet_singleton true).preimage (measurable_prefixIsReady.comp hp.fst)
  have ht := @Measurable.ite _ _ _ _ _ _ _ (fun _ => Classical.propDecidable _) hguard hy hn
  convert ht using 1
  funext a
  simp only [coarsePrecorrectorProgram, run_bind, pr, Function.comp_def]
  split <;> simp only [run_map, run, List.append_nil]

end SqrtDiffusion.Algorithm.Execution
