import SqrtDiffusion.Algorithm.DigestionRightCounted
import SqrtDiffusion.Algorithm.DigestionNativeKernelLaw

/-! Measurability of the count of the exact right-cell score tree,
without replacing that tree by its row budget. -/
noncomputable section
open MeasureTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Corrector.November
namespace SqrtDiffusion.Algorithm.Digestion

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)
variable {d N J q : ℕ}
set_option maxRecDepth 4000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 180000

private abbrev RowArg (c : ProgramConfig) (d N J q : ℕ) :=
  State N (E[d]) × AddressedRowSeed c d N J q

private def rightRowAddr (c : ProgramConfig) (score : ℝ → E[d] → E[d])
    (p : RowArg c d N J q) : Addr N J :=
  (p.1.1, (c.draw score (p.1,p.2.1)).1)

private def rightRowBase (J q : ℕ) (i : Site N) : ℕ :=
  if hi : i.val < N then (if capacity J i.val hi = 0 then 1 else 1+q) else 0

private def correctorCount (d n : ℕ) (h : ℝ)
    (u : SqrtDiffusion.Simulation.OneCoin.Seed d n) : ℕ := by
  classical
  exact if SqrtDiffusion.Simulation.OneCoin.valid d h (List.ofFn u.1) ∧
    SqrtDiffusion.Simulation.gaussianCoinValid u.2.2.1 then n else 0

private theorem correctorCount_measurable (d n : ℕ) (h : ℝ) :
    Measurable (correctorCount d n h) := by
  let U := SqrtDiffusion.Simulation.OneCoin.Seed d n
  have hg : MeasurableSet {u : U | SqrtDiffusion.Simulation.OneCoin.valid d h
      (List.ofFn u.1) ∧ SqrtDiffusion.Simulation.gaussianCoinValid u.2.2.1} :=
    (SqrtDiffusion.Simulation.OneCoin.measurableSet_valid n (fun _ : U => h)
      Prod.fst measurable_const measurable_fst).inter
      (SqrtDiffusion.Simulation.measurableSet_gaussianCoinValid.preimage measurable_snd.snd.fst)
  exact Measurable.ite hg measurable_const measurable_const

private def rightRowExtra (c : ProgramConfig) (p : RowArg c d N J q)
    (k : Addr N J) : ℕ :=
  correctorCount d c.order (c.stepAt N k.2) (p.2.2 k)

private theorem rightRowExtra_measurable (c : ProgramConfig) :
    Measurable (fun p : Addr N J × RowArg c d N J q => rightRowExtra c p.2 p.1) := by
  apply measurable_from_prod_countable_right
  intro k
  have hg : Measurable (fun p : RowArg c d N J q => p.2.2 k) :=
    (measurable_pi_apply k).comp measurable_snd.snd
  exact (correctorCount_measurable d c.order (c.stepAt N k.2)).comp hg

private def rightRowCount (c : ProgramConfig) (score : ℝ → E[d] → E[d])
    (p : RowArg c d N J q) : ℕ :=
  rightRowBase J q p.1.1 + (((c.Jp+1)*c.m-max 1 c.m) + rightRowExtra c p (rightRowAddr c score p))

private theorem rightRowCount_measurable (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (score : ℝ → E[d] → E[d]) (hs : Measurable (Function.uncurry score)) :
    Measurable (rightRowCount (N := N) (J := J) (q := q) c score) := by
  classical
  have hin : Measurable (fun p : RowArg c d N J q => (p.1,p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hd : Measurable (fun p : RowArg c d N J q => c.draw score (p.1,p.2.1)) :=
    (c.draw_measurable (N := N) (J := J) (q := q) hab hN score hs).comp hin
  have hk : Measurable (rightRowAddr (N := N) (J := J) (q := q) c score) :=
    measurable_fst.fst.prodMk hd.fst
  have he := rightRowExtra_measurable (d := d) (N := N) (J := J) (q := q) c
  have hpair : Measurable (fun p : RowArg c d N J q => (rightRowAddr c score p,p)) :=
    hk.prodMk measurable_id
  have hextraComp : Measurable ((fun z : Addr N J × RowArg c d N J q => rightRowExtra c z.2 z.1) ∘
      (fun p : RowArg c d N J q => (rightRowAddr c score p,p))) :=
    he.comp hpair
  have hextra : Measurable (fun p : RowArg c d N J q => rightRowExtra c p (rightRowAddr c score p)) := by
    have hEq : (fun p : RowArg c d N J q => rightRowExtra c p (rightRowAddr c score p)) =
        ((fun z : Addr N J × RowArg c d N J q => rightRowExtra c z.2 z.1) ∘
          (fun p : RowArg c d N J q => (rightRowAddr c score p,p))) := by
      funext p
      rfl
    exact Eq.mpr (congrArg (fun f : RowArg c d N J q → ℕ => Measurable f) hEq) hextraComp
  have hsLoc : Measurable (fun p : RowArg c d N J q => p.1.1) := measurable_fst.fst
  have hbaseComp : Measurable ((rightRowBase (N := N) J q) ∘ (fun p : RowArg c d N J q => p.1.1)) :=
    (measurable_of_countable (rightRowBase (N := N) J q)).comp hsLoc
  have hbase : Measurable (fun p : RowArg c d N J q => rightRowBase J q p.1.1) := by
    have hEq : (fun p : RowArg c d N J q => rightRowBase J q p.1.1) =
        ((rightRowBase (N := N) J q) ∘ (fun p : RowArg c d N J q => p.1.1)) := by
      funext p
      rfl
    exact Eq.mpr (congrArg (fun f : RowArg c d N J q → ℕ => Measurable f) hEq) hbaseComp
  have hrest : Measurable (fun p : RowArg c d N J q =>
      (c.Jp+1)*c.m-max 1 c.m + rightRowExtra c p (rightRowAddr c score p)) :=
    measurable_const.add hextra
  exact hbase.add hrest

private theorem liveRowRight_run_count (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (score : ℝ → E[d] → E[d])
    (x : State N (E[d])) (hx : x.1.val < N) (g : AddressedRowSeed c d N J q) :
    (ScoreProgram.run score (liveRowRight c hab hN hm hr x hx g.1.1 g.1.2
      (fun j => g.2 (x.1,j)))).2.length = rightRowCount c score (x,g) := by
  let s := uniformClock c.a c.b x.1
  let R := fixedPaidSelectorAt (J := J) hx (c.hf N) c.precision c.sigma s x.2 g.1.1
  have hsel := (fixedPaidSelectorAt_exactCalls (J := J) hx (c.hf N) c.precision c.sigma
    s x.2 g.1.1).run_length score
  have hchoice := fixedPaidSelectorAt_run (J := J) hx (c.hf N) c.precision c.sigma
    s x.2 g.1.1 score
  unfold liveRowRight
  rw [run_bind]
  change ((ScoreProgram.run score R).2 ++ _).length = _
  rw [List.length_append,hsel,run_map]
  rw [ExactCalls.run_length (visitAfterCacheRight_exactCalls _ _ _ _ _ _ _ _ _ _ _ _ _) score]
  have haddr : rightRowAddr c score (x,g) = (x.1,(ScoreProgram.run score R).1.1) := by
    unfold rightRowAddr ProgramConfig.draw fixedSelector
    dsimp only [Prod.fst,Prod.snd]
    rw [dite_eq_left hx]
    exact congrArg (fun u : Level J × E[d] => (x.1,u.1)) hchoice.symm
  rw [rightRowCount,rightRowBase,dite_eq_left hx,haddr]
  rfl

/-- On the genuine right-cell program every adaptive row’s actual score
charge is measurable, including zero-corrector-query seed fallbacks. -/
theorem ProgramConfig.nativeProgramRight_count_measurable (c : ProgramConfig) {d N J q : ℕ}
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → E[d] → E[d]) (hs : Measurable (Function.uncurry score)) :
    Measurable (fun w : c.NativeTape d N J q => (ScoreProgram.run score (c.nativeProgramRight hab hN hm hr w)).2.length) := by
  classical
  let W := c.NativeTape d N J q
  let Q := W × State N (E[d])
  let seed (i : ℕ) (w : W) := c.extendTape w.2 i
  have hseed (i : ℕ) : Measurable (seed i) := by
    unfold seed ProgramConfig.extendTape
    split
    · exact (measurable_pi_apply _).comp measurable_snd
    · exact measurable_const
  let row (w : W) (i : ℕ) (z : State N (E[d])) := if hv : z.1.val < N then
    liveRowRight c hab hN hm hr z hv (seed i w).1.1 (seed i w).1.2
      (fun j => (seed i w).2 (z.1,j)) else .done z
  let A (i : ℕ) (p : Q) : RowArg c d N J q := (p.2, seed i p.1)
  let T (p : RowArg c d N J q) := c.rightAddressedStep hab hN hm hr score p.1 p.2
  let count (m i : ℕ) (p : Q) := (ScoreProgram.run score (cappedScoreState (row p.1) m i p.2)).2.length
  have hA (i : ℕ) : Measurable (A i) := measurable_snd.prodMk ((hseed i).comp measurable_fst)
  have hT : Measurable T := c.rightAddressedStep_measurable hab hN hm hr score hs
  have hcount (m i : ℕ) : Measurable (count m i) := by
    induction m generalizing i with
    | zero => exact measurable_const
    | succ m ih =>
      have hguard : MeasurableSet {p : Q | p.2.1 = terminal N} :=
        (measurableSet_singleton _).preimage
          (measurable_snd.fst : Measurable (fun p : Q => p.2.1))
      have hEq (p : Q) :
          count (m+1) i p = if p.2.1 = terminal N then 0 else
            rightRowCount c score (A i p) + count m (i+1) (p.1,T (A i p)) := by
        unfold count
        rw [cappedScoreState]
        split
        · simp only [ScoreProgram.run,List.length_nil]
        · rename_i hnt
          have hv : p.2.1.val < N := by
            refine lt_of_le_of_ne (Nat.le_of_lt_succ p.2.1.isLt) ?_
            intro h
            exact hnt (Fin.ext h)
          simp only [run_bind,List.length_append,row,dite_eq_left hv]
          rw [c.liveRowRight_run_eq_rightAddressedStep hab hN hm hr score _ _ (seed i p.1),
              liveRowRight_run_count]
      rw [funext hEq]
      exact Measurable.ite hguard measurable_const
        (((rightRowCount_measurable c hab hN score hs).comp (hA i)).add
          ((ih (i+1)).comp (measurable_fst.prodMk (hT.comp (hA i)))))
  have hi : Measurable (fun w : W => (w,startTag (N := N) w.1)) :=
    measurable_id.prodMk (measurable_const.prodMk measurable_fst)
  have heq (w : W) :
      (ScoreProgram.run score (c.nativeProgramRight hab hN hm hr w)).2.length =
        count (c.cap N J) 0 (w,startTag (N := N) w.1) := by
    have hz : (0 : Site N) = (⟨0,Nat.zero_lt_succ N⟩ : Site N) := Fin.ext rfl
    simp only [ProgramConfig.nativeProgramRight,cappedProgramRight,cappedScoreResult,run_map,
      count,row,seed,startTag,hz]
  rw [funext heq]
  exact (hcount _ _).comp hi

end SqrtDiffusion.Algorithm.Digestion
