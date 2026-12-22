import SqrtDiffusion.CurrentMatching.SelectorFamily

/-! Arbitrary-reply measurability of the literal finite causal predictor.
The recurrence stores and reuses each paid nodal value exactly as executed. -/
noncomputable section
open MeasureTheory
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Corrector.November SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion
namespace SqrtDiffusion.CurrentMatching
open DiffusionLower.Companion
variable {d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Rec" => E × (ℕ → E)
set_option maxHeartbeats 1000000
local instance : Monad (ScoreProgram (Fin d)) where
  pure := ScoreProgram.done
  bind := ScoreProgram.bind
  map := ScoreProgram.map

/-- A paid Gaussian nodal instruction is measurable on every arbitrary raw
prefix, jointly in its cache, query point, and external Gaussian tape. -/
theorem paidGaussianNode_family (m : NodalMesh r) (i : ℕ)
    {s a : Ω → ℝ} {c x : Ω → E} {g : Ω → ℕ → E}
    (hs : Measurable s) (ha : Measurable a) (hc : Measurable c)
    (hx : Measurable x) (hg : Measurable g) :
    ProgramMeasurability.FamilyMeasurable
      (fun w => paidGaussianNode m (s w) (a w) (c w) (g w) i (x w)) 0 := by
  have hb : Measurable (fun w => nodeQueryScale (a w)) := (measurable_const.add ha).sqrt
  have hu : Measurable (fun w => nodeQueryTime (s w) (m.time i) (a w)) :=
    (hs.add measurable_const).add hb.log
  have hp : Measurable (fun w => nodeQueryPoint (m.time i) (a w) (x w) (c w) (g w i)) :=
    hb.inv.smul ((hx.add ((ha.mul measurable_const).smul hc)).add
      (ha.sqrt.smul ((measurable_pi_apply i).comp hg)))
  exact ProgramMeasurability.map _ _ 0 0
    (ProgramMeasurability.normalizedAsk (measurable_scoreQuery hu hp))
    ((hb.comp measurable_fst).inv.smul measurable_snd)

private def predictorAdvance (m : NodalMesh r) (z c : E) (i : ℕ) (rec : Rec) (a : E) : Rec :=
  let tab := Function.update rec.2 i a
  let e := euler z c (m.time (i+1))
  (if i<m.startup then e else e+(rec.1-euler z c (m.time i))+
    (m.time (i+1)-m.time i) • (∑ j,m.primitive j • tab (m.stencil i j)),tab)

private theorem digestion_tree_step (m : NodalMesh r) (z c : E)
    (O : ℕ → E → ScoreProgram (Fin d) E) (i : ℕ) :
    digestionPredictorTree m z c O (i+1) = (digestionPredictorTree m z c O i).bind
      (fun rec => (paidDatum m c (zeroStartupOracle m c O) rec.1 i).map
        (predictorAdvance m z c i rec)) := by rfl

private theorem measurable_predictorAdvance (m : NodalMesh r) (i : ℕ)
    {z c : Ω → E} (hz : Measurable z) (hc : Measurable c) :
    Measurable (fun w : (Ω × Rec) × E => predictorAdvance m (z w.1.1) (c w.1.1) i w.1.2 w.2) := by
  have htab : Measurable (fun w : (Ω × Rec) × E => Function.update w.1.2.2 i w.2) := by
    apply Measurable.of_eval
    intro k
    by_cases hk : k = i
    · subst k
      simpa only [Function.update_self] using (measurable_snd : Measurable (Prod.snd : (Ω × Rec) × E → E))
    · simpa only [Function.update_of_ne hk,Function.comp_def] using
        (measurable_pi_apply k).comp measurable_fst.snd.snd
  have he (u : ℝ) : Measurable (fun w : (Ω × Rec) × E => euler (z w.1.1) (c w.1.1) u) := by
    unfold euler
    simpa only [Function.comp_def,Pi.smul_def,Pi.add_def] using
      (hz.comp measurable_fst.fst).add ((hc.comp measurable_fst.fst).const_smul (Real.exp u-1))
  unfold predictorAdvance
  dsimp only
  split
  · exact (he _).prodMk htab
  · simpa only [Function.comp_def,Pi.smul_def,Pi.add_def,Pi.sub_def] using
      (((he (m.time (i+1))).add (measurable_fst.snd.fst.sub (he (m.time i)))).add
        ((Finset.measurable_sum Finset.univ fun j _ =>
          ((measurable_pi_apply (m.stencil i j)).comp htab).const_smul (m.primitive j)).const_smul
          (m.time (i+1)-m.time i))).prodMk htab

/-- Finite causal iteration is jointly measurable on every arbitrary reply
history whenever its individual paid nodes have that property. -/
theorem digestionPredictorTree_family (m : NodalMesh r) (N : ℕ)
    {z c : Ω → E} {O : Ω → ℕ → E → ScoreProgram (Fin d) E}
    (hz : Measurable z) (hc : Measurable c)
    (hO : ∀ i, ProgramMeasurability.FamilyMeasurable (fun w : Ω × E => O w.1 i w.2) 0) :
    ProgramMeasurability.FamilyMeasurable
      (fun w => digestionPredictorTree m (z w) (c w) (O w) N) (0,0) := by
  induction N with
  | zero => exact ProgramMeasurability.done (0,0) (hz.prodMk measurable_const)
  | succ i ih =>
    simp_rw [digestion_tree_step]
    refine ProgramMeasurability.bind _ (fun w : Ω × Rec =>
      (paidDatum m (c w.1) (zeroStartupOracle m (c w.1) (O w.1)) w.2.1 i).map
        (predictorAdvance m (z w.1) (c w.1) i w.2)) (0,0) (0,0) ih ?_
    have hdatum : ProgramMeasurability.FamilyMeasurable
        (fun w : Ω × Rec => paidDatum m (c w.1) (zeroStartupOracle m (c w.1) (O w.1)) w.2.1 i) 0 := by
      by_cases hi : i = 0
      · simp only [paidDatum,hi,ite_true]
        exact ProgramMeasurability.done 0 measurable_const
      · simp only [paidDatum,hi,ite_false,zeroStartupOracle]
        by_cases hstart : i < m.startup
        · simp only [hstart,ite_true]
          apply ProgramMeasurability.done 0
          have hc' : Measurable (fun w : Ω × Rec => Real.exp (m.time i) • c w.1) :=
            by simpa only [Function.comp_def,Pi.smul_def] using
              (hc.comp measurable_fst).const_smul (Real.exp (m.time i))
          exact hc'.sub hc'
        · simp only [hstart,ite_false]
          have hnode : ProgramMeasurability.FamilyMeasurable
              (fun w : Ω × Rec => O w.1 i w.2.1) 0 :=
            (hO i).precomp (measurable_fst.prodMk measurable_snd.fst)
          have hupdate : Measurable (fun w : (Ω × Rec) × E =>
              w.2-Real.exp (m.time i) • c w.1.1) := by
            simpa only [Function.comp_def,Pi.sub_def,Pi.smul_def] using
              measurable_snd.sub ((hc.comp measurable_fst.fst).const_smul (Real.exp (m.time i)))
          exact ProgramMeasurability.map (fun w : Ω × Rec => O w.1 i w.2.1)
            (fun w : (Ω × Rec) × E => w.2-Real.exp (m.time i) • c w.1.1)
            0 0 hnode hupdate
    exact ProgramMeasurability.map _ _ 0 (0,0) hdatum (measurable_predictorAdvance m i hz hc)

/-- In particular, the manuscript's actual causal predictor with its frozen
Gaussian nodal tape has measurable arbitrary-reply observations. -/
theorem digestionGaussianPredictorTree_family (m : NodalMesh r) (N : ℕ)
    {s a : Ω → ℝ} {z c : Ω → E} {g : Ω → ℕ → E}
    (hs : Measurable s) (ha : Measurable a) (hz : Measurable z)
    (hc : Measurable c) (hg : Measurable g) :
    ProgramMeasurability.FamilyMeasurable (fun w =>
      digestionPredictorTree m (z w) (c w) (paidGaussianNode m (s w) (a w) (c w) (g w)) N) (0,0) := by
  apply digestionPredictorTree_family m N hz hc
  intro i
  exact paidGaussianNode_family m i (hs.comp measurable_fst) (ha.comp measurable_fst)
    (hc.comp measurable_fst) measurable_snd (hg.comp measurable_fst)

end SqrtDiffusion.CurrentMatching
