import SqrtDiffusion.Algorithm.NovemberPaidGaussianSelector
import SqrtDiffusion.Corrector.NovemberPaidTableGuide

/-!
# Score instructions specific to `digestion.pdf`

The old November schedule is unchanged. This module implements the fixed
selector precision of (6.1), the two branches of the visit cap (I.1), and the
unqueried zero Euler-startup data of Algorithm 4.1. All query lemmas are on the
raw score trees, before specifying any law of the supplied random tapes.
-/

noncomputable section
open scoped BigOperators

open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Corrector.November

namespace SqrtDiffusion.Algorithm.Digestion

universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Section 6.2: the absolute probe precision is independent of the site's
largest admissible step. -/
def selectorPrecision (σ ell D : ℝ) : ℝ := σ / (ell * D)

def fixedSelectAt {N J i q : ℕ} (hi : i < N) (hf a σ s : ℝ)
    (oracle : ℝ × E → E) (z : E) (g : Fin q → E) : Level J :=
  if capacity J i hi = 0 then 0 else
    ⟨chooseLevel J i hi hf σ (estimate oracle s a z g),
      Nat.lt_succ_of_le (chooseLevel_valid hi hf σ _).1.1⟩

/-- One raw anchor score, then a fixed-precision probe bank unless the finest
step is the only admissible one. The same anchor is returned to the predictor. -/
def fixedPaidSelectorAt {N J i q : ℕ} (hi : i < N) (hf a σ s : ℝ)
    (z : E) (g : Fin q → E) : ScoreProgram ι (Level J × E) :=
  (normalizedAsk ⟨s,z⟩).bind fun cache =>
    if capacity J i hi = 0 then .done (0,cache) else
      (paidProbeSum s a z cache (List.ofFn g)).map fun ss =>
        let F := Real.sqrt (ss / ((q : ℝ)*a))
        (⟨chooseLevel J i hi hf σ F,
          Nat.lt_succ_of_le (chooseLevel_valid hi hf σ F).1.1⟩,cache)

theorem fixedPaidSelectorAt_run {N J i q : ℕ} (hi : i < N) (hf a σ s : ℝ)
    (z : E) (g : Fin q → E) (score : ℝ → E → E) :
    (run score (fixedPaidSelectorAt (J:=J) hi hf a σ s z g)).1 =
      (fixedSelectAt (J:=J) hi hf a σ s
          (Function.uncurry (Oracle.normalizedField score)) z g,
        Oracle.normalizedField score s z) := by
  rw [fixedPaidSelectorAt,run_bind,run_normalizedAsk]
  by_cases h : capacity J i hi = 0
  · simp [h,fixedSelectAt,ScoreProgram.run,Oracle.ScoreEvaluation.evaluate_eq]
  · simp [h,fixedSelectAt,estimate,run_map,paidProbeSum_run,
      Oracle.ScoreEvaluation.evaluate_eq,List.map_ofFn,List.sum_ofFn]

theorem fixedPaidSelectorAt_exactCalls {N J i q : ℕ} (hi : i < N) (hf a σ s : ℝ)
    (z : E) (g : Fin q → E) :
    ExactCalls (if capacity J i hi = 0 then 1 else 1+q)
      (fixedPaidSelectorAt (J:=J) hi hf a σ s z g) := by
  by_cases h : capacity J i hi = 0
  · simp only [ite_eq_left h, fixedPaidSelectorAt]
    simpa using (normalizedAsk_exactCalls (ι:=ι) ⟨s,z⟩).bind
      (fun c => ScoreProgram.done ((0 : Level J),c)) (fun c => ExactCalls.done ((0 : Level J),c))
  · simp only [h, fixedPaidSelectorAt]
    apply ExactCalls.bind (normalizedAsk_exactCalls _)
    intro cache
    apply ExactCalls.map
    simpa using paidProbeSum_exact s a z cache (List.ofFn g)

theorem fixedSelectAt_admissible {N J q : ℕ}
    {i : SqrtDiffusion.NovemberGridPadding.Site N} (hi : i.val < N)
    (hf a σ s : ℝ) (oracle : ℝ × E → E) (z : E) (g : Fin q → E) :
    SqrtDiffusion.NovemberGridPadding.admissible i
      (fixedSelectAt (J:=J) hi hf a σ s oracle z g) := by
  unfold fixedSelectAt
  split
  · exact (allowed_zero (J:=J) hi).2
  · exact (chooseLevel_valid hi hf σ _).1.2

/-- Appendix I.1 uses its long-window cap only when both tests hold.
The other branch is exactly the number of fine grid cells. -/
def visitCap (CK CO T hc ell D σ ds : ℝ) (Jgrid Ngrid : ℕ) : ℕ := by
  classical
  exact if 1 ≤ T ∧ 8*T^2 ≤ ds then
    ⌈CK * (T / hc + (Jgrid : ℝ) + 5*CO*ell*Real.sqrt D/σ)⌉₊ else Ngrid

theorem visitCap_long (CK CO T hc ell D σ ds : ℝ) (Jgrid Ngrid : ℕ)
    (hT : 1 ≤ T) (hds : 8*T^2 ≤ ds) :
    visitCap CK CO T hc ell D σ ds Jgrid Ngrid =
      ⌈CK * (T / hc + (Jgrid : ℝ) + 5*CO*ell*Real.sqrt D/σ)⌉₊ := by
  simp [visitCap,hT,hds]

theorem visitCap_fine (CK CO T hc ell D σ ds : ℝ) (Jgrid Ngrid : ℕ)
    (hwrong : ¬ (1 ≤ T ∧ 8*T^2 ≤ ds)) :
    visitCap CK CO T hc ell D σ ds Jgrid Ngrid = Ngrid := by
  simp [visitCap,hwrong]

theorem fineCap_eq_timeDivFineLength {T hf : ℝ} {Ngrid : ℕ}
    (hT : 0 < T) (hN : 0 < Ngrid) (hhf : hf = T/(Ngrid : ℝ)) :
    (Ngrid : ℝ) = T/hf := by
  have hn : (Ngrid : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  rw [hhf]
  field_simp [ne_of_gt hT,hn]

variable {d r : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

-- Match the monad used inside the older paidPredictorTree. Its original
-- instance is local to that module, so the raw recurrence needs this view.
local instance : Monad (ScoreProgram (Fin d)) where
  pure := ScoreProgram.done
  bind := ScoreProgram.bind
  map := ScoreProgram.map

/-- Return the known anchor extrapolation at Euler-startup nodes without a
score instruction. The old recurrence subtracts this value, storing zero.
The old recurrence also sets its zeroth datum to zero by definition. -/
def zeroStartupOracle (m : NodalMesh r) (c : X)
    (O : ℕ → X → ScoreProgram (Fin d) X) (i : ℕ) (x : X) :
    ScoreProgram (Fin d) X :=
  if i < m.startup then .done (Real.exp (m.time i) • c) else O i x

theorem zeroStartupOracle_eq_done (m : NodalMesh r) (c : X)
    (O : ℕ → X → ScoreProgram (Fin d) X) (i : ℕ) (x : X) (hi : i < m.startup) :
    zeroStartupOracle m c O i x = .done (Real.exp (m.time i) • c) := by
  simp [zeroStartupOracle,hi]

theorem zeroStartupOracle_eq_real (m : NodalMesh r) (c : X)
    (O : ℕ → X → ScoreProgram (Fin d) X) (i : ℕ) (x : X) (hi : m.startup ≤ i) :
    zeroStartupOracle m c O i x = O i x := by
  simp [zeroStartupOracle,not_lt.mpr hi]

def digestionPredictorTree (m : NodalMesh r) (z c : X)
    (O : ℕ → X → ScoreProgram (Fin d) X) (N : ℕ) :
    ScoreProgram (Fin d) (X × (ℕ → X)) :=
  paidPredictorTree m z c (zeroStartupOracle m c O) N

/-- The score-free update, reproduced at the boundary of the original private
`tableAdvance`; the next lemma checks definitional equality. -/
private def advance (m : NodalMesh r) (z c : X) (i : ℕ) (rec : X × (ℕ → X)) (a : X) :
    X × (ℕ → X) :=
  let tab := Function.update rec.2 i a
  let e := euler z c (m.time (i+1))
  (if i < m.startup then e else e+(rec.1-euler z c (m.time i))+
    (m.time (i+1)-m.time i) • (∑ j,m.primitive j • tab (m.stencil i j)),tab)

private theorem digestion_tree_step (m : NodalMesh r) (z c : X)
    (O : ℕ → X → ScoreProgram (Fin d) X) (i : ℕ) :
    digestionPredictorTree m z c O (i+1) = (digestionPredictorTree m z c O i).bind
      (fun rec => (paidDatum m c (zeroStartupOracle m c O) rec.1 i).map
        (advance m z c i rec)) := by
  rfl

theorem digestionPredictorTree_exactCalls (m : NodalMesh r) (z c : X)
    (O : ℕ → X → ScoreProgram (Fin d) X) (hO : ∀ i x, ExactCalls 1 (O i x))
    (N : ℕ) :
    ExactCalls (N - max 1 m.startup) (digestionPredictorTree m z c O N) := by
  induction N with
  | zero =>
    simp only [Nat.zero_sub]
    exact ExactCalls.done _
  | succ i ih =>
    rw [digestion_tree_step]
    by_cases hi : i < max 1 m.startup
    · have hc : i+1-max 1 m.startup = (i-max 1 m.startup)+0 := by omega
      rw [hc]
      apply ih.bind
      intro rec
      apply ExactCalls.map
      by_cases h0 : i = 0
      · simp only [paidDatum,h0,ite_true]
        exact ExactCalls.done _
      · have hstart : i < m.startup := by omega
        simp only [paidDatum,h0,ite_false,zeroStartupOracle,hstart,ite_true]
        exact (ExactCalls.done _).map _
    · have hc : i+1-max 1 m.startup = (i-max 1 m.startup)+1 := by omega
      have h0 : i ≠ 0 := by omega
      have hstart : ¬ i < m.startup := by omega
      rw [hc]
      apply ih.bind
      intro rec
      apply ExactCalls.map
      simp only [paidDatum,h0,ite_false,zeroStartupOracle,hstart]
      exact (hO i rec.1).map _

/-- An execution using only Euler-startup cells is a genuine computation
with no raw query, even if the supplied later-node oracle is arbitrary. -/
theorem digestionPredictorTree_startup_noCalls (m : NodalMesh r) (z c : X)
    (O : ℕ → X → ScoreProgram (Fin d) X) {N : ℕ} (hN : N ≤ m.startup) :
    ExactCalls 0 (digestionPredictorTree m z c O N) := by
  induction N with
  | zero => exact ExactCalls.done _
  | succ i ih =>
    rw [digestion_tree_step]
    have hstart : i < m.startup := lt_of_lt_of_le (Nat.lt_succ_self i) hN
    have hrec := ih hstart.le
    have h := hrec.bind
      (fun rec => (paidDatum m c (zeroStartupOracle m c O) rec.1 i).map
        (advance m z c i rec))
      (fun rec => by
        apply ExactCalls.map
        by_cases h0 : i = 0
        · simp only [paidDatum,h0,ite_true]
          exact ExactCalls.done _
        · simp only [paidDatum,h0,ite_false,zeroStartupOracle_eq_done m c O i rec.1 hstart]
          exact (ExactCalls.done _).map _)
    exact h

/-- In the actual returned table, every recorded index before the startup
boundary is zero for every score field (not merely for accurate scores). -/
theorem digestionPredictorTree_startup_zero (m : NodalMesh r) (z c : X)
    (O : ℕ → X → ScoreProgram (Fin d) X) (score : ℝ → X → X)
    {N i : ℕ} (hi : i < N) (hs : i < m.startup) :
    (run score (digestionPredictorTree m z c O N)).1.2 i = 0 := by
  have H := (paidPredictorTree_represents_history m z c (zeroStartupOracle m c O) score N).2 i hi
  change (run score (digestionPredictorTree m z c O N)).1.2 i = _ at H
  rw [H]
  by_cases h0 : i = 0
  · simp [datum,h0]
  · simp [datum,h0,zeroStartupOracle,hs,ScoreProgram.run]

end SqrtDiffusion.Algorithm.Digestion
