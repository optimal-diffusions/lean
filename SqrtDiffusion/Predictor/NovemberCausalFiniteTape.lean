import Mathlib.MeasureTheory.Constructions.Pi
import SqrtDiffusion.Predictor.NovemberCausalFirstFailure
import SqrtDiffusion.Predictor.NovemberCausalQueries

/-! Chronological projections of the actual finite product random tape.
The cylinder preceding a query restricts its history law but not the
fresh independent coordinate. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {X Noise : Type*} [MeasurableSpace X] [MeasurableSpace Noise]

def tapePrefix {i N : ℕ} (h : i ≤ N) (g : Fin N → Noise) : Fin i → Noise :=
  fun j => g (j.castLE h)

def tapeNode {N : ℕ} (i : Fin N) (p : X × (Fin N → Noise)) :
    (X × (Fin i.val → Noise)) × Noise :=
  ((p.1, tapePrefix i.isLt.le p.2), p.2 i)

theorem measurePreserving_tapePrefix (γ : Measure Noise) [IsProbabilityMeasure γ]
    {i N : ℕ} (h : i ≤ N) :
    MeasurePreserving (tapePrefix h)
      (Measure.pi fun _ : Fin N => γ) (Measure.pi fun _ : Fin i => γ) := by
  induction N with
  | zero =>
    have : i = 0 := Nat.eq_zero_of_le_zero h
    subst i
    exact MeasurePreserving.id _
  | succ N ih =>
    by_cases hc : i ≤ N
    · have hs :
          MeasurePreserving (tapePrefix (Nat.le_succ N))
            (Measure.pi fun _ : Fin (N+1) => γ) (Measure.pi fun _ : Fin N => γ) := by
        have he := measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) => γ) (Fin.last N)
        convert (measurePreserving_snd (μ := γ)).comp he using 1
        funext g j
        simp only [tapePrefix, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply]
        change g (j.castLE (Nat.le_succ N)) = g ((Fin.last N).succAbove j)
        rw [Fin.succAbove_last]
        rfl

      exact (ih hc).comp hs
    · have : i = N + 1 := by omega
      subst i
      exact MeasurePreserving.id _

theorem measurePreserving_tapeNode (μ : Measure X) [IsFiniteMeasure μ]
    (γ : Measure Noise) [IsProbabilityMeasure γ] {N : ℕ} (i : Fin N) :
    MeasurePreserving (tapeNode i)
      (μ.prod (Measure.pi fun _ : Fin N => γ))
      ((μ.prod (Measure.pi fun _ : Fin i.val => γ)).prod γ) := by
  have hc := measurePreserving_tapePrefix γ i.isLt
  have hswap := Measure.measurePreserving_swap
    (μ := γ) (ν := Measure.pi fun _ : Fin i.val => γ)
  have he := measurePreserving_piFinSuccAbove
    (fun _ : Fin (i.val+1) => γ) (Fin.last i.val)
  have hsplit := hswap.comp (he.comp hc)
  have hprod := (MeasurePreserving.id μ).prod hsplit
  have hassoc : MeasurePreserving (MeasurableEquiv.prodAssoc
      (α := X) (β := Fin i.val → Noise) (γ := Noise)).symm
      (μ.prod ((Measure.pi fun _ : Fin i.val => γ).prod γ))
      ((μ.prod (Measure.pi fun _ : Fin i.val => γ)).prod γ) :=
    MeasurePreserving.symm _ ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  convert hassoc.comp hprod using 1
  funext p
  have hi : (Fin.last i.val).castLE i.isLt = i := Fin.ext rfl
  ext
  · rfl
  · rename_i j
    change p.2 (j.castLE i.isLt.le) = p.2 (((Fin.last i.val).succAbove j).castLE i.isLt)
    rw [Fin.succAbove_last]
    rfl
  · change p.2 i = p.2 ((Fin.last i.val).castLE i.isLt)
    rw [hi]

theorem tapeNode_map_restrict (μ : Measure X) [IsFiniteMeasure μ]
    (γ : Measure Noise) [IsProbabilityMeasure γ] {N : ℕ} (i : Fin N)
    (pre : Set (X × (Fin i.val → Noise))) (hpre : MeasurableSet pre) :
    ((μ.prod (Measure.pi fun _ : Fin N => γ)).restrict
      ((Prod.fst ∘ tapeNode i) ⁻¹' pre)).map (tapeNode i) =
        ((μ.prod (Measure.pi fun _ : Fin i.val => γ)).restrict pre).prod γ := by
  have h := measurePreserving_tapeNode μ γ i
  rw [Set.preimage_comp, ← Measure.restrict_map h.measurable (measurable_fst hpre), h.map_eq,
    Measure.restrict_prod_eq_prod_univ]
  congr 1
  ext p
  simp

/-- A local event evaluated at the current query, after reading its draw. -/
def tapeFailure {N : ℕ}
    (bad : ∀ j : Fin N, Set ((X × (Fin j.val → Noise)) × Noise))
    (j : ℕ) : Set (X × (Fin N → Noise)) :=
  if hj : j < N then tapeNode (⟨j,hj⟩ : Fin N) ⁻¹' bad ⟨j,hj⟩ else ∅

/-- The source prefix event as a set of shortened histories: only the starting
cache test and calls with indices strictly smaller than the current one. -/
def tapePreceding {N : ℕ} (start : Set X)
    (bad : ∀ j : Fin N, Set ((X × (Fin j.val → Noise)) × Noise))
    (i : Fin N) : Set (X × (Fin i.val → Noise)) :=
  (Prod.fst ⁻¹' start) ∩ ⋂ j : Fin i.val,
    (tapeNode j ⁻¹' bad (j.castLE i.isLt.le))ᶜ

theorem measurableSet_tapePreceding (μ : Measure X) [IsFiniteMeasure μ]
    (γ : Measure Noise) [IsProbabilityMeasure γ]
    {N : ℕ} {start : Set X} (hstart : MeasurableSet start)
    {bad : ∀ j : Fin N, Set ((X × (Fin j.val → Noise)) × Noise)}
    (hbad : ∀ j, MeasurableSet (bad j)) (i : Fin N) :
    MeasurableSet (tapePreceding start bad i) :=
  (measurable_fst hstart).inter (MeasurableSet.iInter fun j =>
    ((measurePreserving_tapeNode μ γ j).measurable (hbad (j.castLE i.isLt.le))).compl)

omit [MeasurableSpace X] [MeasurableSpace Noise] in
theorem tapeNode_prefix {N : ℕ} (i : Fin N) (j : Fin i.val)
    (p : X × (Fin N → Noise)) :
    tapeNode j (tapeNode i p).1 = tapeNode (j.castLE i.isLt.le) p := rfl

omit [MeasurableSpace X] [MeasurableSpace Noise] in
theorem tapePreceding_pullback {N : ℕ} (start : Set X)
    (bad : ∀ j : Fin N, Set ((X × (Fin j.val → Noise)) × Noise)) (i : Fin N) :
    (Prod.fst ∘ tapeNode i) ⁻¹' tapePreceding start bad i =
      precedingSuccess (Prod.fst ⁻¹' start) (tapeFailure bad) i.val := by
  ext p
  change p.1 ∈ start ∧ _ ↔ p.1 ∈ start ∧ _
  simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_preimage, Function.comp_apply, tapeNode_prefix]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun j hj => ?_⟩
    have hjN : j < N := hj.trans i.isLt
    simpa [tapeFailure, hjN] using h ⟨j,hj⟩
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun j => ?_⟩
    have hj : j.castLE i.isLt.le = (⟨j.val, j.isLt.trans i.isLt⟩ : Fin N) := Fin.ext rfl
    apply (congrArg (fun k : Fin N => tapeNode k p ∉ bad k) hj).mpr
    simpa [tapeFailure, j.isLt.trans i.isLt] using h j.val j.isLt

/-- The measure of the first bad query is exactly the measure of its local bad
set under the unnormalized shortened history, multiplied by fresh noise. -/
theorem tapeFirstFailure_eq (μ : Measure X) [IsFiniteMeasure μ]
    (γ : Measure Noise) [IsProbabilityMeasure γ]
    {N : ℕ} {start : Set X} (hstart : MeasurableSet start)
    {bad : ∀ j : Fin N, Set ((X × (Fin j.val → Noise)) × Noise)}
    (hbad : ∀ j, MeasurableSet (bad j)) (i : Fin N) :
    (μ.prod (Measure.pi fun _ : Fin N => γ))
      (firstFailureAt (Prod.fst ⁻¹' start) (tapeFailure bad) i.val) =
        (((μ.prod (Measure.pi fun _ : Fin i.val => γ)).restrict
          (tapePreceding start bad i)).prod γ) (bad i) := by
  rw [← tapeNode_map_restrict μ γ i _ (measurableSet_tapePreceding μ γ hstart hbad i),
    Measure.map_apply (measurePreserving_tapeNode μ γ i).measurable (hbad i),
    Measure.restrict_apply ((measurePreserving_tapeNode μ γ i).measurable (hbad i)),
    tapePreceding_pullback, firstFailureAt, inter_comm]
  simp [tapeFailure, i.isLt]

/-- If each local bad event has a bound while earlier checks pass, the same
budgets sum under the original full independent tape law. -/
theorem measure_tape_failure_le (μ : Measure X) [IsFiniteMeasure μ]
    (γ : Measure Noise) [IsProbabilityMeasure γ]
    {N : ℕ} {start : Set X} (hstart : MeasurableSet start)
    {bad : ∀ j : Fin N, Set ((X × (Fin j.val → Noise)) × Noise)}
    (hbad : ∀ j, MeasurableSet (bad j)) (budget : Fin N → ℝ≥0∞)
    (hbudget : ∀ i : Fin N,
      (((μ.prod (Measure.pi fun _ : Fin i.val => γ)).restrict
        (tapePreceding start bad i)).prod γ) (bad i) ≤ budget i) :
    (μ.prod (Measure.pi fun _ : Fin N => γ))
      (Prod.fst ⁻¹' start ∩ ⋃ i : Fin N, tapeFailure bad i.val) ≤ ∑ i, budget i := by
  apply measure_failure_le_of_first _ _ _ N budget
  intro i
  rw [tapeFirstFailure_eq μ γ hstart hbad i]
  exact hbudget i

/-- A deterministic reference from the initial state retains its original law
under unrestricted tape projection, and can only lose mass under a gate. -/
theorem tape_nominal_map_le (μ : Measure X) [IsFiniteMeasure μ]
    (γ : Measure Noise) [IsProbabilityMeasure γ] {i : ℕ}
    {Y : Type*} [MeasurableSpace Y] (ref : X → Y) (href : Measurable ref)
    (gate : Set (X × (Fin i → Noise))) :
    ((μ.prod (Measure.pi fun _ : Fin i => γ)).restrict gate).map (ref ∘ Prod.fst)
      ≤ μ.map ref := by
  have h := Measure.map_mono (μ := (μ.prod (Measure.pi fun _ : Fin i => γ)).restrict gate)
    Measure.restrict_le_self (href.comp measurable_fst)
  refine h.trans_eq ?_
  rw [← Measure.map_map href measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

section Positions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r : ℕ}

/-- Index zero is the cache, not a paid query. Tape coordinate j is used
at physical node j+1. The default is never read by the paid recurrence. -/
def finiteNodalValue (mesh : NodalMesh r) (s a : ℝ) (cache : E)
    (query : ℝ → E → E) {N : ℕ} (g : Fin N → E) (k : ℕ) (x : E) : E :=
  match k with
  | 0 => 0
  | j+1 => if hj : j < N then
      (nodeQueryScale a)⁻¹ •
        query (nodeQueryTime s (mesh.time (j+1)) a)
          (nodeQueryPoint (mesh.time (j+1)) a x cache (g ⟨j,hj⟩))
    else 0

/-- Evaluation at the next query depends only on the successful-history
coordinates. No default outside the projected tape can affect this position. -/
theorem finiteNodalPosition_prefix (mesh : NodalMesh r) (s a : ℝ) (z cache : E)
    (query : ℝ → E → E) {N i : ℕ} (hi : i ≤ N) (g : Fin N → E) :
    position mesh z cache (finiteNodalValue mesh s a cache query g) (i+1) =
      position mesh z cache (finiteNodalValue mesh s a cache query (tapePrefix hi g)) (i+1) := by
  apply position_prefix_congr
  intro k hk x
  cases k with
  | zero => rfl
  | succ j =>
    have hji : j < i := by omega
    have hjN : j < N := hji.trans_le hi
    simp [finiteNodalValue, hji, hjN, tapePrefix]

/-- The tape implementation calculates the same value as the literal Gaussian
oracle when the random draw is fixed to its coordinate. -/
theorem finiteNodalValue_eq_gaussian (mesh : NodalMesh r) (s a : ℝ) (cache : E)
    (query : ℝ → E → E) {N : ℕ} (g : Fin N → E) (i : Fin N) (x : E) :
    finiteNodalValue mesh s a cache query g (i.val+1) x =
      gaussianNodalOracle (M := Id) mesh s a cache
        (fun k => if hk : k - 1 < N then g ⟨k-1,hk⟩ else 0)
        (fun u y => query u y) (i.val+1) x := by
  simp [finiteNodalValue, gaussianNodalOracle, i.isLt]
  rfl

end Positions

end SqrtDiffusion.Predictor.NovemberCausal
