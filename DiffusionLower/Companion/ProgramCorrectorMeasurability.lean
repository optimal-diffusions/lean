import DiffusionLower.Companion.ProgramOneCoinMeasurability
import DiffusionLower.Companion.ProgramLeafMeasurability
import DiffusionLower.Companion.CachedLocalProgram

/-! # Actual stored-data corrector families on arbitrary raw prefixes

The generic nested-skeleton drift premise is discharged by the literal
one-instruction clipped drift. No field or desired execution law is an input.
-/
noncomputable section
open MeasureTheory
open scoped Classical
namespace DiffusionLower.Companion.ProgramMeasurability
open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.OneCoin OneCoinRecords
open SqrtDiffusion.Algorithm.Execution.CorrectorV3
universe u
variable {d J : ℕ} {Ω : Type u} [MeasurableSpace Ω]

theorem correctorDriftCore (hJ : 2 ≤ J) (s h eta R : ℝ)
    {z cache x : Ω → E d} {stored : Ω → CorrectorStored J (Fin d)} {sigma : Ω → ℝ}
    (hz : Measurable z) (hc : Measurable cache) (hx : Measurable x)
    (hp : Measurable stored) (hs : Measurable sigma) :
    FamilyMeasurable (fun a => CorrectorV3.driftCore hJ s h eta R
      (z a) (cache a) (stored a) (sigma a) (x a)) 0 := by
  have hq := measurable_scoreQuery
    (((measurable_correctorInverseClock eta).comp hs).const_add s)
    (CorrectorV3.measurable_queryPoint hJ s h eta hz hc hx hp hs)
  exact map _ _ 0 0 (normalizedAsk hq)
    (CorrectorV3.measurable_driftReply hJ s h eta R (hz.comp measurable_fst)
      (hc.comp measurable_fst) (hp.comp measurable_fst) (hs.comp measurable_fst) measurable_snd)

theorem correctorDrift (hJ : 2 ≤ J) (s h eta R : ℝ)
    {z cache x : Ω → E d} {stored : Ω → CorrectorStored J (Fin d)} {sigma : Ω → ℝ}
    (hz : Measurable z) (hc : Measurable cache) (hx : Measurable x)
    (hp : Measurable stored) (hs : Measurable sigma) :
    FamilyMeasurable (fun a => CorrectorV3.driftProgram hJ s h eta R
      (z a) (cache a) (stored a) (sigma a) (x a)) 0 := by
  have hguard : MeasurableSet {a | sigma a ∈ Set.Icc 0 (correctorClock eta h)} := hs measurableSet_Icc
  have hm := ite 0 hguard (correctorDriftCore hJ s h eta R hz hc hx hp hs)
    (done 0 (measurable_const : Measurable (fun _ : Ω => (0 : E d))))
  convert hm using 1
  funext a
  by_cases hg : sigma a ∈ Set.Icc 0 (correctorClock eta h) <;>
    simp only [CorrectorV3.driftProgram, Set.mem_ofPred_eq, hg, ite_true, ite_false]

theorem correctorExecution (M : ℕ) (hJ : 2 ≤ J) (s h eta R : ℝ)
    {z cache x : Ω → E d} {stored : Ω → CorrectorStored J (Fin d)} {t : Ω → ℝ}
    {q : Ω → Seed d M} (hz : Measurable z) (hc : Measurable cache)
    (hx : Measurable x) (hp : Measurable stored) (ht : Measurable t) (hq : Measurable q) :
    FamilyMeasurable (fun w => correctorExecute d M hJ s h eta R
      (z w) (cache w) (stored w) (t w) (x w) (q w)) (zeroExecution d) :=
  oneCoinExecute M
    (fun w => CorrectorV3.driftProgram hJ s h eta R (z w) (cache w) (stored w))
    (correctorDrift hJ s h eta R (hz.comp measurable_fst) (hc.comp measurable_fst)
      measurable_snd.snd (hp.comp measurable_fst) measurable_snd.fst) eta ht hx hq

theorem correctorSubdivision (M k : ℕ) (hJ : 2 ≤ J) (s h eta R delta : ℝ)
    {z cache x : Ω → E d} {stored : Ω → CorrectorStored J (Fin d)} {a : Ω → ℝ}
    {q : Ω → Fin k → Seed d M} (hz : Measurable z) (hc : Measurable cache)
    (hx : Measurable x) (hp : Measurable stored) (ha : Measurable a) (hq : Measurable q) :
    FamilyMeasurable (fun w => correctorSubdivisionOracle d M k hJ s h eta R
      (z w) (cache w) (stored w) delta (a w) (x w) (q w)) (zeroSubdivision d) := by
  exact oneCoinSubdivision M k
    (fun w => CorrectorV3.driftProgram hJ s h eta R (z w) (cache w) (stored w))
    (correctorDrift hJ s h eta R (hz.comp measurable_fst) (hc.comp measurable_fst)
      measurable_snd.snd (hp.comp measurable_fst) measurable_snd.fst) eta delta ha hx hq

theorem correctorEqual (M k : ℕ) (hJ : 2 ≤ J) (s h eta R H : ℝ)
    {z cache x : Ω → E d} {stored : Ω → CorrectorStored J (Fin d)}
    {q : Ω → Fin k → Seed d M} (hz : Measurable z) (hc : Measurable cache)
    (hx : Measurable x) (hp : Measurable stored) (hq : Measurable q) :
    FamilyMeasurable (fun w => correctorEqualSubdivision d M k hJ s h eta R
      (z w) (cache w) (stored w) H (x w) (q w)) (zeroSubdivision d) :=
  correctorSubdivision M k hJ s h eta R (H / (k : ℝ)) hz hc hx hp measurable_const hq

/-- All generic drift premises are discharged for the actual cached corrector,
including invalid coins, rejection fallbacks and zero subdivision counts. -/
theorem storedCorrector (M k : ℕ) (hJ : 2 ≤ J) (s h eta R : ℝ)
    {z cache : Ω → E d} {stored : Ω → CoarseStored J (Fin d)}
    {q : Ω → Fin k → Seed d M} (hz : Measurable z) (hc : Measurable cache)
    (hp : Measurable stored) (hq : Measurable q) :
    FamilyMeasurable (fun w => CachedLocalProgram.storedCorrectorProgram hJ s h eta R
      (z w) (cache w) (stored w) M k (q w)) 0 := by
  have hst : Measurable (fun w => (Sum.inr (stored w) : CorrectorStored J (Fin d))) :=
    measurable_inr.comp hp
  have hf := correctorEqual M k hJ s h eta R (correctorClock eta h)
    hz hc (measurable_const : Measurable (fun _ : Ω => (0 : E d))) hst hq
  have hm : Measurable (fun p : Ω × SubdivisionResult d =>
      retardedReturn hJ s h eta (z p.1) (cache p.1) (Sum.inr (stored p.1)) p.2.1) :=
    (measurable_correctorGuide hJ s h eta (hz.comp measurable_fst) (hc.comp measurable_fst)
      (hst.comp measurable_fst) measurable_const).add
      (measurable_snd.fst.const_smul (Real.exp (-eta * h)))
  exact map _ _ (zeroSubdivision d) 0 hf hm

end DiffusionLower.Companion.ProgramMeasurability
