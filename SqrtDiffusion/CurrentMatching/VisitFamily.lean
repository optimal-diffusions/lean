import SqrtDiffusion.CurrentMatching.CorrectorFamily
import SqrtDiffusion.Algorithm.DigestionRightMeasured

/-! Arbitrary-reply measurability of a complete current right-cell visit.
The corrector reads the actual paid nodal table returned by its predictor. -/
noncomputable section
open MeasureTheory Set
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Simulation
open SqrtDiffusion.Algorithm.Digestion
namespace SqrtDiffusion.CurrentMatching
open DiffusionLower.Companion
variable {d r n : ℕ} {Ω : Type} [MeasurableSpace Ω]
local notation "E" => EuclideanSpace ℝ (Fin d)
set_option maxHeartbeats 1000000

private theorem cachedGuideFields_measurable (m : NodalMesh r) (w : CellWeights m)
    (hw : ∀ j, Continuous (w.weight j)) (cells : ℕ) (η : ℝ)
    {z c : Ω → E} {tab : Ω → ℕ → E} (hz : Measurable z) (hc : Measurable c) (htab : Measurable tab) :
    Measurable (fun p : Ω × ℝ => computedGuideMean m w (z p.1) (c p.1)
      (cachedTableOracle m (c p.1) (tab p.1)) cells η p.2) ∧
    Measurable (fun p : Ω × ℝ => computedGuideForceRight m w (z p.1) (c p.1)
      (cachedTableOracle m (c p.1) (tab p.1)) cells η p.2) := by
  let O := fun l => cachedTableOracle m (c l) (tab l)
  have hO (k : ℕ) : Measurable (fun p : Ω × E => O p.1 k p.2) :=
    (((measurable_pi_apply k).comp htab).comp measurable_fst).add
      ((measurable_const (a:=Real.exp (m.time k))).smul (hc.comp measurable_fst))
  refine ⟨(measurable_computedGuideFields m z c O hz hc hO w hw cells η).1,?_⟩
  have hj := measurable_computedCellFields m z c O hz hc hO w hw
  have hLag : Measurable (fun p : Ω × ℝ => lag η p.2) := measurable_const.mul measurable_snd
  have hv := (measurable_rightGlue_label m.time
    (fun l => causalVelocity m w (z l) (c l) (O l)) (fun _ => 0)
    measurable_const (fun i => (hj i).2) cells).comp (measurable_fst.prodMk hLag)
  have hcache := hc.comp (measurable_fst : Measurable (Prod.fst : Ω × ℝ → Ω))
  have hExp : Measurable (fun p : Ω × ℝ => Real.exp p.2) := Real.measurable_exp.comp measurable_snd
  have hscale : Measurable (fun p : Ω × ℝ => scale η p.2) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_snd)
  exact ((measurable_const.mul hExp).smul hcache).add
    ((measurable_const.mul hscale.inv).smul (hv.sub ((Real.measurable_exp.comp hLag).smul hcache)))

/-- The actual clipped physical residual uses one normalized physical score
instruction; its guide force is evaluated from the same external data. -/
theorem physicalLearnedResidualProgram_family (η R : ℝ)
    {s : Ω → ℝ} {force : Ω → ℝ → E} (hs : Measurable s)
    (hf : Measurable (fun p : Ω × ℝ => force p.1 p.2)) :
    ProgramMeasurability.FamilyMeasurable (fun p : Ω × (ℝ × E) =>
      physicalLearnedResidualProgram (s p.1) η R (force p.1) p.2.1 p.2.2) 0 := by
  have hq : Measurable (fun p : Ω × (ℝ × E) =>
      (⟨s p.1+p.2.1,p.2.2⟩ : Oracle.ScoreEvaluation (ι:=Fin d))) :=
    measurable_scoreQuery ((hs.comp measurable_fst).add measurable_snd.fst) measurable_snd.snd
  exact ProgramMeasurability.map _ _ 0 0 (ProgramMeasurability.normalizedAsk hq)
    (measurable_radialClip measurable_const
      ((measurable_snd.const_smul (1+η)).sub
        (hf.comp (measurable_fst.fst.prodMk measurable_fst.snd.fst))))

private def correctorAfterTable (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s : ℝ) (z c : E) (tab : ℕ → E) (η R h : ℝ) (hh : 0 ≤ h) (tape : OneCoin.Seed d n) :
    ScoreProgram (Fin d) E :=
  let O := cachedTableOracle m c tab
  let force := computedGuideForceRight m w z c O cells η
  let mean := computedGuideMean m w z c O cells η
  let gamma := fun u => mean (projIcc 0 h hh u)
  (PhysicalTime.executeOracle d n (physicalLearnedResidualProgram s η R force) η η h gamma tape).map
    (fun out => out.2.1)

private theorem correctorAfterTable_family (m : NodalMesh r) (w : CellWeights m)
    (hw : ∀ j, Continuous (w.weight j)) (cells : ℕ) (η R h : ℝ) (hh : 0 ≤ h)
    {s : Ω → ℝ} {z c : Ω → E} {tab : Ω → ℕ → E} {tape : Ω → OneCoin.Seed d n}
    (hs : Measurable s) (hz : Measurable z) (hc : Measurable c) (htab : Measurable tab) (htape : Measurable tape) :
    ProgramMeasurability.FamilyMeasurable (fun l =>
      correctorAfterTable m w cells (s l) (z l) (c l) (tab l) η R h hh (tape l)) 0 := by
  have hg := cachedGuideFields_measurable m w hw cells η hz hc htab
  let force := fun l => computedGuideForceRight m w (z l) (c l) (cachedTableOracle m (c l) (tab l)) cells η
  let gamma := fun l u => computedGuideMean m w (z l) (c l) (cachedTableOracle m (c l) (tab l)) cells η (projIcc 0 h hh u)
  have hproj : Measurable (fun u : ℝ => ((projIcc 0 h hh u) : ℝ)) :=
    continuous_subtype_val.measurable.comp (continuous_projIcc (a:=0) (b:=h) (h:=hh)).measurable
  have hpair : Measurable (fun p : Ω × ℝ => (p.1,((projIcc 0 h hh p.2) : ℝ))) :=
    measurable_fst.prodMk (hproj.comp measurable_snd)
  have hrawGamma := hg.1.comp hpair
  have hgamma : Measurable (fun p : Ω × ℝ => gamma p.1 p.2) := by
    simpa only [gamma,Function.comp_def] using hrawGamma
  have hd : ProgramMeasurability.FamilyMeasurable (fun p : Ω × (ℝ × E) =>
      physicalLearnedResidualProgram (s p.1) η R (force p.1) p.2.1 p.2.2) 0 :=
    physicalLearnedResidualProgram_family η R hs hg.2
  have hp : ProgramMeasurability.FamilyMeasurable (fun l =>
      PhysicalTime.executeOracle d n (physicalLearnedResidualProgram (s l) η R (force l))
        η η h (gamma l) (tape l)) (OneCoinRecords.zeroExecution d) :=
    physicalExecute_family n (fun l => physicalLearnedResidualProgram (s l) η R (force l)) hd η η gamma hgamma
      (t:=fun _ => h) measurable_const htape
  have hmap := ProgramMeasurability.map
    (fun l => PhysicalTime.executeOracle d n (physicalLearnedResidualProgram (s l) η R (force l))
      η η h (gamma l) (tape l))
    (fun out : Ω × (Bool × OneCoin.Record d) => out.2.2.1)
    (OneCoinRecords.zeroExecution d) (0:E) hp measurable_snd.snd.fst
  simpa only [correctorAfterTable,force,gamma] using hmap


/-- A complete source right-cell visit, on every arbitrary reply history.
Its corrector consumes the literal table returned by the paid predictor. -/
theorem visitAfterCacheRight_family (m : NodalMesh r) (w : CellWeights m)
    (hw : ∀ j, Continuous (w.weight j)) (cells : ℕ) (η R h : ℝ) (hh : 0 ≤ h)
    {s a : Ω → ℝ} {z c : Ω → E} {noise : Ω → ℕ → E} {tape : Ω → OneCoin.Seed d n}
    (hs : Measurable s) (ha : Measurable a) (hz : Measurable z) (hc : Measurable c)
    (hnoise : Measurable noise) (htape : Measurable tape) :
    ProgramMeasurability.FamilyMeasurable (fun l =>
      visitAfterCacheRight m w cells (s l) (a l) (z l) (c l) (noise l) η R h hh (tape l)) 0 := by
  have hp := digestionGaussianPredictorTree_family m cells hs ha hz hc hnoise
  have hn := correctorAfterTable_family m w hw cells η R h hh
    (hs.comp measurable_fst) (hz.comp measurable_fst) (hc.comp measurable_fst)
    (measurable_snd.snd : Measurable (fun p : Ω × (E × (ℕ → E)) => p.2.2))
    (htape.comp measurable_fst)
  simpa only [visitAfterCacheRight,correctorAfterTable,Function.comp_def] using
    ProgramMeasurability.bind _ _ (0,0) 0 hp hn

end SqrtDiffusion.CurrentMatching
