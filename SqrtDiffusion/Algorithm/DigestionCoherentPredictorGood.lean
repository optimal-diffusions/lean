import SqrtDiffusion.Algorithm.DigestionActualPredictorBudget
import SqrtDiffusion.Algorithm.DigestionMaskedGuideIdentity

/-! Analytic good rows must constrain the stored anchor itself, rather
than just a recomputation inside the tests. The native recorder already
satisfies this exact equality, so the strengthened gate costs zero. -/
noncomputable section
open MeasureTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Corrector.November
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion

variable {d N J : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def ProgramConfig.predictorCoherentGood (c : ProgramConfig) (hm : 0 < c.m)
    (hr : 2*c.r^2 ≤ c.m) (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (cacheCut locCut : Site N → Level J → ℝ)
    (scoreCut : Site N → Level J → ℝ≥0∞) (s : Site N) (j : Level J) :
    Set (V × RetainedVisitData d) :=
  {v | v.2.1 = Oracle.normalizedField score (uniformClock c.a c.b s) v.1} ∩
    c.predictorActualGood hm hr prior score cacheCut locCut scoreCut s j

theorem ProgramConfig.predictorCoherentGood_measurable (c : ProgramConfig) (hm : 0 < c.m)
    (hr : 2*c.r^2 ≤ c.m) (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (cacheCut locCut : Site N → Level J → ℝ) (scoreCut : Site N → Level J → ℝ≥0∞)
    (s : Site N) (j : Level J) :
    MeasurableSet (c.predictorCoherentGood hm hr prior score cacheCut locCut scoreCut s j) := by
  have ha : Measurable (fun v : V × RetainedVisitData d =>
      Oracle.normalizedField score (uniformClock c.a c.b s) v.1) :=
    (Oracle.measurable_normalizedField hs).comp (measurable_const.prodMk measurable_fst)
  exact (measurableSet_eq_fun measurable_snd.fst ha).inter
    (c.predictorActualGood_measurable hm hr prior score hs _ _ _ s j)

theorem ProgramConfig.predictorBad_nativeRecorder_coherent_eq (c : ProgramConfig)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V)
    (cacheCut locCut : Site N → Level J → ℝ) (scoreCut : Site N → Level J → ℝ≥0∞)
    (s : Site N) (j : Level J) :
    predictorBad (c.nativeRecorder score)
      (c.predictorCoherentGood hm hr prior score cacheCut locCut scoreCut) s j =
    predictorBad (c.nativeRecorder score)
      (c.predictorActualGood hm hr prior score cacheCut locCut scoreCut) s j := by
  ext w
  simp only [predictorBad,Set.mem_ofPred_eq,ProgramConfig.predictorCoherentGood, Set.mem_inter_iff,
    ProgramConfig.nativeRecorder,true_and]

/-- Every coherent label, not just almost every actual seed, is now a
legitimate proof input for the exact finite-guide identity. -/
theorem ProgramConfig.coherentGuide_is_actual_finite (c : ProgramConfig)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V)
    (cacheCut locCut : Site N → Level J → ℝ) (scoreCut : Site N → Level J → ℝ≥0∞)
    (s : Site N) (j : Level J) (l : VisitLabels d)
    (hl : l ∈ c.predictorCoherentGood hm hr prior score cacheCut locCut scoreCut s j) :
    let x := c.readyAt (d:=d) hm hr (s,j)
    let data := c.predictorData hm hr score (s,j)
    let O := maskedFiniteNodal data.mesh data.time data.tilt
      (data.cache l.1) data.learned
      (cropLeft (SqrtDiffusion.Predictor.NovemberCausal.fullHorizonPaidCount c.m c.Jp) l.2.2)
    SqrtDiffusion.Corrector.November.computedGuideMean x.mesh x.weights (x.z l) (x.cache l)
      (x.node score l) x.cells c.eta =
      SqrtDiffusion.Corrector.November.computedGuideMean x.mesh x.weights (x.z l) (x.cache l)
        O x.cells c.eta ∧
    x.force score c.eta l =
      SqrtDiffusion.Corrector.November.computedGuideForce x.mesh x.weights (x.z l) (x.cache l) O x.cells c.eta := by
  dsimp only
  rcases l with ⟨z,cached,w⟩
  have h : cached = (c.predictorData hm hr score (s,j)).cache z := hl.1
  subst cached
  exact c.readyAt_guide_is_actual_finite hm hr score (s,j) z w

private theorem glue_physicalCells_congr {r : ℕ} (m : NodalMesh r)
    (w : CellWeights m) (z cache : V) (O O' : ℕ → V → V) {n : ℕ}
    (h : ∀ k < n, ∀ x, O k x = O' k x) :
    glue m.time (causalPoint m w z cache O) z n =
      glue m.time (causalPoint m w z cache O') z n ∧
    glue m.time (causalVelocity m w z cache O) 0 n =
      glue m.time (causalVelocity m w z cache O') 0 n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hp,hv⟩ := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have hhist := history_prefix_congr m z cache n (fun k hk => h k (by omega))
    have hpoint : position m z cache O n = position m z cache O' n := by
      exact congrFun hhist n
    have hdatum (j : Fin (r+1)) :
        datum m cache O (history m z cache O n) (m.stencil n j) =
        datum m cache O' (history m z cache O' n) (m.stencil n j) := by
      rw [hhist]
      have hj : m.stencil n j < n+1 := Nat.lt_succ_of_le (m.prior n j)
      unfold datum
      split
      · rfl
      · rw [h _ hj]
    constructor
    · funext t
      simp only [glue, hp, causalPoint, cellPosition, hpoint]
      simp_rw [hdatum]
    · funext t
      simp only [glue, hv, causalVelocity, cellVelocity]
      simp_rw [hdatum]

/-- Equality of both unwarped physical guide paths, including all startup
cells and deterministic seam conventions of the analytic left row. -/
theorem ProgramConfig.coherentGuide_paths_are_actual_finite (c : ProgramConfig)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V)
    (cacheCut locCut : Site N → Level J → ℝ) (scoreCut : Site N → Level J → ℝ≥0∞)
    (s : Site N) (j : Level J) (l : VisitLabels d)
    (hl : l ∈ c.predictorCoherentGood hm hr prior score cacheCut locCut scoreCut s j) :
    let x := c.readyAt (d:=d) hm hr (s,j)
    let data := c.predictorData hm hr score (s,j)
    let O := maskedFiniteNodal data.mesh data.time data.tilt
      (data.cache l.1) data.learned (cropLeft (fullHorizonPaidCount c.m c.Jp) l.2.2)
    glue x.mesh.time (causalPoint x.mesh x.weights (x.z l) (x.cache l)
      (x.node score l)) (x.z l) x.cells =
      glue x.mesh.time (causalPoint x.mesh x.weights (x.z l) (x.cache l) O) (x.z l) x.cells ∧
    glue x.mesh.time (causalVelocity x.mesh x.weights (x.z l) (x.cache l)
      (x.node score l)) 0 x.cells =
      glue x.mesh.time (causalVelocity x.mesh x.weights (x.z l) (x.cache l) O) 0 x.cells := by
  dsimp only
  rcases l with ⟨z,cached,w⟩
  have h : cached = (c.predictorData hm hr score (s,j)).cache z := hl.1
  subst cached
  let x := c.readyAt (d:=d) hm hr (s,j)
  let data := c.predictorData hm hr score (s,j)
  let l : VisitLabels d := (z,data.cache z,w)
  apply glue_physicalCells_congr
  intro k hk y
  have he : data.tilt = x.precision l := by
    change c.Ca⁻¹*c.eta*c.stepAt N j = c.eta*c.stepAt N j/c.Ca
    rw [div_eq_mul_inv]
    ring
  have hk' : k < fullHorizonPaidCount c.m c.Jp+1 := by
    have hkp : k < (c.Jp+1)*c.m := hk
    unfold fullHorizonPaidCount
    omega
  change (run score (zeroStartupOracle x.mesh (x.cache l)
    (paidGaussianNode x.mesh (x.s l) (x.precision l) (x.cache l) (x.noise l)) k y)).1 =
    maskedFiniteNodal x.mesh (x.s l) data.tilt (x.cache l) (Oracle.normalizedField score)
      (cropLeft (fullHorizonPaidCount c.m c.Jp) (x.noise l)) k y
  rw [he]
  exact actual_nodal_crop_agreement x.mesh hm (x.s l) (x.precision l) (x.cache l)
    (x.noise l) score k hk' y

end SqrtDiffusion.Algorithm.Digestion
