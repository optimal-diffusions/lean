import SqrtDiffusion.Algorithm.NovemberGridComputedPhysicalRow
import SqrtDiffusion.Algorithm.NovemberGridAdmissibleScoreRow
import SqrtDiffusion.Algorithm.NovemberGridSeededRows
import SqrtDiffusion.Corrector.NovemberUnconditionalPhysicalReadout

/-! A history-indexed kernel made from the actual physical score program, rather
than a kernel whose row equality or Hellinger comparison is a hypothesis. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Simulation
open SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Simulation.OneCoin (subdivisionSeedLaw)
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {N J d : ℕ} {A : Type} [MeasurableSpace A]
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- The mesh and simulation radius may depend on the address. The cache and
nodal oracle also read the full predictor output and incoming point. -/
structure ExecutedRowPlan (d N J : ℕ) (A : Type) where
  degree : Addr N J → ℕ
  mesh : (k : Addr N J) → NodalMesh (degree k)
  weights : (k : Addr N J) → CellWeights (mesh k)
  cells : Addr N J → ℕ
  radius : Addr N J → ℝ
  cache : Addr N J → (EuclideanSpace ℝ (Fin d) × A) → EuclideanSpace ℝ (Fin d)
  node : Addr N J → (EuclideanSpace ℝ (Fin d) × A) → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  zero : ∀ k,(mesh k).time 0 = 0
  step : ∀ k i,(mesh k).time i < (mesh k).time (i+1)
  weightContinuous : ∀ k i,Continuous ((weights k).weight i)
  cellsPos : ∀ k,0 < cells k

variable (F : ExecutedRowPlan d N J A)
namespace ExecutedRowPlan
def order (a b η C ε : ℝ) (k : Addr N J) :=
  physMomentOrder C (F.radius k) η (gridPhysicalStep (N := N) a b k.2) ε

abbrev Seeds (a b η C ε : ℝ) (k : Addr N J) :=
  Unit × PhysPrescribedSeeds d C (F.radius k) η (gridPhysicalStep (N := N) a b k.2) (F.order a b η C ε k)

def seedsLaw (a b η C ε : ℝ) (k : Addr N J) : Measure (F.Seeds a b η C ε k) :=
  (Measure.dirac ()).prod (subdivisionSeedLaw d (physDepth C (F.order a b η C ε k))
    (physBlockCount C (F.radius k) η (gridPhysicalStep (N := N) a b k.2) (F.order a b η C ε k)))

instance seedsLaw_prob (a b η C ε : ℝ) (k : Addr N J) : IsProbabilityMeasure (F.seedsLaw a b η C ε k) := by
  unfold seedsLaw subdivisionSeedLaw; infer_instance

def readEndpoint (a b η C ε : ℝ) (score : ℝ → V → V) (k : Addr N J)
    (v : (V × A) × F.Seeds a b η C ε k) : V :=
  let h := gridPhysicalStep (N := N) a b k.2
  let force := computedGuideForce (F.mesh k) (F.weights k) v.1.1 (F.cache k v.1) (F.node k v.1) (F.cells k) η
  let mean := computedGuideMean (F.mesh k) (F.weights k) v.1.1 (F.cache k v.1) (F.node k v.1) (F.cells k) η
  let γ := extendedGuidePrimitive v.1.1 (extendedGuideDerivative η h mean force)
  let drift := physicalLearnedResidualProgram (uniformClock a b k.1) η (F.radius k) force
  (SqrtDiffusion.Algorithm.Execution.ScoreProgram.run score (physPrescribedProgram d drift η η γ C (F.radius k) h
    (F.order a b η C ε k) v.1.1 v.2.2)).1.1

/-- The actual Borel condition needed for the adaptive kernel follows from
primitive joint measurability of the cache and each nodal oracle. -/
theorem measurable_readEndpoint (a b η C ε : ℝ)
    (score : ℝ → V → V) (hscore : Measurable (Function.uncurry score)) (k : Addr N J)
    (hc : Measurable (F.cache k)) (ho : ∀ j,Measurable (fun q : (V × A) × V => F.node k q.1 j q.2)) :
    Measurable (F.readEndpoint a b η C ε score k) :=
  measurable_computedGuideAnalyzedReadout_all (F.mesh k) (F.weights k) Prod.fst (F.cache k) (F.node k)
    (F.cells k) (fun _ => uniformClock a b k.1) score η (F.radius k)
    (gridPhysicalStep (N := N) a b k.2) C (F.order a b η C ε k)
    measurable_fst hc measurable_const ho hscore (F.weightContinuous k)

def executedKernel (a b η C ε : ℝ) (score : ℝ → V → V)
    (hmeas : ∀ k,Measurable (F.readEndpoint a b η C ε score k)) (k : Addr N J) : Kernel (V × A) V :=
  seededReadout (F.seedsLaw a b η C ε k) (F.readEndpoint a b η C ε score k) (hmeas k)

instance executedKernel_markov (a b η C ε : ℝ) (score : ℝ → V → V)
    (hmeas : ∀ k,Measurable (F.readEndpoint a b η C ε score k)) (k : Addr N J) :
    IsMarkovKernel (F.executedKernel a b η C ε score hmeas k) := by unfold executedKernel; infer_instance

/-- The good-record analytic premise, stated on the actual predictor, not as a
Hellinger or integral score comparison. It can be supplied only on live good
records; no smallness or moment conditions are imposed on the rest. -/
def Ready (prior : Measure V) [IsProbabilityMeasure prior] (a b η ε pMom : ℝ) (k : Addr N J) (x : V × A) : Prop :=
  let h := gridPhysicalStep (N := N) a b k.2
  let R := F.radius k
  0 < R ∧ h ≤ (F.mesh k).time (F.cells k) ∧ h*R^2/(2*η) ≤ boundedLossEnergyThreshold (ε/1000) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 h),
      let v := lag η t
      let y := glue (F.mesh k).time (causalPoint (F.mesh k) (F.weights k) x.1 (F.cache k x) (F.node k x)) x.1 (F.cells k) v
      let vel := glue (F.mesh k).time (causalVelocity (F.mesh k) (F.weights k) x.1 (F.cache k x) (F.node k x)) 0 (F.cells k) v
      MemLp (referenceResidual prior (uniformClock a b k.1) η t y (F.cache k x) vel) (ENNReal.ofReal pMom) (stdGaussian V) ∧
      lpNorm (referenceResidual prior (uniformClock a b k.1) η t y (F.cache k x) vel) (ENNReal.ofReal pMom) (stdGaussian V) ≤ R/16
end ExecutedRowPlan

theorem gridPhysicalStep_pos (hN : 0 < N) {a b : ℝ} (hab : a < b) (j : Level J) :
    0 < gridPhysicalStep (N := N) a b j := by
  unfold gridPhysicalStep physicalLength lengthSlots
  exact mul_pos (by positivity) (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN))

/-- The threshold itself is at most one, so the local Gaussian floor is uniform
in all grid addresses without separately postulating an error floor. -/
theorem executed_numerical_floor {ε η h R p : ℝ} (hε : 0 < ε) (hε' : ε < 1/4) (hη : 0 < η)
    (hcap : h*R^2/(2*η) ≤ boundedLossEnergyThreshold (ε/1000)) :
    90*Real.exp 1*((1/η)*h*(R^2*(16:ℝ)^(-p))) ≤ 180*Real.exp 1*(16:ℝ)^(-p) := by
  have hρ : 0 < ε/1000 := by positivity
  have hhρ : 1 ≤ 1/(ε/1000) := (le_div_iff₀ hρ).mpr (by linarith)
  have hl := Real.log_nonneg hhρ
  have h1 : boundedLossEnergyThreshold (ε/1000) ≤ 1 := by
    unfold boundedLossEnergyThreshold
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1+2*Real.log (1/(ε/1000)))).mpr
    linarith
  have hc := (div_le_iff₀ (by positivity : 0 < 2*η)).mp (hcap.trans h1)
  have hc' : (1/η)*(h*R^2) ≤ 2 := by
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ hη).mpr (by linarith)
  calc
    _ = (90*Real.exp 1*(16:ℝ)^(-p))*((1/η)*(h*R^2)) := by ring
    _ ≤ (90*Real.exp 1*(16:ℝ)^(-p))*2 := mul_le_mul_of_nonneg_left hc' (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1900000 in
/-- The local Hellinger premise of the global adaptive comparison is now
derived for the actual recorded row and literal executable kernel. -/
theorem executed_good_record (prior : Measure V) [IsProbabilityMeasure prior] {Cprior a b η ε C pMom : ℝ}
    (hCp : 0 ≤ Cprior) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Cprior)
    (hab : a < b) (hN : 0 < N) (hη : 0 < η) (hη1 : η ≤ 1) (hpMom : 2 ≤ pMom)
    (hC : 512 ≤ C) (hε : 0 < ε) (hεhi : ε < 1/4)
    (score : ℝ → V → V) (hscore : Measurable (Function.uncurry score))
    (hmeas : ∀ k,Measurable (F.readEndpoint a b η C ε score k))
    (i : ℕ) (p : Observed N J V A i) (ha : (liftedInput i p).1.1.val < N)
    (had : admissible (liftedInput i p).1.1 p.2.1)
    (hReady : F.Ready prior a b η ε pMom ((liftedInput i p).1.1,p.2.1) ((liftedInput i p).1.2,p.2.2)) :
    ∀ M : ℝ, 0 ≤ M → observedRowScore (panelTrAll prior hCp hm hη.le b)
      (posteriorScoreError prior (Oracle.normalizedField score)) (uniformClock a b) i p ≤ ENNReal.ofReal M →
      liveLoss (pairRows (analyticPanelGridKernel prior (a := a) (b := b) hCp hm hη.le N))
        (F.executedKernel a b η C ε score hmeas) i p ≤
      (180*Real.exp 1*16^(-pMom)+4*ε)+(4*(1+η)^2/η)*M := by
  let k : Addr N J := ((liftedInput i p).1.1,p.2.1)
  let x : V × A := ((liftedInput i p).1.2,p.2.2)
  let h := gridPhysicalStep (N := N) a b k.2
  have hpos : 0 < h := gridPhysicalStep_pos hN hab _
  have hb : uniformClock a b k.1 + h ≤ b := by
    rw [show uniformClock a b k.1 + h = uniformClock a b (nextSite k.1 k.2) from
      (physicalTime_nextSite_of_admissible a ((b-a)/N) _ _ had).symm]
    exact (uniformClock_mem hN hab.le _).2
  obtain ⟨hR,hmesh,hcap,hMom⟩ := hReady
  apply analyticPanel_liveLoss_admissible_of_physical prior hCp hm hη.le hab.le hN _ i p ha had _
  dsimp only
  intro M hM hrow
  have H := analyticReverse_computedGuide_executedRow prior hCp hm (F.mesh k) (F.weights k) x.1 (F.cache k x)
    (F.node k x) (F.zero k) (F.step k) (F.weightContinuous k) (F.cellsPos k) hη hη1 hpos hmesh hb hR hpMom
    score hscore hM hrow hMom C ε hC hε hεhi hcap
  obtain ⟨hK,herr,-⟩ := H
  let _ : IsProbabilityMeasure (F.seedsLaw a b η C ε k) := F.seedsLaw_prob a b η C ε k
  let _ : IsProbabilityMeasure ((F.seedsLaw a b η C ε k).map (fun w => F.readEndpoint a b η C ε score k (x,w))) := hK
  have he := seededReadout_apply (F.seedsLaw a b η C ε k) (F.readEndpoint a b η C ε score k) (hmeas k) x
  change squaredHellinger _ (F.executedKernel a b η C ε score hmeas k x) ≤ _
  refine (show squaredHellinger _ (F.executedKernel a b η C ε score hmeas k x) = _ from
    hgExec_congr he).le.trans (herr.trans ?_)
  have hfloor := executed_numerical_floor (h := h) (R := F.radius k) (p := pMom) hε hεhi hη hcap
  linarith only [hfloor, show 4*((1+η)^2*M/η) = (4*(1+η)^2/η)*M from by ring]
where
  hgExec_congr {P K L : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure K]
      [IsProbabilityMeasure L] (he : K=L) : squaredHellinger P K = squaredHellinger P L := by subst L; rfl

end SqrtDiffusion.NovemberGridPadding.SinglePath
