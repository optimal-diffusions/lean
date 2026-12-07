import SqrtDiffusion.Algorithm.NovemberGridExecutedPanel
import SqrtDiffusion.Corrector.NovemberPaidKernelDisintegration
import SqrtDiffusion.Predictor.NovemberCausalFullHorizon

/-! The square-mesh row plan on the actual finite Gaussian tape, with
a distinct already paid cache. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Corrector.November
open SqrtDiffusion.Algorithm.Execution
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {N J d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def paperPaidRowPlan {a b : ℝ} (hab : a < b) (hN : 0 < N) (η ca : ℝ)
    (m Jp r : ℕ) (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (radius : Addr N J → ℝ) (score : ℝ → V → V) :
    ExecutedRowPlan d N J (Fin (fullHorizonPaidCount m Jp) → V) where
  degree := fun _ => r
  mesh k := squareMesh (gridPhysicalStep (N:=N) a b k.2) m Jp r hm hr
  weights k := squareWeights (gridPhysicalStep (N:=N) a b k.2) m Jp r hm hr
  cells := fun _ => (Jp+1)*m
  radius := radius
  cache k x := Oracle.normalizedField score (uniformClock a b k.1) x.1
  node k x := finiteNodalValue
    (squareMesh (gridPhysicalStep (N:=N) a b k.2) m Jp r hm hr) (uniformClock a b k.1)
    (ca*η*gridPhysicalStep (N:=N) a b k.2)
    (Oracle.normalizedField score (uniformClock a b k.1) x.1) (Oracle.normalizedField score) x.2
  zero _k := elapsedTime_zero _ m Jp
  step k i := elapsedTime_lt_succ (gridPhysicalStep_pos hN hab k.2) hm Jp i
  weightContinuous _ j := continuous_iff_continuousAt.mpr fun θ =>
    ((squareBasis j).hasDerivAt θ).continuousAt
  cellsPos _ := Nat.mul_pos (Nat.succ_pos _) hm

theorem paperPaidRowPlan_mesh_terminal {a b : ℝ} (hab : a < b) (hN : 0 < N) (η ca : ℝ)
    (m Jp r : ℕ) (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (radius : Addr N J → ℝ) (score : ℝ → V → V) (k : Addr N J) :
    let F := paperPaidRowPlan hab hN η ca m Jp r hm hr radius score
    (F.mesh k).time (F.cells k) = gridPhysicalStep (N:=N) a b k.2 :=
  elapsedTime_terminal _ Jp hm

theorem paperPaidRowPlan_cache_measurable {a b : ℝ} (hab : a < b) (hN : 0 < N) (η ca : ℝ)
    (m Jp r : ℕ) (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (radius : Addr N J → ℝ) (score : ℝ → V → V)
    (hscore : Measurable (Function.uncurry score)) (k : Addr N J) :
    Measurable ((paperPaidRowPlan hab hN η ca m Jp r hm hr radius score).cache k) :=
  (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk measurable_fst)

theorem paperPaidRowPlan_node_measurable {a b : ℝ} (hab : a < b) (hN : 0 < N) (η ca : ℝ)
    (m Jp r : ℕ) (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (radius : Addr N J → ℝ) (score : ℝ → V → V)
    (hscore : Measurable (Function.uncurry score)) (k : Addr N J) (i : ℕ) :
    let F := paperPaidRowPlan hab hN η ca m Jp r hm hr radius score
    Measurable (fun q : (V × (Fin (fullHorizonPaidCount m Jp) → V)) × V => F.node k q.1 i q.2) := by
  have hc := paperPaidRowPlan_cache_measurable hab hN η ca m Jp r hm hr radius score hscore k
  let mesh := squareMesh (gridPhysicalStep (N:=N) a b k.2) m Jp r hm hr
  let aa := ca*η*gridPhysicalStep (N:=N) a b k.2
  let ss := uniformClock a b k.1
  let F := paperPaidRowPlan hab hN η ca m Jp r hm hr radius score
  change Measurable (fun q : (V × (Fin (fullHorizonPaidCount m Jp) → V)) × V =>
    finiteNodalValue mesh ss aa (F.cache k q.1) (Oracle.normalizedField score) q.1.2 i q.2)
  cases i with
  | zero => exact measurable_const
  | succ j =>
    by_cases hj : j < fullHorizonPaidCount m Jp
    · simp only [finiteNodalValue,hj]
      apply Measurable.const_smul _ (nodeQueryScale aa)⁻¹
      let D := (V × (Fin (fullHorizonPaidCount m Jp) → V)) × V
      let pt : D → V := fun q => nodeQueryPoint (mesh.time (j + 1)) aa q.2
        (F.cache k q.1) (q.1.2 ⟨j, hj⟩)
      have hcache : Measurable (fun q : D => F.cache k q.1) := hc.comp measurable_fst
      have htape : Measurable (fun q : D => q.1.2 ⟨j, hj⟩) :=
        (measurable_pi_apply (⟨j, hj⟩ : Fin (fullHorizonPaidCount m Jp))).comp (measurable_snd.comp measurable_fst)
      have hpt : Measurable pt := by
        dsimp only [pt, nodeQueryPoint]
        fun_prop
      exact (Oracle.measurable_normalizedField hscore).comp
        ((measurable_const : Measurable (fun _ : D => nodeQueryTime ss (mesh.time (j+1)) aa)).prodMk hpt)
    · simp only [finiteNodalValue,hj]
      exact measurable_const

end SqrtDiffusion.NovemberGridPadding.SinglePath
