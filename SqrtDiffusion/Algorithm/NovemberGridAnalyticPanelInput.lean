import SqrtDiffusion.Algorithm.NovemberGridUniformInput
import SqrtDiffusion.Algorithm.V3SingleDiffusionRegion
import SqrtDiffusion.Diffusion.ReverseChannelMarginals

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def analyticPanelBase (prior : Measure E) {a b : ℝ} (hab : a ≤ b) :
    Measure (E × VectorPath a b ι) :=
  (Channel.outputLaw prior a).prod (vectorPathLaw hab ι)

instance analyticPanelBase_probability (prior : Measure E) [IsProbabilityMeasure prior]
    {a b : ℝ} (hab : a ≤ b) : IsProbabilityMeasure (analyticPanelBase prior hab) := by
  unfold analyticPanelBase
  infer_instance

def analyticPanelGridLaw (prior : Measure E) [IsProbabilityMeasure prior] {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) (N : ℕ) : Measure (Path N E) :=
  sampledGridLaw (analyticPanelBase prior hab) (uniformClock a b)
    (panelProc prior hC hm heta hab (id : E → E))

def analyticPanelGridKernel (prior : Measure E) [IsProbabilityMeasure prior] {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (N : ℕ) : Site N × Site N → Kernel E E :=
  frozenGridKernel (uniformClock a b) (panelTrAll prior hC hm heta b)

theorem panelTrAll_markov_supplier (prior : Measure E) [IsProbabilityMeasure prior] {C eta b : ℝ}
    (hC : 0 ≤ C) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (t : ℝ) : IsMarkovKernel (panelTrAll prior hC hm heta b t) := by
  by_cases h : t ≤ b
  · simpa only [panelTrAll, h, ↓reduceDIte] using panelTr_isMarkov prior hC hm heta h
  · simp only [panelTrAll, h, ↓reduceDIte]
    infer_instance

instance analyticPanelGridKernel_isMarkov (prior : Measure E) [IsProbabilityMeasure prior] {C eta a b : ℝ}
    (hC : 0 ≤ C) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (N : ℕ) (ij : Site N × Site N) :
    IsMarkovKernel (analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N ij) := by
  let : ∀ t, IsMarkovKernel (panelTrAll prior hC hm heta b t) :=
    panelTrAll_markov_supplier prior hC hm heta
  unfold analyticPanelGridKernel
  infer_instance

instance analyticPanelGridLaw_probability (prior : Measure E) [IsProbabilityMeasure prior]
    {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) (N : ℕ) :
    IsProbabilityMeasure (analyticPanelGridLaw prior hC hm heta hab N) := by
  unfold analyticPanelGridLaw
  infer_instance

theorem analyticPanelGrid_markov (prior : Measure E) [IsProbabilityMeasure prior]
    {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) {N : ℕ} (hN : 0 < N) :
    DeterministicMarkov (analyticPanelGridLaw prior hC hm heta hab N)
      (analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N) := by
  let : ∀ t, IsMarkovKernel (panelTrAll prior hC hm heta b t) :=
    panelTrAll_markov_supplier prior hC hm heta
  let M := panelPathMarkov prior hC hm heta hab (Channel.outputLaw prior a)
    (id : E → E) measurable_id
  exact deterministicMarkov_sampledGridLaw (analyticPanelBase prior hab) (uniformClock a b)
    (uniformClock_mono hab) (fun i => (uniformClock_mem hN hab i).1)
    (fun i => (uniformClock_mem hN hab i).2) M.Fil M.Zp M.measurable_Zp_at
    M.adapted (panelTrAll prior hC hm heta b) M.markov

theorem analyticPanelGrid_row (prior : Measure E) [IsProbabilityMeasure prior] {C eta a b : ℝ}
    (hC : 0 ≤ C) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    {i j : Site N} (hij : i ≤ j) (z : E) :
    analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N (i,j) z =
      reverseTransitionKernel prior hC hm heta ((uniformClock_mono (N := N) hab) hij) z :=
  panelTrAll_eq prior hC hm heta ((uniformClock_mono (N := N) hab) hij)
    (uniformClock_mem hN hab j).2 z

theorem analyticPanelGrid_diagonal (prior : Measure E) [IsProbabilityMeasure prior] {C eta a b : ℝ}
    (hC : 0 ≤ C) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) {N : ℕ} (hN : 0 < N) (i : Site N) :
    analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N (i,i) = Kernel.id := by
  apply frozenGridKernel_diag_of_dirac (uniformClock a b) (panelTrAll prior hC hm heta b)
  intro j z
  rw [panelTrAll_eq prior hC hm heta le_rfl (uniformClock_mem hN hab j).2,
    reverseTransitionKernel_singleton, Kernel.id_apply]

theorem analyticPanelGrid_marginal (prior : Measure E) [IsProbabilityMeasure prior]
    {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) {N : ℕ} (hN : 0 < N) (i : Site N) :
    (analyticPanelGridLaw prior hC hm heta hab N).map (fun p => p i) =
      Channel.outputLaw prior (uniformClock a b i) := by
  let M := panelPathMarkov prior hC hm heta hab (Channel.outputLaw prior a)
    (id : E → E) measurable_id
  have hmem : uniformClock a b i ∈ Icc a b := uniformClock_mem hN hab i
  let s : Icc a b := ⟨uniformClock a b i, hmem⟩
  calc
    _ = (analyticPanelBase prior hab).map (M.Zp (uniformClock a b i)) :=
      sampledGridLaw_map_eval (analyticPanelBase prior hab) (uniformClock a b)
        M.Zp M.measurable_Zp_at i
    _ = (analyticPanelBase prior hab).map (fun w => reverseSolutionPath prior hC hm heta hab w s) := by
      congr 1
      funext w
      exact panelProc_of_mem prior hC hm heta hab (id : E → E) hmem w
    _ = _ := reverseSolutionPath_eval_law prior hC hm heta hab s

theorem analyticPanelGrid_terminal_marginal (prior : Measure E) [IsProbabilityMeasure prior]
    {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) {N : ℕ} (hN : 0 < N) :
    (analyticPanelGridLaw prior hC hm heta hab N).map (fun p => p (terminal N)) =
      Channel.outputLaw prior b :=
  (analyticPanelGrid_marginal prior hC hm heta hab hN (terminal N)).trans
    (congrArg (Channel.outputLaw prior) (uniformClock_end hN a b))

/-- Physical output law of the exact padded comparison, with its original
analytic reverse path supplying all deterministic-time grid hypotheses.
The selector and predictor still require their own actual tape-row theorem. -/
theorem analyticPanel_exact_terminal_gaussianVarianceTarget {A Ξ : Type u}
    [MeasurableSpace A] [MeasurableSpace Ξ] {N J n : ℕ}
    (D : State N E × Ξ → Draw J A) (pad : Draw J A)
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T]
    (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (selector : Kernel (State N E) (Level J))
    (predictor : Kernel (State N E × Level J) A)
    [IsMarkovKernel selector] [IsMarkovKernel predictor]
    (hD : Measurable D) (hT : FreshCuts T τ)
    (hrow : ∀ x : State N E, x.1.val < N →
      τ.map (fun w => D (x,w)) = (selector ⊗ₖ predictor) x)
    (hN : 0 < N) (hn : N ≤ n)
    (prior : Measure E) [IsProbabilityMeasure prior] {C eta a δ : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hδ : 0 < δ) (hab : a ≤ -Real.log δ / 2) :
    (exactLaw selector predictor pad
      (pairRows (analyticPanelGridKernel prior (a := a) (b := -Real.log δ / 2)
        hC hm heta N))
      (initialMarginal (analyticPanelGridLaw prior hC hm heta hab N)) n).map
      (fun h => Real.sqrt δ • (stateAt n h).2) = gaussianVarianceTarget prior δ := by
  exact exactLaw_terminal_gaussianVarianceTarget D pad
    (analyticPanelGridLaw prior hC hm heta hab N) T τ
    (analyticPanelGridKernel prior (a := a) (b := -Real.log δ / 2) hC hm heta N)
    selector predictor hD hT (analyticPanelGrid_markov prior hC hm heta hab hN)
    (analyticPanelGrid_diagonal prior hC hm heta hab hN) hrow hn prior hδ
    (analyticPanelGrid_terminal_marginal prior hC hm heta hab hN)

end SqrtDiffusion.NovemberGridPadding.SinglePath
