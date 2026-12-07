import SqrtDiffusion.Algorithm.NovemberGridRawVisit
import SqrtDiffusion.Predictor.NovemberRetainedMeasurable

/-! Apply the finite Picard start gate at a realized visit. The predictor
seed law remains fresh after a gate in the start coordinate alone. The
Gaussian transport moment is still an explicit hypothesis at the nominal
channel law, on the set before each test. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Nominal pre-test moments dominate the same moments on the actual, possibly
subprobability, selected-start law. No conditioning or visit-mass multiplier
is applied to the nominal bound. -/
theorem picardRetained_exception_le_of_domination
    (prior : Measure E) [IsProbabilityMeasure prior]
    (M Q : Measure E) (hMQ : M ≤ Q) (initial : Set E)
    (s H γ τ₀ p ℓ : ℝ) (K m : ℕ) (net : Fin m → ℂ) (C : ℝ≥0∞)
    (hnet : ∀ k < K + 1, ∀ z ∈ picardRetainedStart prior initial s H γ τ₀ p ℓ k,
      ∀ t ∈ centeredPicardTimeDomain H γ τ₀,
        ∃ j, picardStartScore prior s p k t z ≤ picardStartScore prior s p k (net j) z + 1)
    (hmom : ∀ k < K+1, ∀ j,
      (∫⁻ z in picardRetainedStart prior initial s H γ τ₀ p ℓ k,
        ENNReal.ofReal (Real.exp (picardStartScore prior s p k (net j) z)) ∂Q) ≤ C) :
    M (initial \ picardRetainedStart prior initial s H γ τ₀ p ℓ (K+1)) ≤
      ((K+1 : ℕ) : ℝ≥0∞) * (m : ℝ≥0∞) * (C / ENNReal.ofReal (Real.exp (ℓ-3))) := by
  apply measure_picardRetainedStart_exception_le_of_transport prior M initial s H γ τ₀ p ℓ
    (K+1) net C hnet
  intro k hk j
  exact (lintegral_mono' (Measure.restrict_mono Subset.rfl hMQ) le_rfl).trans (hmom k hk j)

/-- The selected predictor tape is fresh even after the actual Picard start
gate. The rejected mass within the initial set is the start rejection mass,
and is bounded by the nominal pre-test moment budget. -/
theorem analyticPanel_selected_picardGate
    {N J : ℕ} {W V A : Type}
    [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace A]
    (prior : Measure E) [IsProbabilityMeasure prior]
    {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N)
    (μ : Measure W) [IsProbabilityMeasure μ] (ν : Measure V) [IsProbabilityMeasure ν]
    (D : State N E × (W × V) → Draw J A) (pad : Draw J A) (hD : Measurable D)
    (S : State N E × W → Level J) (hS : Measurable S)
    (n : ℕ) (s : Site N) (hs : s.val < N) (j : Level J)
    (initial : Set E) (H γ τ₀ p ℓ : ℝ) (K m : ℕ) (net : Fin m → ℂ) (B : ℝ≥0∞)
    (hnet : ∀ k < K + 1, ∀ z ∈ picardRetainedStart prior initial (uniformClock a b s) H γ τ₀ p ℓ k,
      ∀ t ∈ centeredPicardTimeDomain H γ τ₀,
        ∃ i, picardStartScore prior (uniformClock a b s) p k t z ≤
          picardStartScore prior (uniformClock a b s) p k (net i) z + 1)
    (hmom : ∀ k < K+1, ∀ i,
      (∫⁻ z in picardRetainedStart prior initial (uniformClock a b s) H γ τ₀ p ℓ k,
        ENNReal.ofReal (Real.exp (picardStartScore prior (uniformClock a b s) p k (net i) z))
        ∂Channel.outputLaw prior (uniformClock a b s)) ≤ B) :
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let P := analyticPanelGridLaw prior hC hm heta hab N
    let M := selectedStart (liveStart D pad P T n s) (seededReadout μ S hS) s j
    let R := picardRetainedStart prior initial (uniformClock a b s) H γ τ₀ p ℓ (K+1)
    let L := ((rawVisitLaw D pad P T n s).restrict
      {v : E × (W × V) | S ((s,v.1),v.2.1) = j}).map (fun v => (v.1,v.2.2))
    L.restrict (R ×ˢ univ) = (M.restrict R).prod ν ∧
      L ((initial \ R) ×ˢ univ) ≤
        ((K+1 : ℕ) : ℝ≥0∞) * (m : ℝ≥0∞) * (B / ENNReal.ofReal (Real.exp (ℓ-3))) := by
  dsimp only
  rw [rawVisit_selected_predSeed μ ν D pad hD _ S hS n s hs j]
  let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
  let P := analyticPanelGridLaw prior hC hm heta hab N
  let M := selectedStart (liveStart D pad P T n s) (seededReadout μ S hS) s j
  have hM : M ≤ Channel.outputLaw prior (uniformClock a b s) := by
    simpa only [selectedStart_prod_map_fst] using
      (analyticPanel_selectedStart_le_channel prior hC hm heta hab hN D pad T
        (seededReadout μ S hS) n s j ν)
  let R := picardRetainedStart prior initial (uniformClock a b s) H γ τ₀ p ℓ (K+1)
  change (M.prod ν).restrict (R ×ˢ univ) = (M.restrict R).prod ν ∧
    (M.prod ν) ((initial \ R) ×ˢ univ) ≤
      ((K+1 : ℕ) : ℝ≥0∞) * (m : ℝ≥0∞) * (B / ENNReal.ofReal (Real.exp (ℓ-3)))
  let _ : IsFiniteMeasure M := isFiniteMeasure_of_le _ hM
  constructor
  · exact (Measure.restrict_prod_eq_prod_univ R).symm
  · rw [Measure.prod_prod, measure_univ, mul_one]
    exact picardRetained_exception_le_of_domination prior M _ hM initial _ H γ τ₀ p ℓ K m net B hnet hmom

end SqrtDiffusion.NovemberGridPadding.SinglePath
