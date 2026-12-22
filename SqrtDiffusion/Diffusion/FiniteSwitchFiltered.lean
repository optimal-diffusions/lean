import SqrtDiffusion.Diffusion.FiniteSwitchAdapted
import SqrtDiffusion.Diffusion.ReverseDiffusionLemma

/-! Source-facing finite-switch diffusion with the original filtered global
driver. The source interval may start strictly after the global driver's start;
its centered restriction retains the original global past as filtration. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open Set MeasureTheory ProbabilityTheory Brownian
open scoped ENNReal ContDiff
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D A B : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)

/-- The source-window driver and original initial state have the actual product
law; their independence is derived from the original product Wiener space. -/
theorem finiteSwitchLaw_map_initial_centeredRestriction (hAB : A ≤ B)
    {c d : ℝ} (hAc : A ≤ c) (hdB : d ≤ B) (hcd : c ≤ d) :
    (finiteSwitchLaw prior hAB c).map (fun p =>
      (p.1,vectorCenteredRestriction hAc hdB hcd p.2)) =
      (Channel.outputLaw prior c).prod (vectorPathLaw hcd ι) := by
  change ((Channel.outputLaw prior c).prod (vectorPathLaw hAB ι)).map
    (Prod.map id (vectorCenteredRestriction hAc hdB hcd)) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_vectorCenteredRestriction hAc hdB hcd),
    Measure.map_id,vectorPathLaw_centeredRestriction hAc hdB hcd hAB]

/-- The finite-switch solution is strongly adapted to the unchanged original
global Brownian history, reindexed by source times. -/
theorem stronglyAdapted_finiteReversePath (hAB : A ≤ B) (n : ℕ)
    (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts) (hd : ∀ i,cuts i∈Icc A B)
    (strength : Fin n → ℝ) (he : ∀ i,0≤strength i) :
    StronglyAdapted (restrictedBrownianHistoryFiltration (H := EuclideanSpace ℝ ι) hAB
      (hd 0).1 (hd (Fin.last n)).2 (hc (Fin.zero_le _)))
      (fun t p => finiteReversePath prior hD hm n cuts hc hd strength he p t) :=
  fun t => (measurable_finiteReversePath_at prior hD hm hAB n cuts hc hd strength he t).stronglyMeasurable

/-- `lem:reverse-diffusion` with the actual original Brownian filtration made
explicit. Its named solution is continuous and measurable, solves the all-time
piecewise equation, is pathwise unique for every continuous driver, and has the
Gaussian-channel marginals. No law, Markov, uniqueness, or causal conclusion is
assumed. Repeated cuts, no panels, and zero strengths are permitted. -/
theorem reverse_diffusion_filtered_lemma (hAB : A ≤ B) (n : ℕ)
    (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts) (hd : ∀ i,cuts i∈Icc A B)
    (strength : Fin n → ℝ) (he : ∀ i,0≤strength i) :
    (ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ ι => Channel.posteriorMean prior p.1 p.2) ∧
      ∃ C : ℝ,0≤C ∧ ∀ u∈Icc A B,∀ z : EuclideanSpace ℝ ι,
        ‖Channel.posteriorMean prior u z‖≤C*(1+‖z‖)) ∧
    IsFilteredBrownianPath hAB (brownianHistoryFiltration (H := EuclideanSpace ℝ ι) hAB)
      (finiteSwitchLaw prior hAB (cuts 0)) Prod.snd ∧
    IsFilteredBrownianPath (hc (Fin.zero_le _))
      (restrictedBrownianHistoryFiltration (H := EuclideanSpace ℝ ι) hAB
        (hd 0).1 (hd (Fin.last n)).2 (hc (Fin.zero_le _)))
      (finiteSwitchLaw prior hAB (cuts 0))
      (fun p => vectorCenteredRestriction (hd 0).1 (hd (Fin.last n)).2 (hc (Fin.zero_le _)) p.2) ∧
    StronglyAdapted (restrictedBrownianHistoryFiltration (H := EuclideanSpace ℝ ι) hAB
      (hd 0).1 (hd (Fin.last n)).2 (hc (Fin.zero_le _)))
      (fun t p => finiteReversePath prior hD hm n cuts hc hd strength he p t) ∧
    Measurable (finiteReversePath prior hD hm n cuts hc hd strength he) ∧
    (∀ p,IsFiniteSwitchSolution prior n cuts hc hd strength (strengthAt cuts strength)
      p.1 p.2 (finiteReversePath prior hD hm n cuts hc hd strength he p)) ∧
    (∀ p (Y : VectorPath (cuts 0) (cuts (Fin.last n)) ι),
      IsFiniteSwitchSolution prior n cuts hc hd strength (strengthAt cuts strength) p.1 p.2 Y →
      Y=finiteReversePath prior hD hm n cuts hc hd strength he p) ∧
    (∀ u : Icc (cuts 0) (cuts (Fin.last n)),
      (finiteSwitchLaw prior hAB (cuts 0)).map
        (fun p => finiteReversePath prior hD hm n cuts hc hd strength he p u)=Channel.outputLaw prior u) ∧
    (finiteSwitchLaw prior hAB (cuts 0)).map (fun p =>
      (p.1,vectorCenteredRestriction (hd 0).1 (hd (Fin.last n)).2 (hc (Fin.zero_le _)) p.2)) =
      (Channel.outputLaw prior (cuts 0)).prod (vectorPathLaw (hc (Fin.zero_le _)) ι) :=
  ⟨posteriorMean_joint_regular prior (memLp_prior_of_nn_moment prior hm) A B,
    isFilteredBrownianPath_original hAB (Channel.outputLaw prior (cuts 0)),
    isFilteredBrownianPath_original_centeredRestriction hAB (hd 0).1 (hd (Fin.last n)).2
      (hc (Fin.zero_le _)) (Channel.outputLaw prior (cuts 0)),
    stronglyAdapted_finiteReversePath prior hD hm hAB n cuts hc hd strength he,
    measurable_finiteReversePath prior hD hm n cuts hc hd strength he,
    finiteReversePath_isSolution prior hD hm n cuts hc hd strength he,
    fun p _ hY => finiteReversePath_unique prior hD hm n cuts hc hd strength he p hY,
    finiteReversePath_eval_law prior hD hm hAB n cuts hc hd strength he,
    finiteSwitchLaw_map_initial_centeredRestriction prior hAB (hd 0).1 (hd (Fin.last n)).2
      (hc (Fin.zero_le _))⟩

end SqrtDiffusion.Diffusion
