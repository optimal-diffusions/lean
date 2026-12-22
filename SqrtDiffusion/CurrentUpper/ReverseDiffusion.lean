import SqrtDiffusion.Diffusion.FiniteSwitchFiltered

/-! Current manuscript `lem:sde` and Appendix J.
The deterministic-start construction and channel-start marginal assertion
are separate: the latter does not assert channel marginals from a fixed point.
The equation uses the manuscript's literal drift and sqrt(2 eta) noise.
-/

set_option Elab.async false
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D η s u : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
variable (hη : 0 ≤ η) (hsu : s ≤ u)

/-- Source `lem:sde`: from each deterministic starting point, the canonical
continuous solution is strongly adapted to a genuine Brownian filtration,
bounded on the whole closed interval, and pathwise unique. The integral
equation and uniqueness hold for every continuous driver, before any null
set is discarded. Zero noise also gives the probability flow ODE. -/
theorem reverse_sde_deterministic_start (x : (EuclideanSpace ℝ ι)) :
    IsFilteredBrownianPath hsu (brownianHistoryFiltration (H := Unit) hsu)
      ((Measure.dirac ()).prod (vectorPathLaw hsu ι))
      (Prod.snd : Unit × VectorPath s u ι → VectorPath s u ι) ∧
    StronglyAdapted (brownianHistoryFiltration (H := Unit) hsu)
      (fun t (ω : Unit × VectorPath s u ι) =>
        reverseSolutionPath prior hD hm hη hsu (x, ω.2) t) ∧
    ∀ w : VectorPath s u ι,
      let Z := reverseSolutionPath prior hD hm hη hsu (x, w)
      Z ⟨s, le_rfl, hsu⟩ = x ∧
      (∃ R : ℝ, 0 ≤ R ∧ ∀ t, ‖Z t‖ ≤ R) ∧
      (∀ t : Icc s u, Z t = x + Real.sqrt (2 * η) •
        (w t - w ⟨s, le_rfl, hsu⟩) +
        ∫ r in s..(t : ℝ), reverseDrift prior η r (forcingExtension hsu Z r)) ∧
      ∀ Y : VectorPath s u ι,
        (∀ t : Icc s u, Y t = x + Real.sqrt (2 * η) •
          (w t - w ⟨s, le_rfl, hsu⟩) +
          ∫ r in s..(t : ℝ), reverseDrift prior η r (forcingExtension hsu Y r)) →
        Y = Z := by
  refine ⟨isFilteredBrownianPath_original hsu (Measure.dirac ()), ?_, ?_⟩
  · exact stronglyAdapted_reverseHistoryValue prior hD hm hη hsu
      (fun _ : Unit => x) measurable_const
  intro w
  refine ⟨reverseSolutionPath_initial prior hD hm hη hsu (x, w),
    ⟨‖reverseSolutionPath prior hD hm hη hsu (x, w)‖, norm_nonneg _,
      fun t => ContinuousMap.norm_coe_le_norm _ t⟩,
    reverseSolutionPath_equation prior hD hm hη hsu (x, w), ?_⟩
  intro Y hY
  apply (reverseSolutionPath_eq_of_isSolution prior hD hm hη hsu (x, w) ?_).symm
  intro t
  have he : forcingIncrement hsu (Real.sqrt (2 * η) • w) t =
      Real.sqrt (2 * η) • (w t - w ⟨s, le_rfl, hsu⟩) := by
    rw [forcingIncrement_apply, forcingExtension_of_mem hsu _ t.2,
      forcingExtension_of_mem hsu _ ⟨le_rfl, hsu⟩]
    change Real.sqrt (2 * η) • w t - Real.sqrt (2 * η) • w ⟨s, le_rfl, hsu⟩ = _
    rw [smul_sub]
  rw [he]
  exact hY t

/-- Source `lem:sde`: starting from `q_s` independently of the Brownian
motion gives exactly `q_t` at each later time, for eta ≥ 0. This includes
the probability flow ODE, with eta = 0. -/
theorem reverse_sde_channel_marginals (t : Icc s u) :
    ((SqrtDiffusion.Channel.outputLaw prior s).prod (vectorPathLaw hsu ι)).map
      (fun p => reverseSolutionPath prior hD hm hη hsu p t) =
      SqrtDiffusion.Channel.outputLaw prior t :=
  reverseSolutionPath_eval_law prior hD hm hη hsu t

end SqrtDiffusion.CurrentUpper
