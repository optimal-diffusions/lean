import SqrtDiffusion.Diffusion.PosteriorJointRegularity
import SqrtDiffusion.Diffusion.ReverseChannelMarginals
import SqrtDiffusion.Diffusion.FiniteSwitchEquation
import SqrtDiffusion.Diffusion.FiniteSwitchLaw

/-! # `lem:reverse-diffusion`

Bundled statement of the lemma of `top_down_proof.tex` (Appendix "The reverse diffusion and drift
comparison"): the normalized posterior mean `m_u` is smooth with at most linear growth on the
time window, the reverse diffusion has a unique continuous (hence non-explosive) solution for every
initial state and Wiener driver, with marginals `q_u` when started from `q_{c_0}` independently of
the driver, and the same holds for a piecewise-constant non-negative strength with finitely many
switching times.  The components are proved in `PosteriorJointRegularity`,
`ReverseSolutionPath`, `ReverseChannelMarginals`, `FiniteSwitchEquation`, `FiniteSwitchLaw`.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal ContDiff
variable {ι : Type*} [Fintype ι]

/-- **`lem:reverse-diffusion`, piecewise-constant strength.**  Let `prior` be a probability measure
with `∫ ‖x‖² ≤ D`.  Then:
* the normalized posterior mean is jointly `C^∞` and has linear growth, uniformly in `u ∈ [A,B]`;
* for the strength `strength i ≥ 0` on the `i`-th panel `[cuts i, cuts (i+1)]` of a monotone cut
  sequence inside `[A,B]` (`n = 1` is the constant-strength lemma) there is a measurable solution map
  `Φ` of the global integral equation, for every initial state and every continuous driver path;
* every continuous solution of the global equation equals `Φ` (so the solution is unique and,
  being continuous on a closed interval, non-explosive);
* from `q_{cuts 0}` independent of the Wiener driver, `Φ` has law `q_u` at each `u ∈ [cuts 0, cuts n]`. -/
theorem reverse_diffusion_lemma (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    {A B : ℝ} (hAB : A≤B) (n : ℕ) (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) (strength : Fin n → ℝ) (he : ∀ i,0≤strength i) :
    (ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ ι => Channel.posteriorMean prior p.1 p.2) ∧
      ∃ C : ℝ,0≤C ∧ ∀ u∈Icc A B,∀ z : EuclideanSpace ℝ ι,
        ‖Channel.posteriorMean prior u z‖≤C*(1+‖z‖)) ∧
    ∃ Φ : EuclideanSpace ℝ ι × VectorPath A B ι → VectorPath (cuts 0) (cuts (Fin.last n)) ι,
      Measurable Φ ∧
      (∀ p,IsFiniteSwitchSolution prior n cuts hc hd strength (strengthAt cuts strength)
        p.1 p.2 (Φ p)) ∧
      (∀ p (Y : VectorPath (cuts 0) (cuts (Fin.last n)) ι),
        IsFiniteSwitchSolution prior n cuts hc hd strength (strengthAt cuts strength)
          p.1 p.2 Y → Y=Φ p) ∧
      ∀ u : Icc (cuts 0) (cuts (Fin.last n)),
        ((Channel.outputLaw prior (cuts 0)).prod (vectorPathLaw hAB ι)).map
          (fun p => Φ p u)=Channel.outputLaw prior u :=
  ⟨posteriorMean_joint_regular prior (memLp_prior_of_nn_moment prior hm) A B,
    finiteReversePath prior hD hm n cuts hc hd strength he,
    measurable_finiteReversePath prior hD hm n cuts hc hd strength he,
    finiteReversePath_isSolution prior hD hm n cuts hc hd strength he,
    fun p _ hY => finiteReversePath_unique prior hD hm n cuts hc hd strength he p hY,
    finiteReversePath_eval_law prior hD hm hAB n cuts hc hd strength he⟩

/-- **`lem:reverse-diffusion`, constant strength.**  The single-strength case on `[a,b]`, derived
from the single-strength existence, uniqueness and marginal theorems: for `eta ≥ 0` the equation
`Z_t = x + √(2η)(W_t - W_a) + ∫_a^t ((1+η) m_r(Z_r) - η Z_r) dr` has, for every initial state `x`
and continuous driver `W`, a unique continuous solution `Φ (x,W)`; started from `q_a` independently of
the Wiener driver its time-`t` marginal is `q_t`. -/
theorem reverse_diffusion_lemma_constant (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    {eta a b : ℝ} (heta : 0≤eta) (hab : a≤b) :
    (ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ ι => Channel.posteriorMean prior p.1 p.2) ∧
      ∃ C : ℝ,0≤C ∧ ∀ u∈Icc a b,∀ z : EuclideanSpace ℝ ι,
        ‖Channel.posteriorMean prior u z‖≤C*(1+‖z‖)) ∧
    ∃ Φ : EuclideanSpace ℝ ι × VectorPath a b ι → VectorPath a b ι,
      Measurable Φ ∧
      (∀ p (t : Icc a b),Φ p t=p.1+Real.sqrt (2*eta) • (p.2 t-p.2 ⟨a,le_rfl,hab⟩)+
        ∫ r in a..(t:ℝ),reverseDrift prior eta r (forcingExtension hab (Φ p) r)) ∧
      (∀ p (Y : VectorPath a b ι),
        (∀ t : Icc a b,Y t=p.1+Real.sqrt (2*eta) • (p.2 t-p.2 ⟨a,le_rfl,hab⟩)+
          ∫ r in a..(t:ℝ),reverseDrift prior eta r (forcingExtension hab Y r)) → Y=Φ p) ∧
      ∀ t : Icc a b,
        ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)).map (fun p => Φ p t)=
          Channel.outputLaw prior t := by
  refine ⟨posteriorMean_joint_regular prior (memLp_prior_of_nn_moment prior hm) a b,
    reverseSolutionPath prior hD hm heta hab,
    measurable_reverseSolutionPath prior hD hm heta hab,
    reverseSolutionPath_equation prior hD hm heta hab,?_,
    reverseSolutionPath_eval_law prior hD hm heta hab⟩
  intro p Y hY
  refine (reverseSolutionPath_eq_of_isSolution prior hD hm heta hab p ?_).symm
  intro t
  have h := hY t
  have he : forcingIncrement hab (Real.sqrt (2*eta) • p.2) t =
      Real.sqrt (2*eta) • (p.2 t-p.2 ⟨a,le_rfl,hab⟩) := by
    rw [forcingIncrement_apply,forcingExtension_of_mem hab _ t.2,
      forcingExtension_of_mem hab _ ⟨le_rfl,hab⟩]
    change Real.sqrt (2*eta) • p.2 t-Real.sqrt (2*eta) • p.2 ⟨a,le_rfl,hab⟩=_
    rw [smul_sub]
  rw [he]
  exact h

/-- **Pathwise uniqueness on an arbitrary probability space.**  If `x : Ω → E` and a driver
`W : Ω → VectorPath A B ι` are given on any measure space and `Y` solves the global equation for
almost every `ξ` (continuous path for each `ξ`), then `Y ξ` is the finite-switch path built from
`(x ξ, W ξ)`, almost surely. -/
theorem reverse_diffusion_pathwise_unique (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    {A B : ℝ} (n : ℕ) (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) (strength : Fin n → ℝ) (he : ∀ i,0≤strength i)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (x : Ω → EuclideanSpace ℝ ι)
    (W : Ω → VectorPath A B ι) (Y : Ω → VectorPath (cuts 0) (cuts (Fin.last n)) ι)
    (hY : ∀ᵐ ξ ∂P,IsFiniteSwitchSolution prior n cuts hc hd strength
      (strengthAt cuts strength) (x ξ) (W ξ) (Y ξ)) :
    ∀ᵐ ξ ∂P,Y ξ=finiteReversePath prior hD hm n cuts hc hd strength he (x ξ,W ξ) :=
  hY.mono fun ξ h => finiteReversePath_unique prior hD hm n cuts hc hd strength he (x ξ,W ξ) h

end SqrtDiffusion.Diffusion
