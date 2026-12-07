import SqrtDiffusion.Diffusion.ReverseChannelMarginals

/-! # `lem:reverse-diffusion` with a piecewise-constant strength (two pieces)

`top_down_proof.tex`, Section 2 (*The reverse diffusion*) and Section 4.1; `docs/implementation/V3-comparison.md`.

The existing constructed reverse path (`Diffusion.reverseSolutionPath`) has a fixed strength `η` on one
interval `[a, b]`, and `Diffusion.reverseSolutionPath_eval_law` shows that its value at every deterministic time
has the law `q_t = Channel.outputLaw prior t` when it starts from `q_a`.  The deterministic strength of the
sampler of `top_down_proof.tex` (Section 3.1) takes two values: `η` on the root intervals (before the terminal
region) and `η_b = 1/2` on the boundary intervals.  We restart the path at the switching time `c` with the
independent noise on `[c, b]`:

* the probability space is `((E × VectorPath a c) × VectorPath c b)` with the product of the initial law `q_a` and
  the two Brownian laws;
* `piecewiseDiffusion` follows `reverseSolutionPath` with strength `η₁` up to time `c` and with strength `η₂`
  afterwards, started at the value at time `c` and driven by the second noise;
* `piecewiseDiffusion_eval_law`: its value at every deterministic time `u ∈ [a, b]` has law `q_u`.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.V3Comparison
open MeasureTheory ProbabilityTheory Diffusion Diffusion.Brownian Set
open scoped ENNReal

variable {ι : Type*} [Fintype ι] {D eta₁ eta₂ a c b : ℝ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta₁ : 0 ≤ eta₁) (heta₂ : 0 ≤ eta₂) (hac : a ≤ c) (hcb : c ≤ b)

/-- The probability space: initial state, noise on `[a, c]`, independent noise on `[c, b]`. -/
abbrev PiecewiseSpace (a c b : ℝ) (ι : Type*) [Fintype ι] :=
  (EuclideanSpace ℝ ι × VectorPath a c ι) × VectorPath c b ι

/-- Its law: `q_a ⊗ Wiener ⊗ Wiener`. -/
def piecewiseLaw : Measure (PiecewiseSpace a c b ι) :=
  (((Channel.outputLaw prior a).prod (vectorPathLaw hac ι)).prod (vectorPathLaw hcb ι))

instance : IsProbabilityMeasure (piecewiseLaw prior hac hcb) := by
  unfold piecewiseLaw
  infer_instance

/-- The state at time `c`: the exact solution with strength `η₁` on `[a, c]`. -/
def piecewiseState (p : PiecewiseSpace a c b ι) : EuclideanSpace ℝ ι :=
  reverseSolutionPath prior hD hm heta₁ hac p.1 ⟨c, hac, le_rfl⟩

/-- The exact diffusion with strength `η₁` on `[a, c]` and `η₂` on `[c, b]`. -/
def piecewiseDiffusion (u : Icc a b) (p : PiecewiseSpace a c b ι) : EuclideanSpace ℝ ι :=
  if hu : (u : ℝ) ≤ c then reverseSolutionPath prior hD hm heta₁ hac p.1 ⟨u, u.2.1, hu⟩
  else reverseSolutionPath prior hD hm heta₂ hcb (piecewiseState prior hD hm heta₁ hac p, p.2)
    ⟨u, (not_le.mp hu).le, u.2.2⟩

theorem measurable_piecewiseState : Measurable (piecewiseState (b := b) prior hD hm heta₁ hac) :=
  (measurable_reverseSolutionPath_eval prior hD hm heta₁ hac ⟨c, hac, le_rfl⟩).comp measurable_fst

theorem measurable_piecewiseDiffusion (u : Icc a b) :
    Measurable (piecewiseDiffusion prior hD hm heta₁ heta₂ hac hcb u) := by
  unfold piecewiseDiffusion
  by_cases hu : (u : ℝ) ≤ c
  · simp only [hu, dite_true]
    exact (measurable_reverseSolutionPath_eval prior hD hm heta₁ hac ⟨u, u.2.1, hu⟩).comp
      measurable_fst
  · simp only [hu, dite_false]
    exact (measurable_reverseSolutionPath_eval prior hD hm heta₂ hcb
      ⟨u, (not_le.mp hu).le, u.2.2⟩).comp
      ((measurable_piecewiseState (b := b) prior hD hm heta₁ hac).prodMk measurable_snd)

/-- The state at time `c` has law `q_c`, independently of the second noise. -/
theorem piecewiseLaw_map_state_noise :
    (piecewiseLaw prior hac hcb).map (fun p => (piecewiseState prior hD hm heta₁ hac p, p.2)) =
      (Channel.outputLaw prior c).prod (vectorPathLaw hcb ι) := by
  unfold piecewiseLaw
  have h1 : Measurable (fun p : EuclideanSpace ℝ ι × VectorPath a c ι =>
      reverseSolutionPath prior hD hm heta₁ hac p ⟨c, hac, le_rfl⟩) :=
    measurable_reverseSolutionPath_eval prior hD hm heta₁ hac ⟨c, hac, le_rfl⟩
  have h := Measure.map_prod_map ((Channel.outputLaw prior a).prod (vectorPathLaw hac ι))
    (vectorPathLaw hcb ι) h1 measurable_id
  rw [Measure.map_id, reverseSolutionPath_eval_law prior hD hm heta₁ hac ⟨c, hac, le_rfl⟩] at h
  exact h.symm

/-- **`lem:reverse-diffusion` for the piecewise-constant strength**: started from `q_a`, the exact diffusion with
strength `η₁` on `[a, c]` and `η₂` on `[c, b]` has law `q_u` at every deterministic time `u ∈ [a, b]`. -/
theorem piecewiseDiffusion_eval_law (u : Icc a b) :
    (piecewiseLaw prior hac hcb).map (piecewiseDiffusion prior hD hm heta₁ heta₂ hac hcb u) =
      Channel.outputLaw prior u := by
  unfold piecewiseDiffusion
  by_cases hu : (u : ℝ) ≤ c
  · simp only [hu, dite_true]
    unfold piecewiseLaw
    have h1 := measurable_reverseSolutionPath_eval prior hD hm heta₁ hac ⟨u, u.2.1, hu⟩
    change (((Channel.outputLaw prior a).prod (vectorPathLaw hac ι)).prod (vectorPathLaw hcb ι)).map
      ((fun p => reverseSolutionPath prior hD hm heta₁ hac p ⟨u, u.2.1, hu⟩) ∘ Prod.fst) = _
    rw [← Measure.map_map h1 measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    exact reverseSolutionPath_eval_law prior hD hm heta₁ hac ⟨u, u.2.1, hu⟩
  · simp only [hu, dite_false]
    have h2 := measurable_reverseSolutionPath_eval prior hD hm heta₂ hcb
      ⟨u, (not_le.mp hu).le, u.2.2⟩
    have hF : Measurable (fun p : PiecewiseSpace a c b ι =>
        (piecewiseState prior hD hm heta₁ hac p, p.2)) :=
      (measurable_piecewiseState (b := b) prior hD hm heta₁ hac).prodMk measurable_snd
    change (piecewiseLaw prior hac hcb).map ((fun q => reverseSolutionPath prior hD hm heta₂ hcb q
      ⟨u, (not_le.mp hu).le, u.2.2⟩) ∘ (fun p : PiecewiseSpace a c b ι =>
        (piecewiseState prior hD hm heta₁ hac p, p.2))) = _
    rw [← Measure.map_map h2 hF, piecewiseLaw_map_state_noise prior hD hm heta₁ hac hcb]
    exact reverseSolutionPath_eval_law prior hD hm heta₂ hcb ⟨u, (not_le.mp hu).le, u.2.2⟩

end SqrtDiffusion.Algorithm.V3Comparison
