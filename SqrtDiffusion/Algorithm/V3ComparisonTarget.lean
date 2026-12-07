import SqrtDiffusion.Algorithm.V3ComparisonRun
import SqrtDiffusion.Algorithm.V3ComparisonDiffusion
import SqrtDiffusion.Channel.Posterior

/-! # The target `π_δ` and the exact diffusion of the comparison process

`top_down_proof.tex`, Section 2 and Section 4.1.

* `scaled_channel`: with `u_max = -½ log δ` (`√δ e^{u_max} = 1`) the law `q_{u_max}`, scaled by `√δ`, is the smoothed
  target `π_δ = law(X₀ + √δ G)` (the normalization of Section 2: *`x ∼ q_u` iff `√t x ∼ π_t`*).
* `ComparisonRun.output_law`: the output `√δ · state_n` of the comparison process has law `π_δ`
  (the conclusion of `lem:comparison-exact`).
* `piecewiseZ`, `piecewiseZ_law`: the exact diffusion with the two-valued strength of the sampler
  (`piecewiseDiffusion`) has the marginals `q_u` required by `ComparisonRun.Z_law` for every `u ∈ [a, b]`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder

namespace SqrtDiffusion.Algorithm.V3Comparison

section Target

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem sqrt_mul_exp_eq_of_uMax (δ : ℝ) (hδ : 0 < δ) :
    Real.sqrt δ * Real.exp (-Real.log δ / 2) = 1 := by
  have h : Real.sqrt δ = Real.exp (Real.log δ / 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq hδ.le (Real.exp_pos _).le, ← Real.exp_add]
    rw [show Real.log δ / 2 + Real.log δ / 2 = Real.log δ by ring, Real.exp_log hδ]
  rw [h, ← Real.exp_add]
  rw [show Real.log δ / 2 + -Real.log δ / 2 = 0 by ring, Real.exp_zero]

/-- `√δ · q_{u_max} = π_δ` when `√δ e^{u_max} = 1`. -/
theorem scaled_channel (prior : Measure (EuclideanSpace ℝ ι)) (δ uMax : ℝ)
    (h : Real.sqrt δ * Real.exp uMax = 1) :
    (Channel.outputLaw prior uMax).map (fun z => Real.sqrt δ • z) =
      (prior.prod (stdGaussian (EuclideanSpace ℝ ι))).map (fun q => q.1 + Real.sqrt δ • q.2) := by
  unfold Channel.outputLaw Channel.scaledOutput
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext q
  simp only [Function.comp_apply, smul_add, smul_smul, h, one_smul]

end Target

namespace ComparisonRun

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure (Π i : Iic 0, X i)} [IsProbabilityMeasure μ]
  {η : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))} [∀ i, IsMarkovKernel (η i)] {n : ℕ}
  {prior : Measure (EuclideanSpace ℝ ι)} {uMin uMax : ℝ}

/-- **`lem:comparison-exact`, the output law**: the output `√δ · state_n` of the comparison process has law `π_δ`. -/
theorem output_law (R : ComparisonRun P (Channel.outputLaw prior) uMin uMax μ η n) (δ : ℝ)
    (h : Real.sqrt δ * Real.exp uMax = 1) (hn : 1 ≤ n) (humax : uMin ≤ uMax) :
    (finiteHistoryLaw μ η n).map (fun x => Real.sqrt δ • R.state n x) =
      (prior.prod (stdGaussian (EuclideanSpace ℝ ι))).map (fun q => q.1 + Real.sqrt δ • q.2) := by
  rw [← scaled_channel prior δ uMax h, ← R.terminal_law hn humax,
    Measure.map_map (by fun_prop) (R.measurable_state n)]
  rfl

end ComparisonRun

section Piecewise

open SqrtDiffusion.Diffusion

variable {ι : Type*} [Fintype ι] {D eta₁ eta₂ a c b : ℝ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta₁ : 0 ≤ eta₁) (heta₂ : 0 ≤ eta₂) (hac : a ≤ c) (hcb : c ≤ b)

/-- The exact diffusion with the two-valued strength, as a family indexed by all real times (zero outside `[a, b]`). -/
def piecewiseZ (u : ℝ) (p : PiecewiseSpace a c b ι) : EuclideanSpace ℝ ι :=
  if h : u ∈ Set.Icc a b then piecewiseDiffusion prior hD hm heta₁ heta₂ hac hcb ⟨u, h⟩ p else 0

/-- **The field `ComparisonRun.Z_law`** for the exact diffusion with strength `η₁` on `[a, c]` and `η₂` on `[c, b]`:
`law(Z_u) = q_u` for every `u ∈ [a, b]` (`Diffusion.reverseSolutionPath_eval_law`, `piecewiseDiffusion_eval_law`). -/
theorem piecewiseZ_law {u : ℝ} (hu : u ∈ Set.Icc a b) :
    (piecewiseLaw prior hac hcb).map (piecewiseZ prior hD hm heta₁ heta₂ hac hcb u) =
      Channel.outputLaw prior u := by
  have e : piecewiseZ prior hD hm heta₁ heta₂ hac hcb u =
      piecewiseDiffusion prior hD hm heta₁ heta₂ hac hcb ⟨u, hu⟩ := by
    funext p
    simp [piecewiseZ, hu]
  rw [e]
  exact piecewiseDiffusion_eval_law prior hD hm heta₁ heta₂ hac hcb ⟨u, hu⟩

/-- **The field `ComparisonRun.measurable_Z`**: the exact diffusion is jointly measurable in (time, sample); the paths are
continuous (`continuous_eval` on `C(Icc, E)`, second countable). -/
theorem measurable_piecewiseZ :
    Measurable (fun q : ℝ × PiecewiseSpace a c b ι =>
      piecewiseZ prior hD hm heta₁ heta₂ hac hcb q.1 q.2) := by
  have hab : a ≤ b := hac.trans hcb
  have hev₁ : Measurable (fun q : ℝ × PiecewiseSpace a c b ι =>
      (reverseSolutionPath prior hD hm heta₁ hac q.2.1) (Set.projIcc a c hac q.1)) :=
    continuous_eval.measurable.comp (((measurable_reverseSolutionPath prior hD hm heta₁ hac).comp
      (measurable_fst.comp measurable_snd)).prodMk
      ((continuous_projIcc (h := hac)).measurable.comp measurable_fst))
  have hev₂ : Measurable (fun q : ℝ × PiecewiseSpace a c b ι =>
      (reverseSolutionPath prior hD hm heta₂ hcb
        (piecewiseState prior hD hm heta₁ hac q.2, q.2.2)) (Set.projIcc c b hcb q.1)) :=
    continuous_eval.measurable.comp (((measurable_reverseSolutionPath prior hD hm heta₂ hcb).comp
      (((measurable_piecewiseState (b := b) prior hD hm heta₁ hac).comp measurable_snd).prodMk
        (measurable_snd.comp measurable_snd))).prodMk
      ((continuous_projIcc (h := hcb)).measurable.comp measurable_fst))
  have hfun : (fun q : ℝ × PiecewiseSpace a c b ι =>
      piecewiseZ prior hD hm heta₁ heta₂ hac hcb q.1 q.2) =
      fun q => if q.1 ∈ Set.Icc a b then (if q.1 ≤ c then
        (reverseSolutionPath prior hD hm heta₁ hac q.2.1) (Set.projIcc a c hac q.1) else
        (reverseSolutionPath prior hD hm heta₂ hcb
          (piecewiseState prior hD hm heta₁ hac q.2, q.2.2)) (Set.projIcc c b hcb q.1)) else 0 := by
    funext q
    by_cases hu : q.1 ∈ Set.Icc a b
    · by_cases hc : q.1 ≤ c
      · have hu' : q.1 ∈ Set.Icc a c := ⟨hu.1, hc⟩
        simp only [piecewiseZ, piecewiseDiffusion, hu, hc, dite_true, ite_true,
          Set.projIcc_of_mem hac hu']
      · have hu' : q.1 ∈ Set.Icc c b := ⟨(not_le.1 hc).le, hu.2⟩
        simp only [piecewiseZ, piecewiseDiffusion, hu, hc, dite_true, dite_false, ite_true, ite_false,
          Set.projIcc_of_mem hcb hu']
    · simp only [piecewiseZ, hu, dite_false, ite_false]
  rw [hfun]
  exact Measurable.ite (measurable_fst measurableSet_Icc) (Measurable.ite
    (measurable_fst measurableSet_Iic) hev₁ hev₂) measurable_const

end Piecewise

end SqrtDiffusion.Algorithm.V3Comparison
