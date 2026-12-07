import SqrtDiffusion.Simulation.PhysicalBlock.PhysicalGrid
import SqrtDiffusion.Simulation.PhysicalBlock.BlockKernel
import SqrtDiffusion.Algorithm.Execution.CorrectorGridHistoryRenyi

/-!
# Composition of the equal-physical-block local steps

Frozen source `top_down_proof.tex`, SHA256
491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f,
`thm:bounded-drift` (line 387) and `app:bounded` (line 2625): the sampler
partitions the *physical* window `[0, h]` into `k` equal blocks. The existing
composition (`SqrtDiffusion.Algorithm.V3General.bounded_drift_general`)
subdivides the transformed Brownian clock instead.

This file freezes the composition interface for the physical partition.

* `physBlockStepKernel` is the physical analogue of
  `SqrtDiffusion.Simulation.OneCoin.subdivisionStepKernel`: one equal physical
  block of length `delta`, run with the re-centred guide `blockGuide`, with the
  retained label and the advanced *physical* clock. Its block length is a
  constant, matching the uniform physical gap `h/k`, so a single kernel
  suffices for the whole composition.
* `physBlockHistory_renyi_le` composes `k` such blocks, **taking the one-block
  order-two Renyi bound as an explicit hypothesis** `hlocal`. The hypothesis is
  stated in the form the local-accuracy chain produces: a bound on the
  conditional law of the next physical state given the physical grid summary
  `physShear ∘ scaledPrefixSummary ∘ prefixObservation` at the physical cut
  `bdClock α (n·h/k)`.

The glue is `physGridSummary_eq` (`PhysicalGrid`), which identifies the
physical grid summary with the retained history observation, followed by
`SqrtDiffusion.Simulation.OneCoin.actualRetainedHistory_renyi_le`.

No local-accuracy claim is made here: `hlocal` is a hypothesis, discharged
elsewhere.
-/

noncomputable section

namespace SqrtDiffusion.Simulation.PhysicalBlock

open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Simulation.OneCoin
  (E equalStepTime SubdivisionState subdivisionStateUpdate measurable_subdivisionStateUpdate
    actualRetainedHistory_renyi_le)

/-! ### One equal physical block as a step kernel on the retained state -/

section Kernel

variable {Λ : Type*} [MeasurableSpace Λ]
variable (d m : ℕ) (f : Λ → ℝ → E d → E d) (eta alpha delta : ℝ) (gamma : Λ → ℝ → E d)

/-- One equal physical block, as a step kernel on the retained state
`SubdivisionState d Λ = (Λ × ℝ) × E d`: the label, the block's absolute
physical starting time and the previous block's endpoint. The block is run with
the re-centred guide `blockGuide`, and the retained physical clock is advanced
by the constant block length `delta`.

Physical analogue of `SqrtDiffusion.Simulation.OneCoin.subdivisionStepKernel`,
which advances the transformed Brownian clock instead. -/
def physBlockStepKernel : Kernel (SubdivisionState d Λ) (SubdivisionState d Λ) :=
  (PhysicalTime.retainedParameterizedKernel d m f eta alpha gamma
      (fun p : SubdivisionState d Λ => p.1.1) (fun p => p.1.2)
      (fun _ => delta) Prod.snd).map
    (subdivisionStateUpdate d (fun _ : Λ => delta))

variable (hf : Measurable (fun p : (Λ × ℝ) × E d => f p.1.1 p.1.2 p.2))
variable (hgamma : Measurable (fun p : Λ × ℝ => gamma p.1 p.2))

include hf hgamma in
theorem physBlockStepKernel_isMarkov :
    IsMarkovKernel (physBlockStepKernel d m f eta alpha delta gamma) := by
  have : IsMarkovKernel (PhysicalTime.retainedParameterizedKernel d m f eta alpha gamma
      (fun p : SubdivisionState d Λ => p.1.1) (fun p => p.1.2)
      (fun _ => delta) Prod.snd) :=
    PhysicalTime.retainedParameterizedKernel_isMarkov d m f eta alpha gamma _ _ _ _
      hf hgamma measurable_fst.fst measurable_fst.snd measurable_const measurable_snd
  exact Kernel.IsMarkovKernel.map _ (measurable_subdivisionStateUpdate d measurable_const)

include hf hgamma in
/-- Each row is the literal physical block output law from the retained
absolute time and endpoint, with the physical clock advanced by `delta`. -/
theorem physBlockStepKernel_apply (p : SubdivisionState d Λ) :
    physBlockStepKernel d m f eta alpha delta gamma p =
      (PhysicalTime.outputLaw d m (fun u y => f p.1.1 (p.1.2 + u) y) eta alpha delta
        (PhysicalTime.blockGuide d alpha (gamma p.1.1) p.1.2 p.2)).map
          (fun y => ((p.1.1, p.1.2 + delta), y)) := by
  rw [physBlockStepKernel,
    Kernel.map_apply _ (measurable_subdivisionStateUpdate d (δ := fun _ : Λ => delta)
      measurable_const),
    PhysicalTime.retainedParameterizedKernel_apply d m f eta alpha gamma
      (fun p : SubdivisionState d Λ => p.1.1) (fun p => p.1.2)
      (fun _ => delta) Prod.snd hf hgamma measurable_fst.fst measurable_fst.snd
      measurable_const measurable_snd,
    Measure.map_map (measurable_subdivisionStateUpdate d (δ := fun _ : Λ => delta)
      measurable_const) measurable_prodMk_left]
  rfl

end Kernel

/-! ### Composition over the `k` equal physical blocks -/

section Composition

variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]

/-- **Lemma 2 (composition skeleton).** Given the one-block order-two Renyi
bound `hlocal` for every one of the `k` equal physical blocks of `[0, hwin]`,
the law of the retained physical history of the tilt is controlled by the
`k`-fold composition of the sampler's step kernel `K`, with the errors added.

`hlocal` is stated at the physical grid summary
`physShear ∘ (scaledPrefixSummary ∘ prefixObservation)` over the physical cut
`bdClock α (n·hwin/k)`; the bridge to the retained history observation is
`physGridSummary_eq`. The sampler's physical gaps are the constant `hwin/k`, so
a single kernel `K` carries the whole composition. -/
theorem physBlockHistory_renyi_le
    {α hwin B η : ℝ} (hα : 0 ≤ α) (hhw : 0 ≤ hwin) (hB : bdClock α hwin ≤ B)
    {γ : H → ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : Measurable (fun p : H × ℝ => γ p.1 p.2))
    (ν : Measure (H × VectorPath 0 B (Fin d))) [IsProbabilityMeasure ν]
    (K : Kernel (SubdivisionState d H) (SubdivisionState d H)) [IsMarkovKernel K]
    (ε : ℕ → ℝ) (k : ℕ)
    (hlocal : ∀ n < k,
      let obs := physShear γ α hwin k n ∘
        (scaledPrefixSummary (H := H) (d := d) (physCut hα hhw hB k n)
            (Real.sqrt (2 * η)) (physPastTimes hα hhw hB k n) ∘
          prefixObservation (physCut hα hhw hB k n))
      let endpoint := fun v : H × VectorPath 0 B (Fin d) =>
        ((v.1, equalStepTime hwin k (n + 1)),
          bdPhysState hα hhw hB γ η v (equalStepTime hwin k (n + 1)))
      ∀ᵐ a ∂ν.map obs,
        let P := (condDistrib endpoint obs ν) a
        let S := K ((a.1, equalStepTime hwin k n), a.2 (Fin.last n))
        P ≪ S ∧ Integrable (fun b => ((P.rnDeriv S b).toReal) ^ 2) S ∧
          Real.log (∫ b, ((P.rnDeriv S b).toReal) ^ 2 ∂S) ≤ ε n) :
    let state := fun (i : ℕ) (v : H × VectorPath 0 B (Fin d)) =>
      bdPhysState hα hhw hB γ η v (equalStepTime hwin k i)
    let Y := fun (i : ℕ) (v : H × VectorPath 0 B (Fin d)) =>
      ((v.1, equalStepTime hwin k i), state i v)
    let P := ν.map (SqrtDiffusion.observedHistory Y k)
    let μ₀ := ν.map (SqrtDiffusion.observedHistory Y 0)
    let rows := fun (n : ℕ) => K.comap
      (fun a : (i : Finset.Iic n) → SubdivisionState d H =>
        a ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)
    let S := SqrtDiffusion.finiteHistoryLaw
      (X := fun _ => SubdivisionState d H) μ₀ rows k
    P ≪ S ∧ Integrable (fun a => ((P.rnDeriv S a).toReal) ^ 2) S ∧
      Real.log (∫ a, ((P.rnDeriv S a).toReal) ^ 2 ∂S) ≤ ∑ i ∈ Finset.range k, ε i := by
  refine actualRetainedHistory_renyi_le ν (Prod.fst) (fun i v =>
      bdPhysState hα hhw hB γ η v (equalStepTime hwin k i)) (equalStepTime hwin k)
    measurable_fst
    (fun i => measurable_bdPhysState hα hhw hB hγ η (equalStepTime hwin k i)) K ε k ?_
  intro n hn
  have hsum := physGridSummary_eq (H := H) (d := d) hα hhw hB γ η k n
  have hb := hlocal n hn
  simp only at hb ⊢
  rw [← hsum]
  exact hb

/-- The equal-physical-block instantiation of `physBlockHistory_renyi_le`: the
sampler is the single step kernel `physBlockStepKernel` of constant block
length `hwin/k`, which advances the retained physical clock from
`equalStepTime hwin k n` to `equalStepTime hwin k (n+1)`. -/
theorem physBlockHistory_renyi_le_stepKernel
    {α hwin B η eta : ℝ} (hα : 0 ≤ α) (hhw : 0 ≤ hwin) (hB : bdClock α hwin ≤ B)
    {γ : H → ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : Measurable (fun p : H × ℝ => γ p.1 p.2))
    {f : H → ℝ → E d → E d}
    (hf : Measurable (fun p : (H × ℝ) × E d => f p.1.1 p.1.2 p.2))
    {gamma : H → ℝ → E d}
    (hgamma : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (ν : Measure (H × VectorPath 0 B (Fin d))) [IsProbabilityMeasure ν]
    (m : ℕ) (ε : ℕ → ℝ) (k : ℕ)
    (hlocal : ∀ n < k,
      let obs := physShear γ α hwin k n ∘
        (scaledPrefixSummary (H := H) (d := d) (physCut hα hhw hB k n)
            (Real.sqrt (2 * η)) (physPastTimes hα hhw hB k n) ∘
          prefixObservation (physCut hα hhw hB k n))
      let endpoint := fun v : H × VectorPath 0 B (Fin d) =>
        ((v.1, equalStepTime hwin k (n + 1)),
          bdPhysState hα hhw hB γ η v (equalStepTime hwin k (n + 1)))
      ∀ᵐ a ∂ν.map obs,
        let P := (condDistrib endpoint obs ν) a
        let S := physBlockStepKernel d m f eta α (hwin / (k : ℝ)) gamma
          ((a.1, equalStepTime hwin k n), a.2 (Fin.last n))
        P ≪ S ∧ Integrable (fun b => ((P.rnDeriv S b).toReal) ^ 2) S ∧
          Real.log (∫ b, ((P.rnDeriv S b).toReal) ^ 2 ∂S) ≤ ε n) :
    let K := physBlockStepKernel d m f eta α (hwin / (k : ℝ)) gamma
    let state := fun (i : ℕ) (v : H × VectorPath 0 B (Fin d)) =>
      bdPhysState hα hhw hB γ η v (equalStepTime hwin k i)
    let Y := fun (i : ℕ) (v : H × VectorPath 0 B (Fin d)) =>
      ((v.1, equalStepTime hwin k i), state i v)
    let P := ν.map (SqrtDiffusion.observedHistory Y k)
    let μ₀ := ν.map (SqrtDiffusion.observedHistory Y 0)
    let rows := fun (n : ℕ) => K.comap
      (fun a : (i : Finset.Iic n) → SubdivisionState d H =>
        a ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)
    let S := SqrtDiffusion.finiteHistoryLaw
      (X := fun _ => SubdivisionState d H) μ₀ rows k
    P ≪ S ∧ Integrable (fun a => ((P.rnDeriv S a).toReal) ^ 2) S ∧
      Real.log (∫ a, ((P.rnDeriv S a).toReal) ^ 2 ∂S) ≤ ∑ i ∈ Finset.range k, ε i := by
  have : IsMarkovKernel (physBlockStepKernel d m f eta α (hwin / (k : ℝ)) gamma) :=
    physBlockStepKernel_isMarkov d m f eta α (hwin / (k : ℝ)) gamma hf hgamma
  exact physBlockHistory_renyi_le hα hhw hB hγ ν _ ε k hlocal

/-- The retained physical clock advances along the equal physical grid: one
block of length `hwin/k` carries `equalStepTime hwin k n` to
`equalStepTime hwin k (n+1)`. -/
theorem physBlockStepKernel_advances_grid (hwin : ℝ) (k n : ℕ) :
    equalStepTime hwin k n + hwin / (k : ℝ) = equalStepTime hwin k (n + 1) := by
  simp only [equalStepTime, Nat.cast_add, Nat.cast_one]
  ring

end Composition

end SqrtDiffusion.Simulation.PhysicalBlock

