import SqrtDiffusion.Algorithm.V3ComparisonRun
import SqrtDiffusion.Algorithm.V3Grid

/-! # `cor:first-exception` (Claim C): the first exception under the comparison process

`top_down_proof.tex`, Section 6.1; `docs/implementation/V3-comparison.md`.

The first exception occurs during some local step, on an interval of the grid that the comparison process reaches.
For a potential interval `I` the per-step results of the approximate-score layer (`DirApproxV3KLMeasurableMain`,
`DirApproxV3KLBoundaryStep`) bound the probability of the per-step exceptional set `ex_I ⊆ (starting point) × (fresh
seeds)` against every finite measure of starting points dominated by `q_{s_I}`: `StepBound`.

* `firstException_le_sum`: if the first exception is contained in the union, over the potential intervals `I` of a
  finite family, of `reach_I ∩ {(start_I, seeds_I) ∈ ex_I}`, the restricted measure of starting points on `reach_I`
  is dominated by `q_{s_I}` (`eq:restricted-start`, `ComparisonRun.restrictedStart_le`) and the seeds are fresh
  (independent of the starting state on `reach_I`: the tests use their own randomness, drawn after the interval is
  reached), then the probability of the first exception is at most `Σ_I b_I`.
* `StepBound.noSeeds`: the boundary steps have no seeds.
* Counting (`coarse_sum_le`, `potential_sum_le`): with the numbers of potential intervals of `V3Grid` (at most
  `L_u/h` coarse intervals of each depth `h = h_c/2^i`, at most `V3Grid.boundaryCount` boundary intervals), the sum
  of the per-step bounds is at most
  `D L_u α + (D L_u/h_f) a + N_b b_b` with `D = V3Grid.fineDepth` and `b(h) = α h + a`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace SqrtDiffusion.Algorithm.V3Comparison

section Union

variable {E : Type*} [MeasurableSpace E]

/-- The per-step bound of a potential interval with starting time `s`: for every finite measure `μ ≤ q_s` of starting
points with `μ(univ) ≤ 1`, the product of `μ` with the seed law `ν` gives the exceptional set `ex` mass at most `b`.
It is the form of `dirKLMsException_measurable_and_prob_le` (coarse) and `boundary_step_approx` (boundary). -/
def StepBound {Sd : Type*} [MeasurableSpace Sd] (q : ℝ → Measure E) (s : ℝ) (ν : Measure Sd)
    (ex : Set (E × Sd)) (b : ℝ≥0∞) : Prop :=
  ∀ μ : Measure E, IsFiniteMeasure μ → μ ≤ q s → μ Set.univ ≤ 1 → (μ.prod ν) ex ≤ b

/-- A boundary step has no seeds: the bound on `μ(ex)` is a `StepBound` for the trivial seed space. -/
theorem StepBound.noSeeds (q : ℝ → Measure E) (s : ℝ) (ex : Set E) (b : ℝ≥0∞)
    (h : ∀ μ : Measure E, IsFiniteMeasure μ → μ ≤ q s → μ Set.univ ≤ 1 → μ ex ≤ b) :
    StepBound (Sd := PUnit) q s (Measure.dirac PUnit.unit) (ex ×ˢ Set.univ) b := by
  intro μ hf hμ hμ1
  rw [Measure.prod_prod, measure_univ, mul_one]
  exact h μ hf hμ hμ1

variable {Ω : Type*} [MeasurableSpace Ω] (Pc : Measure Ω) (q : ℝ → Measure E)
variable {ι : Type*} {Sd : ι → Type*} [∀ I, MeasurableSpace (Sd I)]

/-- **`cor:first-exception`, the union bound.**  See the module header. -/
theorem firstException_le_sum (𝓘 : Finset ι) (s : ι → ℝ) (reach : ι → Set Ω)
    (st : ι → Ω → E) (hst : ∀ I, Measurable (st I))
    (sd : (I : ι) → Ω → Sd I) (hsd : ∀ I, Measurable (sd I)) (ν : (I : ι) → Measure (Sd I))
    (ex : (I : ι) → Set (E × Sd I)) (b : ι → ℝ≥0∞)
    (hq : ∀ u, q u Set.univ ≤ 1)
    (hstart : ∀ I ∈ 𝓘, (Pc.restrict (reach I)).map (st I) ≤ q (s I))
    (hfresh : ∀ I ∈ 𝓘, (Pc.restrict (reach I)).map (fun x => (st I x, sd I x)) =
      ((Pc.restrict (reach I)).map (st I)).prod (ν I))
    (hb : ∀ I ∈ 𝓘, StepBound q (s I) (ν I) (ex I) (b I))
    (FE : Set Ω) (hFE : FE ⊆ ⋃ I ∈ 𝓘, reach I ∩ {x | (st I x, sd I x) ∈ ex I}) :
    Pc FE ≤ ∑ I ∈ 𝓘, b I := by
  refine (measure_mono hFE).trans ((measure_biUnion_finset_le 𝓘 _).trans (Finset.sum_le_sum ?_))
  intro I hI
  have hm : Measurable (fun x => (st I x, sd I x)) := (hst I).prodMk (hsd I)
  have e1 : Pc (reach I ∩ {x | (st I x, sd I x) ∈ ex I}) ≤
      ((Pc.restrict (reach I)).map (fun x => (st I x, sd I x))) (ex I) := by
    calc Pc (reach I ∩ {x | (st I x, sd I x) ∈ ex I})
        = Pc ((fun x => (st I x, sd I x)) ⁻¹' ex I ∩ reach I) := by rw [Set.inter_comm]; rfl
      _ ≤ (Pc.restrict (reach I)) ((fun x => (st I x, sd I x)) ⁻¹' ex I) :=
          Measure.le_restrict_apply _ _
      _ ≤ _ := Measure.le_map_apply hm.aemeasurable _
  refine e1.trans ?_
  rw [hfresh I hI]
  have hfin : IsFiniteMeasure ((Pc.restrict (reach I)).map (st I)) := by
    have : IsFiniteMeasure (q (s I)) := ⟨lt_of_le_of_lt (hq _) ENNReal.one_lt_top⟩
    exact isFiniteMeasure_of_le (q (s I)) (hstart I hI)
  exact hb I hI _ hfin (hstart I hI) ((Measure.le_iff'.1 (hstart I hI) Set.univ).trans (hq _))

end Union

/-! ### Counting the potential intervals -/

section Counting

open SqrtDiffusion.Algorithm

variable (G : V3Grid)

/-- At depth `i < D` the `≤ L_u/h_i` coarse intervals contribute at most `L_u α + (L_u/h_f) a`,
`b(h) = α h + a`. -/
theorem depth_sum_le {α a : ℝ} (hα : 0 ≤ α) (ha : 0 ≤ a) {i : ℕ} (hi : i < G.fineDepth) :
    ((G.rootCount * 2 ^ i : ℕ) : ℝ) * (α * G.mesh i + a) ≤ G.span * α + G.span / G.hF * a := by
  have hm := G.mesh_pos i
  have hFp := G.hF_pos
  have hF := (G.lt_fineDepth_iff i).1 hi
  have hc := G.coarse_depth_count_le i
  have hb : 0 ≤ α * G.mesh i + a := by positivity
  calc ((G.rootCount * 2 ^ i : ℕ) : ℝ) * (α * G.mesh i + a)
      ≤ G.span / G.mesh i * (α * G.mesh i + a) := mul_le_mul_of_nonneg_right hc hb
    _ = G.span * α + G.span / G.mesh i * a := by field_simp
    _ ≤ G.span * α + G.span / G.hF * a := by
        gcongr
        exact G.span_pos.le

/-- The sum of `b(h_i) = α h_i + a` over the coarse potential intervals. -/
theorem coarse_sum_le {α a : ℝ} (hα : 0 ≤ α) (ha : 0 ≤ a) :
    ∑ p ∈ G.coarse, (α * G.mesh p.1 + a) ≤
      G.fineDepth * (G.span * α) + G.fineDepth * (G.span / G.hF * a) := by
  have e : ∑ p ∈ G.coarse, (α * G.mesh p.1 + a) =
      ∑ i ∈ range G.fineDepth, ((G.rootCount * 2 ^ i : ℕ) : ℝ) * (α * G.mesh i + a) := by
    unfold V3Grid.coarse
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [e]
  calc ∑ i ∈ range G.fineDepth, ((G.rootCount * 2 ^ i : ℕ) : ℝ) * (α * G.mesh i + a)
      ≤ ∑ _i ∈ range G.fineDepth, (G.span * α + G.span / G.hF * a) :=
        Finset.sum_le_sum (fun i hi => depth_sum_le G hα ha (Finset.mem_range.1 hi))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring


/-- The coarse part of `potential_sum_le`, as an extended non-negative real. -/
theorem coarse_ofReal_sum_le {α a : ℝ} (hα : 0 ≤ α) (ha : 0 ≤ a) :
    ∑ p ∈ G.coarse, ENNReal.ofReal (α * G.mesh p.1 + a) ≤
      ENNReal.ofReal (G.fineDepth * (G.span * α) + G.fineDepth * (G.span / G.hF * a)) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => by
    have := G.mesh_pos p.1
    positivity)]
  exact ENNReal.ofReal_le_ofReal (coarse_sum_le G hα ha)

/-- The boundary part: `N_b` intervals with the bound `b_b`. -/
theorem boundary_ofReal_sum {bb : ℝ} :
    ∑ _j ∈ range G.boundaryCount, ENNReal.ofReal bb = ENNReal.ofReal (G.boundaryCount * bb) := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-- **The sum of the per-step bounds over all potential intervals** (coarse intervals with the bound
`α h + a`, boundary intervals with the bound `b_b`), as an extended non-negative real. -/
theorem potential_sum_le {α a bb : ℝ} (hα : 0 ≤ α) (ha : 0 ≤ a) (hbb : 0 ≤ bb) :
    ∑ I ∈ G.coarse.disjSum (range G.boundaryCount),
        Sum.elim (fun p : Σ _ : ℕ, ℕ => ENNReal.ofReal (α * G.mesh p.1 + a))
          (fun _ : ℕ => ENNReal.ofReal bb) I ≤
      ENNReal.ofReal (G.fineDepth * (G.span * α) + G.fineDepth * (G.span / G.hF * a) +
        G.boundaryCount * bb) := by
  rw [Finset.sum_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : ∑ p ∈ G.coarse, ENNReal.ofReal (α * G.mesh p.1 + a) =
      ENNReal.ofReal (∑ p ∈ G.coarse, (α * G.mesh p.1 + a)) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro p _
    have := G.mesh_pos p.1
    positivity
  rw [h1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (Finset.sum_nonneg (fun p _ => by
      have := G.mesh_pos p.1
      positivity)) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by have := coarse_sum_le G hα ha; linarith)

/-- The starting time of a boundary interval is before `u_max`. -/
theorem boundaryPiece_left_lt {b : ℕ} (hb : b < G.boundaryCount) :
    (G.boundaryPiece b).left < G.uMax := by
  have h1 : (b : ℝ) < G.termLength / G.hF := Nat.lt_ceil.1 hb
  have h2 := (lt_div_iff₀ G.hF_pos).1 h1
  unfold V3Grid.termLength at h2
  unfold V3Grid.boundaryPiece
  simp only
  linarith

end Counting

end SqrtDiffusion.Algorithm.V3Comparison
