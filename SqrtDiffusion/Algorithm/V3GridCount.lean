import SqrtDiffusion.Algorithm.V3GridAdaptive
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.Order.Chebyshev

/-! # The second moment of `Q_good`: from `E F_h` and `F_h ≤ L_u/h` to `E (Q_good - W_0)²`

`docs/implementation/V3-grid.md`; `top_down_proof.tex`, proof of `prop:count`, paragraph *The second
moment*.

Let `vf ω p` be the virtual failure at the coarse potential interval `p` (in the document: for the exact
diffusion, a function of the sample point `ω`), with measurable events.  `F_i ω = G.failCount (vf ω) i` is
`𝓕_h`, `h = h_c/2^i`.  The document's bound `eq:virtual-failures` is the hypothesis

  `E 𝓕_h ≤ Λ (a h + ε/h)`     (`Λ = 𝔏₂^C (1+L_u)`, `a = d⋆`, `ε = e^{-c𝔏₁}`),

while `𝓕_h ≤ L_u/h` is deterministic (`V3Grid.failCount_le_span`).  Then `E 𝓕_h² ≤ (L_u/h) E 𝓕_h ≤
Λ L_u (a + ε/h_f²)` for every coarse `h > h_f`, and

  `E (Q_good - W_0)² = 4A² E (Σ_h 𝓕_h)² ≤ 4A² D² Λ L_u (a + ε/h_f²)`,    `D = fineDepth`.

The document uses Minkowski's inequality for the `L²` norm; with the common bound used here the Cauchy-Schwarz
inequality `(Σ_{i<D} F_i)² ≤ D Σ F_i²` gives the same `D²`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open Finset MeasureTheory
open scoped Classical

namespace SqrtDiffusion.Algorithm

namespace V3Grid

variable {Ω : Type*} [MeasurableSpace Ω] (G : V3Grid) (vf : Ω → (Σ _ : ℕ, ℕ) → Prop)

/-- `𝓕_h` as a real random variable. -/
def failRV (i : ℕ) (ω : Ω) : ℝ := (G.failCount (vf ω) i : ℝ)

/-- `Σ_h 𝓕_h` as a real random variable. -/
def failTotalRV (ω : Ω) : ℝ := (G.failTotal (vf ω) : ℝ)

theorem failTotalRV_eq (ω : Ω) : G.failTotalRV vf ω = ∑ i ∈ range G.fineDepth, G.failRV vf i ω := by
  simp [failTotalRV, failRV, failTotal]

theorem failRV_nonneg (i : ℕ) (ω : Ω) : 0 ≤ G.failRV vf i ω := Nat.cast_nonneg _

theorem failRV_le (i : ℕ) (ω : Ω) : G.failRV vf i ω ≤ G.span / G.mesh i :=
  G.failCount_le_span (vf ω) i

theorem measurable_failRV (hmeas : ∀ p, MeasurableSet {ω | vf ω p}) (i : ℕ) :
    Measurable (G.failRV vf i) := by
  have : G.failRV vf i = fun ω => ∑ n ∈ range (G.rootCount * 2 ^ i),
      if vf ω ⟨i, n⟩ then (1 : ℝ) else 0 := by
    funext ω
    unfold failRV failCount
    rw [Finset.natCast_card_filter]
  rw [this]
  exact Finset.measurable_sum _ (fun n _ => Measurable.ite (hmeas _) measurable_const measurable_const)

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem integrable_failRV (hmeas : ∀ p, MeasurableSet {ω | vf ω p}) (i : ℕ) :
    Integrable (G.failRV vf i) μ :=
  Integrable.of_bound (G.measurable_failRV vf hmeas i).aestronglyMeasurable (G.span / G.mesh i)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (G.failRV_nonneg vf i ω)]; exact G.failRV_le vf i ω)

theorem integrable_failRV_sq (hmeas : ∀ p, MeasurableSet {ω | vf ω p}) (i : ℕ) :
    Integrable (fun ω => G.failRV vf i ω ^ 2) μ :=
  Integrable.of_bound ((G.measurable_failRV vf hmeas i).pow_const 2).aestronglyMeasurable
    ((G.span / G.mesh i) ^ 2)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (G.failRV_nonneg vf i ω) (G.failRV_le vf i ω) 2)

/-- `E 𝓕_h² ≤ (L_u/h) E 𝓕_h`: the bound `𝓕_h ≤ L_u/h` and `𝓕_h ≥ 0`. -/
theorem integral_failRV_sq_le (hmeas : ∀ p, MeasurableSet {ω | vf ω p}) (i : ℕ) :
    ∫ ω, G.failRV vf i ω ^ 2 ∂μ ≤ (G.span / G.mesh i) * ∫ ω, G.failRV vf i ω ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono (G.integrable_failRV_sq vf μ hmeas i)
    ((G.integrable_failRV vf μ hmeas i).const_mul _)
  intro ω
  have h0 := G.failRV_nonneg vf i ω
  have h1 := G.failRV_le vf i ω
  show G.failRV vf i ω ^ 2 ≤ G.span / G.mesh i * G.failRV vf i ω
  nlinarith

/-- The hypothesis `eq:virtual-failures` for the coarse length `h_i` gives `E 𝓕_h² ≤ Λ L_u (a + ε/h_f²)`. -/
theorem integral_failRV_sq_le_of_mean (hmeas : ∀ p, MeasurableSet {ω | vf ω p})
    {Λ a ε : ℝ} (hΛ : 0 ≤ Λ) (ha : 0 ≤ a) (hε : 0 ≤ ε) {i : ℕ} (hi : i < G.fineDepth)
    (hE : ∫ ω, G.failRV vf i ω ∂μ ≤ Λ * (a * G.mesh i + ε / G.mesh i)) :
    ∫ ω, G.failRV vf i ω ^ 2 ∂μ ≤ Λ * G.span * (a + ε / G.hF ^ 2) := by
  have hm := G.mesh_pos i
  have hF := (G.lt_fineDepth_iff i).1 hi
  have hs := G.span_pos
  refine (G.integral_failRV_sq_le vf μ hmeas i).trans ?_
  have hnn : 0 ≤ G.span / G.mesh i := by positivity
  refine (mul_le_mul_of_nonneg_left hE hnn).trans ?_
  have h1 : (G.span / G.mesh i) * (Λ * (a * G.mesh i + ε / G.mesh i)) =
      Λ * G.span * (a + ε / G.mesh i ^ 2) := by field_simp
  rw [h1]
  have h2 : ε / G.mesh i ^ 2 ≤ ε / G.hF ^ 2 :=
    div_le_div_of_nonneg_left hε (pow_pos G.hF_pos 2) (pow_le_pow_left₀ G.hF_pos.le hF.le 2)
  have : 0 ≤ Λ * G.span := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) this

/-- **`E (Σ_h 𝓕_h)² ≤ D² · β`** from a common bound `E 𝓕_h² ≤ β` on the coarse lengths. -/
theorem integral_failTotalRV_sq_le (hmeas : ∀ p, MeasurableSet {ω | vf ω p}) {β : ℝ}
    (hβ : ∀ i < G.fineDepth, ∫ ω, G.failRV vf i ω ^ 2 ∂μ ≤ β) :
    ∫ ω, G.failTotalRV vf ω ^ 2 ∂μ ≤ (G.fineDepth : ℝ) ^ 2 * β := by
  have hint : Integrable (fun ω => G.failTotalRV vf ω ^ 2) μ := by
    have : (fun ω => G.failTotalRV vf ω ^ 2) =
        fun ω => (∑ i ∈ range G.fineDepth, G.failRV vf i ω) ^ 2 := by
      funext ω; rw [G.failTotalRV_eq]
    rw [this]
    have hm : Measurable fun ω => ∑ i ∈ range G.fineDepth, G.failRV vf i ω :=
      Finset.measurable_sum _ (fun i _ => G.measurable_failRV vf hmeas i)
    refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable
      ((∑ i ∈ range G.fineDepth, G.span / G.mesh i) ^ 2)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => G.failRV_nonneg vf i ω)
      (Finset.sum_le_sum fun i _ => G.failRV_le vf i ω) 2
  have hsum : Integrable (fun ω => ∑ i ∈ range G.fineDepth, G.failRV vf i ω ^ 2) μ :=
    integrable_finsetSum _ (fun i _ => G.integrable_failRV_sq vf μ hmeas i)
  calc ∫ ω, G.failTotalRV vf ω ^ 2 ∂μ
      ≤ ∫ ω, (G.fineDepth : ℝ) * ∑ i ∈ range G.fineDepth, G.failRV vf i ω ^ 2 ∂μ := by
        apply integral_mono hint (hsum.const_mul _)
        intro ω
        show G.failTotalRV vf ω ^ 2 ≤ _
        rw [G.failTotalRV_eq]
        have := sq_sum_le_card_mul_sum_sq (s := range G.fineDepth) (f := fun i => G.failRV vf i ω)
        simpa using this
    _ = (G.fineDepth : ℝ) * ∑ i ∈ range G.fineDepth, ∫ ω, G.failRV vf i ω ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ (fun i _ => G.integrable_failRV_sq vf μ hmeas i)]
    _ ≤ (G.fineDepth : ℝ) * ((G.fineDepth : ℝ) * β) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc ∑ i ∈ range G.fineDepth, ∫ ω, G.failRV vf i ω ^ 2 ∂μ
            ≤ ∑ _i ∈ range G.fineDepth, β :=
              Finset.sum_le_sum fun i hi => hβ i (mem_range.1 hi)
          _ = (G.fineDepth : ℝ) * β := by simp
    _ = (G.fineDepth : ℝ) ^ 2 * β := by ring

/-- `Q_good - W_0 = 2 A_loc Σ_h 𝓕_h`. -/
theorem Qgood_sub_W0 (A : ℝ) (ω : Ω) :
    G.Qgood A (vf ω) - G.W0 A = 2 * A * G.failTotalRV vf ω := by
  unfold Qgood failTotalRV; ring

/-- **`E (Q_good - W_0)² ≤ 4 A_loc² D² Λ L_u (a + ε/h_f²)`**, from the bound `E 𝓕_h ≤ Λ (a h + ε/h)` on every
coarse length. -/
theorem integral_Qgood_sub_W0_sq_le (hmeas : ∀ p, MeasurableSet {ω | vf ω p}) (A : ℝ)
    {Λ a ε : ℝ} (hΛ : 0 ≤ Λ) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hE : ∀ i < G.fineDepth, ∫ ω, G.failRV vf i ω ∂μ ≤ Λ * (a * G.mesh i + ε / G.mesh i)) :
    ∫ ω, (G.Qgood A (vf ω) - G.W0 A) ^ 2 ∂μ ≤
      4 * A ^ 2 * ((G.fineDepth : ℝ) ^ 2 * (Λ * G.span * (a + ε / G.hF ^ 2))) := by
  have h := G.integral_failTotalRV_sq_le vf μ hmeas
    (β := Λ * G.span * (a + ε / G.hF ^ 2))
    (fun i hi => G.integral_failRV_sq_le_of_mean vf μ hmeas hΛ ha hε hi (hE i hi))
  have e : (fun ω => (G.Qgood A (vf ω) - G.W0 A) ^ 2) =
      fun ω => (2 * A) ^ 2 * G.failTotalRV vf ω ^ 2 := by
    funext ω; rw [G.Qgood_sub_W0]; ring
  rw [e, integral_const_mul]
  have : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end V3Grid

end SqrtDiffusion.Algorithm
