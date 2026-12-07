import SqrtDiffusion.Algorithm.Execution.CorrectorClock
import SqrtDiffusion.Diffusion.BrownianEnergyBounds

/-!
# Reduction of the damped bounded-drift SDE to Brownian motion (`thm:bounded-drift`)

For damping `α ≥ 0`, mean path `γ` and a bounded Borel field `f`, the SDE
`dX = [γ' - α (X - γ) + f(t, X)] dt + √(2η) dB` is reduced to `dY = D̃(σ, Y) dσ + √(2η) dW` by
`Y_σ = e^{α τ}(X_τ - γ(τ))`, `σ = bdClock α τ = (e^{2ατ} - 1)/(2α)` (`σ = τ` for `α = 0`), with the
reduced drift
`D̃(σ, y) = e^{-α τ} f(τ, γ(τ) + e^{-α τ} y)`, `τ = bdClock⁻¹ σ`.
This module defines the clock, the reduced drift, and proves measurability and `|D̃| ≤ β`.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open Set MeasureTheory SqrtDiffusion.Algorithm.Execution

/-- The clock `σ(τ) = ∫_0^τ e^{2αu} du`, with `σ(τ) = τ` for `α = 0`. -/
def bdClock (α τ : ℝ) : ℝ := by
  classical
  exact if α = 0 then τ else correctorClock α τ

/-- The inverse clock, on `σ ≥ 0`. -/
def bdInv (α σ : ℝ) : ℝ := by
  classical
  exact if α = 0 then σ else correctorInverseClock α σ

theorem bdClock_zero_damping (τ : ℝ) : bdClock 0 τ = τ := by simp [bdClock]
theorem bdInv_zero_damping (σ : ℝ) : bdInv 0 σ = σ := by simp [bdInv]
theorem bdClock_pos_damping {α : ℝ} (hα : 0 < α) (τ : ℝ) : bdClock α τ = correctorClock α τ := by
  simp [bdClock, hα.ne']
theorem bdInv_pos_damping {α : ℝ} (hα : 0 < α) (σ : ℝ) : bdInv α σ = correctorInverseClock α σ := by
  simp [bdInv, hα.ne']

theorem bdClock_at_zero (α : ℝ) : bdClock α 0 = 0 := by
  by_cases h : α = 0 <;> simp [bdClock, h]

theorem continuous_bdClock (α : ℝ) : Continuous (bdClock α) := by
  by_cases h : α = 0
  · have : bdClock α = id := by funext τ; simp [bdClock, h]
    rw [this]; exact continuous_id
  · have : bdClock α = correctorClock α := by funext τ; simp [bdClock, h]
    rw [this]; exact continuous_correctorClock α

theorem measurable_bdInv (α : ℝ) : Measurable (bdInv α) := by
  by_cases h : α = 0
  · have : bdInv α = id := by funext τ; simp [bdInv, h]
    rw [this]; exact measurable_id
  · have : bdInv α = correctorInverseClock α := by funext τ; simp [bdInv, h]
    rw [this]; exact measurable_correctorInverseClock α

theorem monotone_bdClock {α : ℝ} (hα : 0 ≤ α) : Monotone (bdClock α) := by
  rcases hα.eq_or_lt with h | h
  · subst h; intro x y hxy; simpa [bdClock] using hxy
  · intro x y hxy
    simpa [bdClock, h.ne'] using (correctorClock_strictMono h).monotone hxy

theorem bdClock_nonneg {α : ℝ} (hα : 0 ≤ α) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ bdClock α τ := by
  simpa [bdClock_at_zero] using monotone_bdClock hα hτ

theorem bdInv_bdClock {α : ℝ} (hα : 0 ≤ α) (τ : ℝ) : bdInv α (bdClock α τ) = τ := by
  rcases hα.eq_or_lt with h | h
  · subst h; simp [bdInv, bdClock]
  · simp only [bdInv, bdClock, h.ne', ↓reduceIte]
    exact correctorInverseClock_clock h τ

theorem bdClock_bdInv {α : ℝ} (hα : 0 ≤ α) {σ : ℝ} (hσ : 0 ≤ σ) : bdClock α (bdInv α σ) = σ := by
  rcases hα.eq_or_lt with h | h
  · subst h; simp [bdInv, bdClock]
  · simp only [bdInv, bdClock, h.ne', ↓reduceIte]
    exact correctorClock_inverseClock h hσ

theorem bdInv_nonneg {α : ℝ} (hα : 0 ≤ α) {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ bdInv α σ := by
  rcases hα.eq_or_lt with h | h
  · subst h; simpa [bdInv] using hσ
  · simpa [bdInv, h.ne'] using correctorInverseClock_nonneg h hσ

theorem bdInv_mem_iff {α h σ : ℝ} (hα : 0 ≤ α) (hσ : 0 ≤ σ) :
    σ ∈ Icc 0 (bdClock α h) ↔ bdInv α σ ∈ Icc 0 h := by
  rcases hα.eq_or_lt with hα0 | hα0
  · subst hα0; simp [bdClock, bdInv]
  · simp only [bdClock, bdInv, hα0.ne', ↓reduceIte]
    exact correctorInverseClock_mem_iff hα0 hσ

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι

/-- The reduced drift `D̃(σ, y) = e^{-ατ} f(τ, γ(τ) + e^{-ατ} y)`, `τ = bdClock⁻¹ σ`, zero outside
the clock interval `[0, bdClock α h]`. -/
def reducedDrift (α h : ℝ) (γ : H → ℝ → E) (f : H → ℝ → E → E) (l : H) (σ : ℝ) (y : E) : E := by
  classical
  exact if σ ∈ Icc 0 (bdClock α h) then
    Real.exp (-α * bdInv α σ) • f l (bdInv α σ) (γ l (bdInv α σ) + Real.exp (-α * bdInv α σ) • y)
  else 0

theorem measurable_reducedDrift (α h : ℝ) (γ : H → ℝ → E) (f : H → ℝ → E → E)
    (hγ : Measurable (fun p : H × ℝ => γ p.1 p.2))
    (hf : Measurable (fun p : (H × ℝ) × E => f p.1.1 p.1.2 p.2)) :
    Measurable (fun p : (H × ℝ) × E => reducedDrift α h γ f p.1.1 p.1.2 p.2) := by
  classical
  unfold reducedDrift
  have hτ : Measurable (fun p : (H × ℝ) × E => bdInv α p.1.2) :=
    (measurable_bdInv α).comp (measurable_snd.comp measurable_fst)
  have hl : Measurable (fun p : (H × ℝ) × E => p.1.1) := measurable_fst.comp measurable_fst
  have hexp : Measurable (fun p : (H × ℝ) × E => Real.exp (-α * bdInv α p.1.2)) :=
    (hτ.const_mul (-α)).exp
  have hpoint : Measurable (fun p : (H × ℝ) × E =>
      γ p.1.1 (bdInv α p.1.2) + Real.exp (-α * bdInv α p.1.2) • p.2) :=
    (hγ.comp (hl.prodMk hτ)).add (hexp.smul measurable_snd)
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_Icc.preimage (measurable_snd.comp measurable_fst)
  · exact hexp.smul (hf.comp ((hl.prodMk hτ).prodMk hpoint))

omit [MeasurableSpace H] in
theorem norm_reducedDrift_le {α h β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (γ : H → ℝ → E)
    (f : H → ℝ → E → E) (hfb : ∀ l τ x, τ ∈ Icc 0 h → ‖f l τ x‖ ≤ β) (l : H) (σ : ℝ) (y : E) :
    ‖reducedDrift α h γ f l σ y‖ ≤ β := by
  classical
  unfold reducedDrift
  split_ifs with hσ
  · have hτ : bdInv α σ ∈ Icc 0 h := (bdInv_mem_iff hα hσ.1).mp hσ
    have he : Real.exp (-α * bdInv α σ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [bdInv_nonneg hα hσ.1]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-α * bdInv α σ) * ‖f l (bdInv α σ) _‖
        ≤ 1 * β := mul_le_mul he (hfb _ _ _ hτ) (norm_nonneg _) zero_le_one
      _ = β := one_mul β
  · simpa using hβ

omit [Fintype ι] [MeasurableSpace H] in
/-- On `τ ∈ [0, h]` the reduced drift is the damped drift field along the physical state. -/
theorem reducedDrift_clock {α h τ : ℝ} (hα : 0 ≤ α) (hτ : τ ∈ Icc 0 h) (γ : H → ℝ → E)
    (f : H → ℝ → E → E) (l : H) (y : E) :
    reducedDrift α h γ f l (bdClock α τ) y =
      Real.exp (-α * τ) • f l τ (γ l τ + Real.exp (-α * τ) • y) := by
  classical
  have hmem : bdClock α τ ∈ Icc 0 (bdClock α h) :=
    ⟨bdClock_nonneg hα hτ.1, monotone_bdClock hα hτ.2⟩
  unfold reducedDrift
  simp only [hmem, ↓reduceIte, bdInv_bdClock hα]

end SqrtDiffusion.Algorithm.V3General
