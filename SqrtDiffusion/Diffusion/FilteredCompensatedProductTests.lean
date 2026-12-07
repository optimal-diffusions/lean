import SqrtDiffusion.Diffusion.FilteredCompensatedArrayCell
import Mathlib.Algebra.BigOperators.Fin

/-! # Bounded product tests of actual compensated grid increments

All products use the original full labelled probability law and the literal
terminal finite exponential. This identifies product tests on the actual grid;
aggregation across multiple cells is not asserted here.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ} {N : ℕ}
variable {hab : a ≤ b} {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}
local notation "E" => EuclideanSpace ℝ ι

def filteredCompensatedIncrement (times : Fin (N+1) → Icc a b)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι) (lambda : ℝ) (j : Fin N) (ω : Ω) : EuclideanSpace ℝ ι :=
  filteredDriverIncrement (B := B) (times j.castSucc) (times j.succ) ω -
    (lambda*((times j.succ).val-(times j.castSucc).val)) • theta j ω

def filteredCompensatedTestPrefix (times : Fin (N+1) → Icc a b)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι) (lambda : ℝ) (φ : Fin N → EuclideanSpace ℝ ι → ℝ)
    (k : Fin (N+1)) (ω : Ω) : ℝ :=
  Fin.partialProd (fun j => φ j (filteredCompensatedIncrement (B := B) times theta lambda j ω)) k

/-- Compensated cell values remain measurable in the original full right-node history. -/
theorem measurable_filteredCompensatedIncrement_at 
    (hB : IsFilteredBrownianPath hab F Q B) (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (lambda : ℝ) (j : Fin N) :
    Measurable[F (times j.succ)]
      (filteredCompensatedIncrement (B := B) times theta lambda j) := by
  have hst := htimes (show j.castSucc≤j.succ from Nat.le_succ _)
  have ht := (htheta j).mono (F.mono hst) le_rfl
  have hleft := (hB.adapted (times j.castSucc)).measurable.mono (F.mono hst) le_rfl
  have hright := (hB.adapted (times j.succ)).measurable
  have hs : Measurable[F (times j.succ)]
      (fun ω => (lambda*((times j.succ).val-(times j.castSucc).val)) • theta j ω) := by
    exact Measurable.smul (measurable_const : Measurable[F (times j.succ)]
      (fun _ : Ω => (lambda*((times j.succ).val-(times j.castSucc).val) : ℝ))) ht
  exact (hright.sub hleft).sub hs

/-- Prefix products have genuine raw measurability and a deterministic finite bound. -/
theorem filteredCompensatedTestPrefix_measurable_bound 
    (hB : IsFilteredBrownianPath hab F Q B) (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (lambda : ℝ) (φ : Fin N → EuclideanSpace ℝ ι → ℝ) (hφ : ∀ j, Measurable (φ j))
    (C : Fin N → ℝ) (hC : ∀ j x, ‖φ j x‖≤C j) (k : Fin (N+1)) :
    Measurable[F (times k)]
      (filteredCompensatedTestPrefix (B := B) times theta lambda φ k) ∧
    (∀ ω, ‖filteredCompensatedTestPrefix (B := B) times theta lambda φ k ω‖ ≤ Fin.partialProd C k) := by
  refine Fin.induction ?_ (fun j ih => ?_) k
  · simp only [filteredCompensatedTestPrefix, Fin.partialProd_zero]
    exact ⟨measurable_const, fun _ => by norm_num⟩
  · have he : filteredCompensatedTestPrefix (B := B) times theta lambda φ j.succ =
        fun ω => filteredCompensatedTestPrefix (B := B) times theta lambda φ j.castSucc ω *
          φ j (filteredCompensatedIncrement (B := B) times theta lambda j ω) := by
      funext ω
      exact Fin.partialProd_succ _ j
    rw [he, Fin.partialProd_succ]
    have hm := ih.1.mono (F.mono
      (htimes (show j.castSucc≤j.succ from Nat.le_succ _))) le_rfl
    refine ⟨hm.mul ((hφ j).comp
      (measurable_filteredCompensatedIncrement_at hB times htimes theta htheta lambda j)), ?_⟩
    intro ω
    rw [norm_mul]
    exact mul_le_mul (ih.2 ω) (hC j _) (norm_nonneg _)
      ((norm_nonneg _).trans (ih.2 ω))


end SqrtDiffusion.Diffusion
