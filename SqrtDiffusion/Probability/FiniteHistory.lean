import SqrtDiffusion.Probability.HellingerCompProd
import SqrtDiffusion.Probability.HellingerMap
import Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Finite recorded histories

Reuse Mathlib's partialTraj. The initial history law is explicit and shared by
both experiments; a deterministic dummy initial coordinate permits the first
actual round to differ between the experiments.
-/

open MeasureTheory ProbabilityTheory Finset Preorder

namespace SqrtDiffusion

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]

noncomputable def finiteHistoryLaw
    (μ : Measure (Π i : Iic 0, X i))
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))) (n : ℕ) :
    Measure (Π i : Iic n, X i) := Kernel.partialTraj κ 0 n ∘ₘ μ

instance finiteHistoryLaw_isProbabilityMeasure
    (μ : Measure (Π i : Iic 0, X i)) [IsProbabilityMeasure μ]
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    IsProbabilityMeasure (finiteHistoryLaw μ κ n) := by
  unfold finiteHistoryLaw
  infer_instance

@[simp]
theorem finiteHistoryLaw_zero
    (μ : Measure (Π i : Iic 0, X i))
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))) :
    finiteHistoryLaw μ κ 0 = μ := by
  simp [finiteHistoryLaw]

theorem finiteHistoryLaw_succ
    (μ : Measure (Π i : Iic 0, X i)) [IsProbabilityMeasure μ]
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    finiteHistoryLaw μ κ (n + 1) =
      ((finiteHistoryLaw μ κ n) ⊗ₘ ((κ n).map (MeasurableEquiv.piSingleton n))).map
        (MeasurableEquiv.IicProdIoc n.le_succ) := by
  rw [finiteHistoryLaw, Kernel.partialTraj_succ_of_le (Nat.zero_le n),
    ← Measure.map_comp _ _ measurable_IicProdIoc, ← Measure.comp_assoc,
    ← Measure.compProd_eq_comp_prod]
  rfl

theorem finiteHistoryLaw_map_frestrictLe₂
    (μ : Measure (Π i : Iic 0, X i))
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {i n : ℕ} (hin : i ≤ n) :
    (finiteHistoryLaw μ κ n).map (frestrictLe₂ hin) = finiteHistoryLaw μ κ i := by
  unfold finiteHistoryLaw
  rw [Measure.map_comp _ _ (measurable_frestrictLe₂ hin),
    Kernel.partialTraj_map_frestrictLe₂]

theorem integral_finiteHistoryLaw_prefix
    (μ : Measure (Π i : Iic 0, X i))
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {i n : ℕ} (hin : i ≤ n)
    (f : (Π j : Iic i, X j) → ℝ) (hf : Measurable f) :
    (∫ x, f (frestrictLe₂ hin x) ∂(finiteHistoryLaw μ κ n)) =
      ∫ x, f x ∂(finiteHistoryLaw μ κ i) := by
  calc
    _ = ∫ x, f x ∂((finiteHistoryLaw μ κ n).map (frestrictLe₂ hin)) :=
      (integral_map (measurable_frestrictLe₂ hin).aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [finiteHistoryLaw_map_frestrictLe₂ μ κ hin]

end SqrtDiffusion
