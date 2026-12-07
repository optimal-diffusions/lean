import SqrtDiffusion.Probability.AdaptiveHellingerAC
import SqrtDiffusion.Probability.HellingerPotential

/-!
# Adaptive Hellinger comparison, including singular conditional laws

This proves the source inequality by directly retaining missing RN mass in the
triangular potential, rather than taking a regularization limit. It has the
same constant 4 and expectation under the first experiment. Countably generated
outcome spaces make the joint kernel RN derivatives measurable.
-/

open MeasureTheory ProbabilityTheory Finset Preorder

namespace SqrtDiffusion

open Probability

section OneStep

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem integral_singularTriangularDiscrim_rnDeriv_map (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : α → β} (hf : MeasurableEmbedding f) :
    (∫ b, singularTriangularDiscrim (((Q.map f).rnDeriv (P.map f) b).toReal) ∂(P.map f)) =
      ∫ a, singularTriangularDiscrim ((Q.rnDeriv P a).toReal) ∂P := by
  rw [hf.integral_map]
  apply integral_congr_ae
  filter_upwards [hf.rnDeriv_map Q P] with a ha
  simp only [ha]

variable [MeasurableSpace.CountableOrCountablyGenerated α β]

theorem integral_singularTriangularDiscrim_rnDeriv_compProd_le
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    (∫ p, singularTriangularDiscrim (((Q ⊗ₘ η).rnDeriv (P ⊗ₘ κ) p).toReal) ∂(P ⊗ₘ κ)) ≤
      (∫ a, singularTriangularDiscrim ((Q.rnDeriv P a).toReal) ∂P) +
        4 * ∫ a, squaredHellinger (κ a) (η a) ∂P := by
  let θ := fun a ↦ (Q.rnDeriv P a).toReal
  let t := fun a b ↦ (Kernel.rnDeriv η κ a b).toReal
  let f := fun p : α × β ↦ singularTriangularDiscrim (θ p.1 * t p.1 p.2)
  have hfactor : (fun p ↦ singularTriangularDiscrim
      (((Q ⊗ₘ η).rnDeriv (P ⊗ₘ κ) p).toReal)) =ᵐ[P ⊗ₘ κ] f := by
    filter_upwards [rnDeriv_measure_compProd Q P η κ] with p hp
    simp only [f, θ, t, hp, ENNReal.toReal_mul]
  have hif : Integrable f (P ⊗ₘ κ) :=
    (integrable_singularTriangularDiscrim (P ⊗ₘ κ) _
      ((Q ⊗ₘ η).measurable_rnDeriv (P ⊗ₘ κ)).ennreal_toReal
      (fun _ ↦ ENNReal.toReal_nonneg)).congr hfactor
  have hiθ : Integrable (fun a ↦ singularTriangularDiscrim (θ a)) P :=
    integrable_singularTriangularDiscrim P θ
      (Q.measurable_rnDeriv P).ennreal_toReal (fun _ ↦ ENNReal.toReal_nonneg)
  have hiH := integrable_squaredHellinger_kernel P κ η
  have hirow : Integrable (fun a ↦ ∫ b, f (a, b) ∂κ a) P := by
    exact hif.integral_compProd
  have hrow (a : α) : (∫ b, f (a, b) ∂κ a) ≤
      singularTriangularDiscrim (θ a) + 4 * squaredHellinger (κ a) (η a) := by
    calc
      _ = ∫ b, singularTriangularDiscrim (θ a * ((η a).rnDeriv (κ a) b).toReal) ∂κ a := by
        apply integral_congr_ae
        filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := η) (η := κ) (a := a)] with b hb
        simp only [f, t, hb]
      _ ≤ _ := integral_singularTriangularDiscrim_mul_rnDeriv_le (κ a) (η a)
        (θ a) ENNReal.toReal_nonneg
  calc
    _ = ∫ p, f p ∂(P ⊗ₘ κ) := integral_congr_ae hfactor
    _ = ∫ a, ∫ b, f (a, b) ∂κ a ∂P := Measure.integral_compProd hif
    _ ≤ ∫ a, singularTriangularDiscrim (θ a) + 4 * squaredHellinger (κ a) (η a) ∂P :=
      integral_mono hirow (hiθ.add (hiH.const_mul 4)) hrow
    _ = _ := by rw [integral_add hiθ (hiH.const_mul 4), integral_const_mul]

end OneStep

section FiniteHistory

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ : Measure (Π i : Iic 0, X i)) [IsProbabilityMeasure μ]
    (κ η : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)]
    [∀ n, MeasurableSpace.CountablyGenerated (X n)]

theorem integral_singularTriangularDiscrim_finiteHistoryLaw_succ_le (n : ℕ) :
    (∫ x, singularTriangularDiscrim
      (((finiteHistoryLaw μ η (n + 1)).rnDeriv (finiteHistoryLaw μ κ (n + 1)) x).toReal)
      ∂(finiteHistoryLaw μ κ (n + 1))) ≤
    (∫ x, singularTriangularDiscrim
      (((finiteHistoryLaw μ η n).rnDeriv (finiteHistoryLaw μ κ n) x).toReal)
      ∂(finiteHistoryLaw μ κ n)) +
      4 * ∫ x, squaredHellinger (κ n x) (η n x) ∂(finiteHistoryLaw μ κ n) := by
  let e := MeasurableEquiv.piSingleton (X := X) n
  let : MeasurableSpace.CountablyGenerated (Π i : Ioc n (n + 1), X i) :=
    e.symm.measurableEmbedding.comap_eq ▸ MeasurableSpace.CountablyGenerated.comap e.symm
  let : IsMarkovKernel ((κ n).map e) := Kernel.IsMarkovKernel.map _ e.measurable
  let : IsMarkovKernel ((η n).map e) := Kernel.IsMarkovKernel.map _ e.measurable
  rw [finiteHistoryLaw_succ, finiteHistoryLaw_succ,
    integral_singularTriangularDiscrim_rnDeriv_map _ _
      (MeasurableEquiv.IicProdIoc n.le_succ).measurableEmbedding]
  have h := integral_singularTriangularDiscrim_rnDeriv_compProd_le
    (finiteHistoryLaw μ κ n) (finiteHistoryLaw μ η n) ((κ n).map e) ((η n).map e)
  simpa only [Kernel.map_apply _ e.measurable, squaredHellinger_map _ _ e.measurableEmbedding]
    using h

theorem integral_singularTriangularDiscrim_finiteHistoryLaw_le (n : ℕ) :
    (∫ x, singularTriangularDiscrim
      (((finiteHistoryLaw μ η n).rnDeriv (finiteHistoryLaw μ κ n) x).toReal)
      ∂(finiteHistoryLaw μ κ n)) ≤
      4 * ∑ i ∈ range n, ∫ x, squaredHellinger (κ i x) (η i x) ∂(finiteHistoryLaw μ κ i) := by
  induction n with
  | zero =>
    simp only [finiteHistoryLaw_zero, range_zero, sum_empty, mul_zero]
    have heq : (∫ x, singularTriangularDiscrim ((μ.rnDeriv μ x).toReal) ∂μ) = 0 := by
      calc
        _ = ∫ _x, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [μ.rnDeriv_self] with x hx
          simp [hx]
        _ = 0 := by simp
    exact heq.le
  | succ n ih =>
    have h := integral_singularTriangularDiscrim_finiteHistoryLaw_succ_le μ κ η n
    rw [sum_range_succ]
    linarith

/-- Adaptive comparison with no absolute-continuity hypothesis on the conditional kernels. -/
theorem squaredHellinger_finiteHistoryLaw_le (n : ℕ) :
    squaredHellinger (finiteHistoryLaw μ κ n) (finiteHistoryLaw μ η n) ≤
      4 * ∑ i ∈ range n, ∫ x, squaredHellinger (κ i x) (η i x) ∂(finiteHistoryLaw μ κ i) := by
  exact (squaredHellinger_le_integral_singularTriangularDiscrim
    (finiteHistoryLaw μ κ n) (finiteHistoryLaw μ η n)).trans
    (integral_singularTriangularDiscrim_finiteHistoryLaw_le μ κ η n)

/-- Source adaptive Hellinger inequality, averaged under the first experiment's full history law. -/
theorem squaredHellinger_finiteHistoryLaw_le_expectation (n : ℕ) :
    squaredHellinger (finiteHistoryLaw μ κ n) (finiteHistoryLaw μ η n) ≤
      4 * ∫ x, ∑ i : Fin n,
        squaredHellinger (κ i (frestrictLe₂ (Nat.le_of_lt i.isLt) x))
          (η i (frestrictLe₂ (Nat.le_of_lt i.isLt) x)) ∂(finiteHistoryLaw μ κ n) := by
  rw [integral_sum_squaredHellinger_prefix]
  exact squaredHellinger_finiteHistoryLaw_le μ κ η n

end FiniteHistory

end SqrtDiffusion
