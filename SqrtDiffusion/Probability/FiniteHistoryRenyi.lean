import SqrtDiffusion.Probability.FiniteHistory
import Mathlib.Probability.Kernel.Composition.RadonNikodym
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

/-- Squared likelihood weighting charges no target-prefix null set, without reverse AC. -/
theorem squaredLikelihoodWeight_ac {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    Q.withDensity (fun a => (P.rnDeriv Q a)^2) ≪ P := by
  have hm := Measure.measurable_rnDeriv P Q
  have he : Q.withDensity (fun a => (P.rnDeriv Q a)^2) =
      P.withDensity (P.rnDeriv Q) := by
    calc
      _ = (Q.withDensity (P.rnDeriv Q)).withDensity (P.rnDeriv Q) := by
        rw [← withDensity_mul Q hm hm]
        congr 1
        funext a
        simp only [Pi.mul_apply,pow_two]
      _ = _ := by rw [Measure.withDensity_rnDeriv_eq P Q hPQ]
  rw [he]
  exact withDensity_absolutelyContinuous _ _

/-- One-step RN-square composition needs local bounds only almost everywhere under the target prefix. -/
theorem likelihoodSquare_compProd_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hPQ : P ≪ Q) (hκη : ∀ᵐ a ∂P, κ a ≪ η a) (C : ℝ≥0∞)
    (hlocal : ∀ᵐ a ∂P, (∫⁻ b, ((κ a).rnDeriv (η a) b)^2 ∂η a) ≤ C) :
    (P ⊗ₘ κ) ≪ (Q ⊗ₘ η) ∧
    (∫⁻ z, ((P ⊗ₘ κ).rnDeriv (Q ⊗ₘ η) z)^2 ∂(Q ⊗ₘ η)) ≤
      C * ∫⁻ a, (P.rnDeriv Q a)^2 ∂Q := by
  let r := P.rnDeriv Q
  let W := Q.withDensity (fun a => (r a)^2)
  let L := fun a => ∫⁻ b, (Kernel.rnDeriv κ η a b)^2 ∂η a
  have hr : Measurable r := Measure.measurable_rnDeriv P Q
  have hkernel := (Kernel.measurable_rnDeriv κ η).pow_const 2
  have hL : Measurable L := hkernel.lintegral_kernel_prod_right'
  have hW : W ≪ P := squaredLikelihoodWeight_ac P Q hPQ
  have hlocalW : ∀ᵐ a ∂W, L a ≤ C := by
    filter_upwards [hW.ae_le hlocal] with a ha
    change (∫⁻ b, (Kernel.rnDeriv κ η a b)^2 ∂η a) ≤ C
    have heq : (fun b => (Kernel.rnDeriv κ η a b)^2) =ᵐ[η a]
        fun b => ((κ a).rnDeriv (η a) b)^2 :=
      (κ.rnDeriv_eq_rnDeriv_measure (η := η) (a := a)).fun_comp (fun z => z^2)
    rw [lintegral_congr_ae heq]
    exact ha
  refine ⟨hPQ.compProd hκη,?_⟩
  calc
    _ = ∫⁻ z : α × β, (r z.1)^2*(Kernel.rnDeriv κ η z.1 z.2)^2 ∂(Q ⊗ₘ η) := by
      apply lintegral_congr_ae
      filter_upwards [rnDeriv_measure_compProd P Q κ η] with z hz
      rw [hz,mul_pow]
    _ = ∫⁻ a, (r a)^2*L a ∂Q := by
      have hprod := (hr.comp measurable_fst).pow_const 2 |>.mul hkernel
      change Measurable (fun z : α × β => (r z.1)^2*(Kernel.rnDeriv κ η z.1 z.2)^2) at hprod
      rw [Measure.lintegral_compProd hprod]
      congr 1
      funext a
      have hrow : Measurable (fun b => (Kernel.rnDeriv κ η a b)^2) :=
        hkernel.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ b, (r a)^2*(Kernel.rnDeriv κ η a b)^2 ∂η a) = _
      exact lintegral_const_mul _ hrow
    _ = ∫⁻ a, L a ∂W := (lintegral_withDensity_eq_lintegral_mul Q (hr.pow_const 2) hL).symm
    _ ≤ ∫⁻ _ : α, C ∂W := lintegral_mono_ae hlocalW
    _ = C * ∫⁻ a, (r a)^2 ∂Q := by
      rw [lintegral_const,show W univ = ∫⁻ a, (r a)^2 ∂Q by simp [W]]
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Preorder
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

theorem likelihoodSquare_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : α → β) (hf : MeasurableEmbedding f) :
    (∫⁻ y, ((P.map f).rnDeriv (Q.map f) y)^2 ∂Q.map f) =
      ∫⁻ x, (P.rnDeriv Q x)^2 ∂Q := by
  rw [lintegral_map ((Measure.measurable_rnDeriv (P.map f) (Q.map f)).pow_const 2) hf.measurable]
  apply lintegral_congr_ae
  filter_upwards [hf.rnDeriv_map P Q] with x hx
  rw [hx]

/-- Adaptive finite histories retain the full prefix and only require target-prefix AE row gates. -/
theorem finiteHistory_likelihoodSquare_le {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace.CountablyGenerated (X n)]
    (μ : Measure (Π i : Finset.Iic 0, X i)) [IsProbabilityMeasure μ]
    (κ η : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n+1)))
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)]
    (C : ℕ → ℝ≥0∞)
    (hAC : ∀ n, ∀ᵐ a ∂finiteHistoryLaw μ κ n, κ n a ≪ η n a)
    (hlocal : ∀ n, ∀ᵐ a ∂finiteHistoryLaw μ κ n,
      (∫⁻ b, ((κ n a).rnDeriv (η n a) b)^2 ∂η n a) ≤ C n) (n : ℕ) :
    finiteHistoryLaw μ κ n ≪ finiteHistoryLaw μ η n ∧
    (∫⁻ a, ((finiteHistoryLaw μ κ n).rnDeriv (finiteHistoryLaw μ η n) a)^2
      ∂finiteHistoryLaw μ η n) ≤ ∏ i ∈ Finset.range n, C i := by
  induction n with
  | zero =>
    simp only [finiteHistoryLaw_zero,Finset.range_zero,Finset.prod_empty]
    refine ⟨Measure.AbsolutelyContinuous.rfl,?_⟩
    calc
      _ = ∫⁻ _ : (Π i : Finset.Iic 0, X i), (1:ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [μ.rnDeriv_self] with a ha
        simp only [ha,one_pow]
      _ ≤ 1 := by simp
  | succ n ih =>
    let e := MeasurableEquiv.piSingleton (X := X) n
    let j := MeasurableEquiv.IicProdIoc (X := X) n.le_succ
    let : MeasurableSpace.CountablyGenerated (Π i : Finset.Ioc n (n+1), X i) :=
      e.symm.measurableEmbedding.comap_eq ▸ MeasurableSpace.CountablyGenerated.comap e.symm
    let : IsMarkovKernel ((κ n).map e) := Kernel.IsMarkovKernel.map _ e.measurable
    let : IsMarkovKernel ((η n).map e) := Kernel.IsMarkovKernel.map _ e.measurable
    have ha : ∀ᵐ a ∂finiteHistoryLaw μ κ n, ((κ n).map e) a ≪ ((η n).map e) a := by
      filter_upwards [hAC n] with a ha
      simp only [Kernel.map_apply _ e.measurable]
      exact e.measurableEmbedding.absolutelyContinuous_map ha
    have hl : ∀ᵐ a ∂finiteHistoryLaw μ κ n,
        (∫⁻ b, ((((κ n).map e) a).rnDeriv (((η n).map e) a) b)^2 ∂((η n).map e) a) ≤ C n := by
      filter_upwards [hlocal n] with a ha
      simp only [Kernel.map_apply _ e.measurable]
      rw [likelihoodSquare_map_eq (κ n a) (η n a) e e.measurableEmbedding]
      exact ha
    have hs := likelihoodSquare_compProd_le (finiteHistoryLaw μ κ n) (finiteHistoryLaw μ η n)
      ((κ n).map e) ((η n).map e) ih.1 ha (C n) hl
    rw [finiteHistoryLaw_succ,finiteHistoryLaw_succ]
    refine ⟨j.measurableEmbedding.absolutelyContinuous_map hs.1,?_⟩
    rw [likelihoodSquare_map_eq _ _ j j.measurableEmbedding]
    calc
      _ ≤ C n * (∏ i ∈ Finset.range n, C i) := hs.2.trans (by simpa only [mul_comm] using mul_le_mul_left ih.2 (C n))
      _ = ∏ i ∈ Finset.range (n+1), C i := by rw [Finset.prod_range_succ,mul_comm]
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

private theorem integral_rnDeriv_sq_pos {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hi : Integrable (fun a => ((P.rnDeriv Q a).toReal)^2) Q) :
    0 < ∫ a, ((P.rnDeriv Q a).toReal)^2 ∂Q := by
  apply lt_of_le_of_ne (integral_nonneg fun a => sq_nonneg _) 
  intro hz
  have hae := (integral_eq_zero_iff_of_nonneg (fun a => sq_nonneg ((P.rnDeriv Q a).toReal)) hi).mp hz.symm
  have hr0 : (fun a => (P.rnDeriv Q a).toReal) =ᵐ[Q] 0 := by
    filter_upwards [hae] with a ha
    simpa only [Pi.zero_apply,sq_eq_zero_iff] using ha
  have hmass := Measure.integral_toReal_rnDeriv hPQ
  rw [integral_congr_ae hr0] at hmass
  simp at hmass

/-- A finite exponential likelihood-square bound gives a genuine finite Renyi integral. -/
theorem likelihoodSquare_renyi_le {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (B : ℝ)
    (hB : (∫⁻ a, (P.rnDeriv Q a)^2 ∂Q) ≤ ENNReal.ofReal (Real.exp B)) :
    Integrable (fun a => ((P.rnDeriv Q a).toReal)^2) Q ∧
    Real.log (∫ a, ((P.rnDeriv Q a).toReal)^2 ∂Q) ≤ B := by
  have hm := (Measure.measurable_rnDeriv P Q).pow_const 2
  have hfin : (∫⁻ a, (P.rnDeriv Q a)^2 ∂Q) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB
  have hi : Integrable (fun a => ((P.rnDeriv Q a).toReal)^2) Q := by
    simpa only [ENNReal.toReal_pow] using integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have he : (∫ a, ((P.rnDeriv Q a).toReal)^2 ∂Q) =
      (∫⁻ a, (P.rnDeriv Q a)^2 ∂Q).toReal := by
    have ht : ∀ᵐ a ∂Q, (P.rnDeriv Q a)^2 < ∞ := by
      filter_upwards [P.rnDeriv_lt_top Q] with a ha
      exact ENNReal.pow_lt_top ha
    simpa only [ENNReal.toReal_pow] using integral_toReal hm.aemeasurable ht
  have hpos := integral_rnDeriv_sq_pos P Q hPQ hi
  refine ⟨hi,(Real.log_le_iff_le_exp hpos).mpr ?_⟩
  rw [he]
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos B).le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

/-- The actual local Renyi theorem's integrability and logarithmic bound imply the ENNReal row gate. -/
theorem likelihoodSquare_le_exp_of_renyi {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (B : ℝ)
    (hi : Integrable (fun a => ((P.rnDeriv Q a).toReal)^2) Q)
    (hlog : Real.log (∫ a, ((P.rnDeriv Q a).toReal)^2 ∂Q) ≤ B) :
    (∫⁻ a, (P.rnDeriv Q a)^2 ∂Q) ≤ ENNReal.ofReal (Real.exp B) := by
  have hm := (Measure.measurable_rnDeriv P Q).pow_const 2
  have ht : ∀ᵐ a ∂Q, (P.rnDeriv Q a)^2 < ∞ := by
    filter_upwards [P.rnDeriv_lt_top Q] with a ha
    exact ENNReal.pow_lt_top ha
  have hi' : Integrable (fun a => ((P.rnDeriv Q a)^2).toReal) Q := by
    simpa only [ENNReal.toReal_pow] using hi
  have hfin := (integrable_toReal_iff hm.aemeasurable (ht.mono fun _ h => h.ne)).mp hi'
  have he := integral_toReal hm.aemeasurable ht
  simp only [ENNReal.toReal_pow] at he
  apply (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (Real.exp_pos B).le,← he]
  exact (Real.log_le_iff_le_exp (integral_rnDeriv_sq_pos P Q hPQ hi)).mp hlog

/-- Finite-history Renyi costs add, with local hypotheses only under the target histories. -/
theorem finiteHistory_renyi_le {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace.CountablyGenerated (X n)]
    (μ : Measure (Π i : Finset.Iic 0, X i)) [IsProbabilityMeasure μ]
    (κ η : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n+1)))
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)]
    (ε : ℕ → ℝ)
    (hlocal : ∀ n, ∀ᵐ a ∂finiteHistoryLaw μ κ n,
      κ n a ≪ η n a ∧
      Integrable (fun b => (((κ n a).rnDeriv (η n a) b).toReal)^2) (η n a) ∧
      Real.log (∫ b, (((κ n a).rnDeriv (η n a) b).toReal)^2 ∂η n a) ≤ ε n) (n : ℕ) :
    finiteHistoryLaw μ κ n ≪ finiteHistoryLaw μ η n ∧
    Integrable (fun a => (((finiteHistoryLaw μ κ n).rnDeriv (finiteHistoryLaw μ η n) a).toReal)^2)
      (finiteHistoryLaw μ η n) ∧
    Real.log (∫ a, (((finiteHistoryLaw μ κ n).rnDeriv (finiteHistoryLaw μ η n) a).toReal)^2
      ∂finiteHistoryLaw μ η n) ≤ ∑ i ∈ Finset.range n, ε i := by
  have h := finiteHistory_likelihoodSquare_le μ κ η (fun n => ENNReal.ofReal (Real.exp (ε n)))
    (fun n => (hlocal n).mono fun _ ha => ha.1)
    (fun n => (hlocal n).mono fun a ha => likelihoodSquare_le_exp_of_renyi
      (κ n a) (η n a) ha.1 (ε n) ha.2.1 ha.2.2) n
  have hp : (∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (ε i))) =
      ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range n, ε i)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos (ε i)).le),Real.exp_sum]
  exact ⟨h.1,likelihoodSquare_renyi_le _ _ h.1 _ (h.2.trans_eq hp)⟩
end SqrtDiffusion.Simulation.OneCoin
