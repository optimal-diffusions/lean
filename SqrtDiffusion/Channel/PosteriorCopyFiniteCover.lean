import SqrtDiffusion.Channel.PosteriorCopyCellIntegral
import SqrtDiffusion.Channel.FinitePartitionIntegral
import SqrtDiffusion.Channel.PosteriorCopyAmbient
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma sum_pair_sqrt_mass_le {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (K : ℝ) (hK : 0 ≤ K) :
    (∑ i, ∑ j, ENNReal.ofReal (K*Real.sqrt (p i)*Real.sqrt (p j))) ≤
      ENNReal.ofReal (K*(Fintype.card I : ℝ)) := by
  classical
  have he : (∑ i, ∑ j, ENNReal.ofReal (K*Real.sqrt (p i)*Real.sqrt (p j))) =
      ENNReal.ofReal (K*(∑ i, Real.sqrt (p i))^2) := by
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg
      (mul_nonneg hK (Real.sqrt_nonneg _)) (Real.sqrt_nonneg (p j)))]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by positivity))]
    congr 1
    simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two, mul_assoc]
  rw [he]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sum_sqrt_mass_sq_le_card p hp hs) hK)
lemma lintegral_affinity_finite_cover (μ : Measure E) [IsProbabilityMeasure μ]
    (a : ℝ) {n : ℕ} (c : Fin n → E) {r : ℝ} (hr : 0 ≤ r)
    (hcover : ∀ᵐ x ∂μ, ∃ i, ‖x-c i‖ ≤ r) :
    (∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal
      (gaussianCopyIntegrand (quadraticNormalizer μ a) (a•x) (a•y) z) ∂volume ∂μ ∂μ) ≤
      ENNReal.ofReal (2*Real.exp (15*(|a| * r)^2)*(n : ℝ)) := by
  classical
  let B : Fin n → Set E := fun i => {x | ‖x-c i‖ ≤ r}
  let A := disjointed B
  have hB : ∀ i, MeasurableSet (B i) := fun i => measurableSet_le (by fun_prop) measurable_const
  have hA : ∀ i, MeasurableSet (A i) := measurableSet_finite_disjointed hB
  have hcovB : ∀ᵐ x ∂μ, x ∈ ⋃ i, B i := by simpa only [B, Set.mem_iUnion, Set.mem_ofPred_eq] using hcover
  have hcovA : ∀ᵐ x ∂μ, x ∈ ⋃ i, A i := by simpa only [A, iUnion_disjointed] using hcovB
  have hmassB : μ (⋃ i, B i) = 1 := by
    simpa only [measure_univ] using (ae_mem_iff_measure_eq (MeasurableSet.iUnion hB).nullMeasurableSet).mp hcovB
  have hm : Measurable (fun p : E × E => ∫⁻ z, ENNReal.ofReal
      (gaussianCopyIntegrand (quadraticNormalizer μ a) (a•p.1) (a•p.2) z) ∂volume) :=
    (measurable_gaussianCopyIntegrand μ a).ennreal_ofReal.lintegral_prod_left'
  rw [lintegral_lintegral_partition μ A hA (disjoint_disjointed B) hcovA
    (fun x y => ∫⁻ z, ENNReal.ofReal (gaussianCopyIntegrand (quadraticNormalizer μ a) (a•x) (a•y) z) ∂volume) hm]
  calc
    _ ≤ ∑ i, ∑ j, ENNReal.ofReal (2*Real.exp (15*(|a| * r)^2)*Real.sqrt (μ.real (A i))*Real.sqrt (μ.real (A j))) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact lintegral_posteriorCopy_cell_pair μ (A i) (A j) (hA i) (hA j) a (c i) (c j) hr
        (fun _ hx => disjointed_le B i hx) (fun _ hy => disjointed_le B j hy)
    _ ≤ _ := by
      simpa only [Fintype.card_fin] using sum_pair_sqrt_mass_le (fun i => μ.real (A i))
        (fun _ => measureReal_nonneg) (sum_disjointed_mass μ hB hmassB)
        (2*Real.exp (15*(|a| * r)^2)) (by positivity)
lemma posteriorCopy_finite_cover_exponential (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) {n : ℕ} (c : Fin n → E) {r : ℝ} (hr : 0 ≤ r)
    (hcover : ∀ᵐ x ∂μ, ∃ i, ‖x-c i‖ ≤ r) :
    (∫ p : E × (E × E), Real.exp ((1/32:ℝ)*
      (‖Real.exp u • p.2.2-Real.exp u • p.2.1‖^2+|posteriorCopyNoiseInner μ u p.1 p.2.1 p.2.2|))
      ∂posteriorCopyLaw μ u) ≤ 2*Real.exp (15*(Real.exp u*r)^2)*(n : ℝ) := by
  have hh := lintegral_affinity_finite_cover μ (Real.exp u) c hr hcover
  have he := lintegral_posteriorCopy_exp_eq μ u
  unfold normalizer at he
  rw [← he] at hh
  rw [← ofReal_integral_eq_lintegral_ofReal (posteriorCopy_ambient_exponential μ u).1
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))] at hh
  rw [abs_of_pos (Real.exp_pos u)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
end SqrtDiffusion.Channel
