import SqrtDiffusion.Diffusion.FilteredBrownianMoments

/-! Exact one-step predictable L2 moments on the original arbitrary filtered
space. Conditional freshness is derived from restricted future laws. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped RealInnerProductSpace ENNReal
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}
local notation "E" => EuclideanSpace ℝ ι

def filteredPredictableIncrement (s t : Icc a b) (theta : Ω → E) (omega : Ω) : ℝ :=
  ⟪theta omega,B omega t-B omega s⟫

theorem IsFilteredBrownianPath.memLp_predictableIncrement_two
    (hB : IsFilteredBrownianPath hab F Q B) (s t : Icc a b) (theta : Ω → E)
    (htheta : Measurable[F s] theta) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ omega, ‖theta omega‖ ≤ K) :
    MemLp (filteredPredictableIncrement (B := B) s t theta) 2 Q := by
  have ht := htheta.mono (F.le s) le_rfl
  have hi := hB.memLp_increment_two s t
  apply (hi.norm.const_mul K).mono
    (ht.inner (((ContinuousMap.measurable_eval t).comp hB.measurable).sub
      ((ContinuousMap.measurable_eval s).comp hB.measurable))).aestronglyMeasurable
  filter_upwards [] with omega
  rw [norm_mul,Real.norm_of_nonneg hK,Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hbound omega) (norm_nonneg _))

/-- Every genuinely integrable earlier scalar multiplier is orthogonal to a
bounded predictable vector increment; the full product L1 is proved. -/
theorem IsFilteredBrownianPath.predictable_crossTerm
    (hB : IsFilteredBrownianPath hab F Q B) {s t : Icc a b} (hst : s ≤ t)
    (theta : Ω → E) (htheta : Measurable[F s] theta) (K : ℝ) (_hK : 0 ≤ K)
    (hbound : ∀ omega, ‖theta omega‖ ≤ K) (C : Ω → ℝ)
    (hC : Measurable[F s] C) (hiC : Integrable C Q) :
    Integrable (fun omega => C omega*filteredPredictableIncrement (B := B) s t theta omega) Q ∧
    (∫ omega,C omega*filteredPredictableIncrement (B := B) s t theta omega ∂Q) = 0 := by
  have hcoord (i : ι) : Measurable[F s] (fun omega => theta omega i) :=
    (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp htheta
  have hb (i : ι) (omega : Ω) : |theta omega i| ≤ K :=
    (show |theta omega i| ≤ ‖theta omega‖ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (theta omega) i).trans (hbound omega)
  have hprod (i : ι) : Integrable (fun omega => C omega*theta omega i) Q := by
    apply (hiC.norm.const_mul K).mono'
      (((hC.mul (hcoord i)).mono (F.le s) le_rfl).aestronglyMeasurable)
    filter_upwards [] with omega
    simp only [Pi.mul_apply]
    rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hb i omega) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hc (i : ι) := hB.coordinate_crossTerm hst i (fun omega => C omega*theta omega i)
    (hC.mul (hcoord i)) (hprod i)
  have he : (fun omega => C omega*filteredPredictableIncrement (B := B) s t theta omega) =
      fun omega => ∑ i,(C omega*theta omega i)*(B omega t i-B omega s i) := by
    funext omega
    simp only [filteredPredictableIncrement,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,
      Finset.mul_sum,PiLp.sub_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => (hc i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hc i).1)]
  exact Finset.sum_eq_zero (fun i _ => (hc i).2)

/-- Exact dimension-free conditional variance on the actual filtered space. -/
theorem IsFilteredBrownianPath.integral_predictableIncrement_sq
    (hB : IsFilteredBrownianPath hab F Q B) {s t : Icc a b} (hst : s ≤ t)
    (theta : Ω → E) (htheta : Measurable[F s] theta) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ omega, ‖theta omega‖ ≤ K) :
    (∫ omega,(filteredPredictableIncrement (B := B) s t theta omega)^2 ∂Q) =
      (t.val-s.val)*(∫ omega,‖theta omega‖^2 ∂Q) := by
  classical
  let : IsProbabilityMeasure Q := hB.probability
  have hb (i : ι) (omega : Ω) : |theta omega i| ≤ K :=
    (show |theta omega i| ≤ ‖theta omega‖ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (theta omega) i).trans (hbound omega)
  have hcoord (i : ι) : Measurable[F s] (fun omega => theta omega i) :=
    (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp htheta
  have hi (i : ι) : Integrable (fun omega => (theta omega i)^2) Q := by
    have hm := (hcoord i).mono (F.le s) le_rfl
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp
      (MemLp.of_bound hm.aestronglyMeasurable K (Filter.Eventually.of_forall fun omega => by
        simpa only [Real.norm_eq_abs] using hb i omega))
  have hiij (i j : ι) : Integrable (fun omega => theta omega i*theta omega j) Q := by
    have hm := ((hcoord i).mul (hcoord j)).mono (F.le s) le_rfl
    apply Integrable.of_bound hm.aestronglyMeasurable (K^2)
    filter_upwards [] with omega
    simp only [Pi.mul_apply]
    rw [Real.norm_eq_abs,abs_mul,pow_two]
    exact mul_le_mul (hb i omega) (hb j omega) (abs_nonneg _) hK
  have hc (i j : ι) := hB.quadratic_crossTerm hst i j
    (fun omega => theta omega i*theta omega j) ((hcoord i).mul (hcoord j)) (hiij i j)
  have he (omega : Ω) : (filteredPredictableIncrement (B := B) s t theta omega)^2 =
      ∑ i,∑ j,(theta omega i*theta omega j)*(B omega t i-B omega s i)*(B omega t j-B omega s j) := by
    have hin : filteredPredictableIncrement (B := B) s t theta omega =
        ∑ i,theta omega i*(B omega t i-B omega s i) := by
      simp only [filteredPredictableIncrement,PiLp.inner_apply,RCLike.inner_apply,
        conj_trivial,PiLp.sub_apply]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hin,pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = ∫ omega,∑ i,∑ j,(theta omega i*theta omega j)*
        (B omega t i-B omega s i)*(B omega t j-B omega s j) ∂Q := by simp_rw [he]
    _ = ∑ i,∑ j,∫ omega,(theta omega i*theta omega j)*
        (B omega t i-B omega s i)*(B omega t j-B omega s j) ∂Q := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hc i j).1))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun j _ => (hc i j).1)
    _ = ∑ i,∑ j,(∫ omega,theta omega i*theta omega j ∂Q)*
        (if i=j then t.val-s.val else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact (hc i j).2
    _ = ∑ i,(∫ omega,(theta omega i)^2 ∂Q)*(t.val-s.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp only [ite_true,pow_two]
      · intro j _ hji
        rw [ite_eq_right (Ne.symm hji),mul_zero]
      · simp
    _ = _ := by
      simp_rw [EuclideanSpace.real_norm_sq_eq]
      rw [integral_finsetSum _ (fun i _ => hi i),← Finset.sum_mul]
      ring

end SqrtDiffusion.Diffusion
