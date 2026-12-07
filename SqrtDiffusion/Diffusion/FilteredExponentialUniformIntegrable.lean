import SqrtDiffusion.Diffusion.FilteredBrownianFiniteExponential
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Genuine uniform integrability and L1 limits of finite predictable
exponentials on the original arbitrary filtered Brownian space. Actual terminal
convergence is supplied by the separate constructed-integral consumer. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped NNReal ENNReal Topology
private theorem filtered_uniformIntegrable_one_of_two_bound
    {Ω J : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : J → Ω → ℝ) (hf : ∀ j, AEStronglyMeasurable (f j) P)
    (C : ℝ≥0) (hC : ∀ j, eLpNorm (f j) 2 P ≤ C) :
    UniformIntegrable f 1 P := by
  have hsmall (j : J) (s : Set Ω) :
      eLpNorm (f j) 1 (P.restrict s) ≤ (C : ℝ≥0∞) * (P s) ^ (1 / 2 : ℝ) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := P.restrict s) (p := (1 : ℝ≥0∞)) (q := 2) (by norm_num) (hf j).restrict
    simp only [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h
    norm_num at h
    apply h.trans
    gcongr
    exact (eLpNorm_restrict_le _ _ _ _).trans (hC j)
  refine ⟨?_, C, fun j => ?_⟩
  · unfold UnifIntegrable
    have ht : Tendsto (fun ε : ℝ≥0∞ => (C : ℝ≥0∞) * ε ^ (1 / 2 : ℝ))
        (𝓝 0) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul
        (a := (C : ℝ≥0∞))
        (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ)).tendsto (0 : ℝ≥0∞))
        (Or.inr ENNReal.coe_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    · intro ε; exact bot_le
    · intro ε
      simp only [iSup_le_iff]
      intro j s hs
      exact (hsmall j s).trans (mul_le_mul_right (ENNReal.rpow_le_rpow hs (by norm_num)) _)
  · have h := hsmall j univ
    simpa using h

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

/-- Uniform actual L2 budget for a bounded finite predictable exponential. -/
theorem IsFilteredBrownianPath.eLpNorm_finiteExponential_two_le
    (hB : IsFilteredBrownianPath hab F Q B) {N : ℕ}
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j,Measurable[F (times j.castSucc)] (theta j))
    (lambda K : ℝ) (hK : 0 ≤ K) (hb : ∀ j omega,‖theta j omega‖ ≤ K)
    (hfirst : (times 0).val=a) (k : Fin (N+1)) :
    eLpNorm (filteredPredictableExponential (B := B) times theta lambda k) 2 Q ≤
      ENNReal.ofReal ((Real.exp (lambda^2*K^2*(b-a)))^(1/2 : ℝ)) := by
  have hm := hB.memLp_finiteExponential_two times htimes theta htheta lambda K hK hb hfirst k
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hm]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) _ (by norm_num)
  exact (hB.finiteExponential_secondMoment times htimes theta htheta lambda K hK hb hfirst k).2.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (times k).property.2 a)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))))

/-- The actual uniformly bounded arrays give genuine UI, for varying grids and
array lengths on the same original law. -/
theorem IsFilteredBrownianPath.uniformIntegrable_finiteExponential
    (hB : IsFilteredBrownianPath hab F Q B) {J : Type*}
    (N : J → ℕ) (times : (n : J) → Fin (N n+1) → Icc a b)
    (htimes : ∀ n,Monotone (times n))
    (theta : (n : J) → Fin (N n) → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ n j,Measurable[F (times n j.castSucc)] (theta n j))
    (lambda K : ℝ) (hK : 0 ≤ K) (hb : ∀ n j omega,‖theta n j omega‖ ≤ K)
    (hfirst : ∀ n,(times n 0).val=a) (k : (n : J) → Fin (N n+1)) :
    UniformIntegrable (fun n => filteredPredictableExponential (B := B) (times n) (theta n) lambda (k n)) 1 Q := by
  let : IsProbabilityMeasure Q := hB.probability
  apply filtered_uniformIntegrable_one_of_two_bound Q _
    (fun n => ((measurable_filteredPredictableExponential_at (times n) (htimes n)
      (theta n) (htheta n) hB lambda (k n)).mono (F.le _) le_rfl).aestronglyMeasurable)
    (Real.toNNReal ((Real.exp (lambda^2*K^2*(b-a)))^(1/2 : ℝ)))
  intro n
  exact hB.eLpNorm_finiteExponential_two_le (times n) (htimes n) (theta n) (htheta n)
    lambda K hK (hb n) (hfirst n) (k n)

/-- A genuine in-measure limit of the finite exponentials has actual L1
convergence and unit mass. Terminal convergence is not assumed by later source
consumers: it is derived from their actual constructed stochastic integral. -/
theorem IsFilteredBrownianPath.finiteExponential_limit_mass
    (hB : IsFilteredBrownianPath hab F Q B)
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n+1) → Icc a b)
    (htimes : ∀ n,Monotone (times n))
    (theta : (n : ℕ) → Fin (N n) → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ n j,Measurable[F (times n j.castSucc)] (theta n j))
    (lambda K : ℝ) (hK : 0 ≤ K) (hb : ∀ n j omega,‖theta n j omega‖ ≤ K)
    (hfirst : ∀ n,(times n 0).val=a) (k : (n : ℕ) → Fin (N n+1))
    (Z : Ω → ℝ) (hZ : TendstoInMeasure Q
      (fun n => filteredPredictableExponential (B := B) (times n) (theta n) lambda (k n)) atTop Z) :
    Integrable Z Q ∧ Tendsto (fun n => eLpNorm
      (filteredPredictableExponential (B := B) (times n) (theta n) lambda (k n)-Z) 1 Q) atTop (𝓝 0) ∧
      (∫ omega,Z omega ∂Q) = 1 := by
  let : IsProbabilityMeasure Q := hB.probability
  have hui := hB.uniformIntegrable_finiteExponential N times htimes theta htheta lambda K hK hb hfirst k
  have hz := hui.memLp_of_tendstoInMeasure hZ
  have hl := tendsto_Lp_finite_of_tendstoInMeasure le_rfl (by norm_num)
    hui.aestronglyMeasurable hz hui.unifIntegrable hZ
  refine ⟨memLp_one_iff_integrable.mp hz,hl,?_⟩
  have ht := tendsto_integral_of_L1' Z
    (Eventually.of_forall fun n => (hB.finiteExponential_mass (times n) (htimes n)
      (theta n) (htheta n) lambda (k n)).1) hl
  have he : ∀ n,(∫ omega,filteredPredictableExponential (B := B) (times n) (theta n) lambda (k n) omega ∂Q) = 1 :=
    fun n => (hB.finiteExponential_mass (times n) (htimes n) (theta n) (htheta n) lambda (k n)).2
  simp only [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end SqrtDiffusion.Diffusion
