import SqrtDiffusion.Diffusion.BrownianPredictableExponential
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! # Uniform integrability of actual finite Brownian exponentials

All grids and all coefficients live on the same labelled Brownian experiment.
This is an analytic prerequisite only: no terminal Itô limit is constructed here.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped NNReal ENNReal Topology

private theorem uniformIntegrable_one_of_two_bound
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

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "Ω" => H × VectorPath a b ι

/-- A common deterministic coefficient bound controls every finite exponential's L2 norm.
The final node may precede b, and repeated nodes and singleton intervals are allowed. -/
theorem eLpNorm_brownianPredictableExponential_two_le
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    {N : ℕ} (times : Fin (N + 1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda K : ℝ) (hK : 0 ≤ K) (hbound : ∀ j ω, ‖theta j ω‖ ≤ K)
    (hfirst : (times 0).val = a) (k : Fin (N + 1)) :
    eLpNorm (brownianPredictableExponential times theta lambda k) 2
      (μ.prod (vectorPathLaw hab ι)) ≤
      ENNReal.ofReal ((Real.exp (lambda ^ 2 * K ^ 2 * (b - a))) ^ (1 / 2 : ℝ)) := by
  have hm := memLp_brownianPredictableExponential_two hab μ times htimes theta htheta
    lambda K hK hbound hfirst k
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hm]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (integral_nonneg (fun _ => sq_nonneg _)) _ (by norm_num)
  exact (brownianPredictableExponential_secondMoment hab μ times htimes theta htheta
    lambda K hK hbound hfirst k).2.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (times k).property.2 a)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))))

/-- Uniform integrability on the unchanged labelled Brownian probability law, for
varying finite arrays and grids. No convergence or stochastic integral is assumed. -/
theorem uniformIntegrable_brownianPredictableExponential
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    {J : Type*} (N : J → ℕ) (times : (n : J) → Fin (N n + 1) → Icc a b)
    (htimes : ∀ n, Monotone (times n))
    (theta : (n : J) → Fin (N n) → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ n j, Measurable[brownianHistoryFiltration hab (times n j.castSucc)] (theta n j))
    (lambda K : ℝ) (hK : 0 ≤ K) (hbound : ∀ n j ω, ‖theta n j ω‖ ≤ K)
    (hfirst : ∀ n, (times n 0).val = a) (k : (n : J) → Fin (N n + 1)) :
    UniformIntegrable (fun n => brownianPredictableExponential (times n) (theta n) lambda (k n))
      1 (μ.prod (vectorPathLaw hab ι)) := by
  apply uniformIntegrable_one_of_two_bound _ _
    (fun n => ((measurable_brownianPredictableExponential_at hab (times n) (htimes n)
      (theta n) (htheta n) lambda (k n)).mono
        ((brownianHistoryFiltration hab).le _) le_rfl).aestronglyMeasurable)
    (Real.toNNReal ((Real.exp (lambda ^ 2 * K ^ 2 * (b - a))) ^ (1 / 2 : ℝ)))
  intro n
  exact
    eLpNorm_brownianPredictableExponential_two_le hab μ (times n) (htimes n)
      (theta n) (htheta n) lambda K hK (hbound n) (hfirst n) (k n)

/-- A separately proved convergence-in-measure result for the literal finite
exponentials implies L1 convergence and unit mass. This theorem does not supply
that convergence result or identify its limit with an Itô exponential. -/
theorem brownianPredictableExponential_limit_mass
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n + 1) → Icc a b)
    (htimes : ∀ n, Monotone (times n))
    (theta : (n : ℕ) → Fin (N n) → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ n j, Measurable[brownianHistoryFiltration hab (times n j.castSucc)] (theta n j))
    (lambda K : ℝ) (hK : 0 ≤ K) (hbound : ∀ n j ω, ‖theta n j ω‖ ≤ K)
    (hfirst : ∀ n, (times n 0).val = a) (k : (n : ℕ) → Fin (N n + 1))
    (Z : Ω → ℝ)
    (hZ : TendstoInMeasure (μ.prod (vectorPathLaw hab ι))
      (fun n => brownianPredictableExponential (times n) (theta n) lambda (k n)) atTop Z) :
    Integrable Z (μ.prod (vectorPathLaw hab ι)) ∧
    Tendsto (fun n => eLpNorm
      (brownianPredictableExponential (times n) (theta n) lambda (k n) - Z)
      1 (μ.prod (vectorPathLaw hab ι))) atTop (𝓝 0) ∧
    (∫ ω, Z ω ∂μ.prod (vectorPathLaw hab ι)) = 1 := by
  have hui := uniformIntegrable_brownianPredictableExponential hab μ N times htimes
    theta htheta lambda K hK hbound hfirst k
  have hz := hui.memLp_of_tendstoInMeasure hZ
  have hl := tendsto_Lp_finite_of_tendstoInMeasure le_rfl (by norm_num)
    hui.aestronglyMeasurable hz hui.unifIntegrable hZ
  refine ⟨memLp_one_iff_integrable.mp hz, hl, ?_⟩
  have ht := tendsto_integral_of_L1' Z
    (Eventually.of_forall fun n =>
      (brownianPredictableExponential_mass hab μ (times n) (htimes n)
        (theta n) (htheta n) lambda (k n)).1) hl
  have he : ∀ n, (∫ ω, brownianPredictableExponential (times n) (theta n) lambda (k n) ω
      ∂μ.prod (vectorPathLaw hab ι)) = 1 := fun n =>
    (brownianPredictableExponential_mass hab μ (times n) (htimes n)
      (theta n) (htheta n) lambda (k n)).2
  simp only [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end SqrtDiffusion.Diffusion
