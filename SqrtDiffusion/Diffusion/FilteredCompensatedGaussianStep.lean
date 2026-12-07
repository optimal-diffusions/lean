import SqrtDiffusion.Diffusion.FilteredBrownianWeightedStep
import SqrtDiffusion.Posterior.GaussianCompensatedTest

/-! # Conditional compensated increment tests on the original labelled law

Both the random tilt and scalar multiplier belong to the full raw past.
The test is bounded Borel. No bound or exponential moment of the tilt is assumed.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Posterior
open scoped RealInnerProductSpace
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}
local notation "E" => EuclideanSpace ℝ ι

/-- Literal driver increment on the original arbitrary space. -/
def filteredDriverIncrement (s t : Icc a b) (omega : Ω) : E := B omega t-B omega s

/-- Literal predictable Gaussian exponential for one actual driver increment. -/
def filteredStepExponential (s t : Icc a b) (lambda : ℝ) (theta : Ω → E) (omega : Ω) : ℝ :=
  Real.exp (lambda*⟪theta omega,filteredDriverIncrement (B := B) s t omega⟫-
    lambda^2*‖theta omega‖^2*(t.val-s.val)/2)

theorem measurable_filteredDriverIncrement (hB : IsFilteredBrownianPath hab F Q B) (s t : Icc a b) :
    Measurable (filteredDriverIncrement (B := B) s t) :=
  ((ContinuousMap.measurable_eval t).comp hB.measurable).sub
    ((ContinuousMap.measurable_eval s).comp hB.measurable)

/-- The actual exponential step makes its compensated increment Gaussian and
independent of every integrable raw-past multiplier, including the initial label. -/
theorem IsFilteredBrownianPath.weighted_compensated_test
    (hB : IsFilteredBrownianPath hab F Q B) {s t : Icc a b} (hst : s≤t) (lambda : ℝ)
    (theta : Ω → E) (f : Ω → ℝ)
    (htheta : Measurable[F s] theta)
    (hf : Measurable[F s] f)
    (hi : Integrable f Q)
    (φ : E → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) :
    Integrable (fun ω => f ω * filteredStepExponential (B := B) s t lambda theta ω *
      φ (filteredDriverIncrement (B := B) s t ω - (lambda*(t.val-s.val)) • theta ω))
      Q ∧
    (∫ ω, f ω * filteredStepExponential (B := B) s t lambda theta ω *
      φ (filteredDriverIncrement (B := B) s t ω - (lambda*(t.val-s.val)) • theta ω)
      ∂Q) =
      (∫ ω, f ω ∂Q) *
        ∫ g, φ (Real.sqrt (t.val-s.val) • g) ∂stdGaussian E := by
  let : IsProbabilityMeasure Q := hB.probability
  rcases lt_or_eq_of_le hst with hlt | rfl
  swap
  · simpa [filteredStepExponential, filteredDriverIncrement, sub_self, inner_zero_right,
      mul_zero, zero_div, Real.exp_zero, mul_one, zero_smul, sub_zero, Real.sqrt_zero,
      integral_const, one_smul] using
      (And.intro (hi.mul_const (φ 0)) (integral_mul_const (μ := Q) (φ 0) f))
  let P := Q
  let X : Ω → ℝ × E := fun ω => (f ω,theta ω)
  let G : Ω → E := fun ω => (Real.sqrt (t.val-s.val))⁻¹ • filteredDriverIncrement (B := B) s t ω
  let pair := fun ω => (X ω,G ω)
  let U : ℝ × E → E := fun x => (lambda*Real.sqrt (t.val-s.val)) • x.2
  let K : (ℝ × E) × E → ℝ := fun p => p.1.1 * gaussianExponential 1 p.2 (U p.1) *
    φ (Real.sqrt (t.val-s.val) • (p.2-U p.1))
  have hX : Measurable X := (hf.mono (F.le s) le_rfl).prodMk
    (htheta.mono (F.le s) le_rfl)
  have hG : Measurable G := by
    dsimp only [G]
    exact (measurable_filteredDriverIncrement hB s t).const_smul (Real.sqrt (t.val-s.val))⁻¹
  have hU : Measurable U := by fun_prop
  have hpair : Measurable pair := hX.prodMk hG
  have hK : Measurable K := by unfold K gaussianExponential; fun_prop
  have hlaw : P.map pair = (P.map X).prod (stdGaussian E) :=
    hB.joint_normalizedIncrement_law hlt X (hf.prodMk htheta)
  have hfX : Integrable (Prod.fst : ℝ × E → ℝ) (P.map X) :=
    (integrable_map_measure (by fun_prop) hX.aemeasurable).mpr hi
  have htest := gaussianExponential_compensated_product (P.map X) U Prod.fst hU
    measurable_fst hfX (Real.sqrt (t.val-s.val)) φ hφ C hC
  have hiK : Integrable K ((P.map X).prod (stdGaussian E)) := htest.1
  have hiK' : Integrable K (P.map pair) := by rw [hlaw]; exact hiK
  have hr : Real.sqrt (t.val-s.val)≠0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
  have hr2 : Real.sqrt (t.val-s.val)^2=t.val-s.val := Real.sq_sqrt (sub_nonneg.mpr hst)
  have hweight (ω : Ω) :
      filteredStepExponential (B := B) s t lambda theta ω = gaussianExponential 1 (G ω) (U (X ω)) := by
    unfold filteredStepExponential gaussianExponential G U X
    simp only [one_mul, one_pow, real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, hr2]
    congr 1
    field_simp
  have hcomp (ω : Ω) :
      filteredDriverIncrement (B := B) s t ω - (lambda*(t.val-s.val)) • theta ω =
        Real.sqrt (t.val-s.val) • (G ω-U (X ω)) := by
    dsimp only [G,U,X]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr, one_smul, smul_smul]
    congr 2
    calc
      lambda * (t.val-s.val) = lambda * Real.sqrt (t.val-s.val)^2 := congrArg (lambda * ·) hr2.symm
      _ = _ := by ring
  have he : (fun ω => f ω * filteredStepExponential (B := B) s t lambda theta ω *
      φ (filteredDriverIncrement (B := B) s t ω - (lambda*(t.val-s.val)) • theta ω)) = K ∘ pair := by
    funext ω
    change f ω * filteredStepExponential (B := B) s t lambda theta ω * φ _ =
      f ω * gaussianExponential 1 (G ω) (U (X ω)) * φ _
    rw [hweight, hcomp]
  rw [he]
  refine ⟨(integrable_map_measure hK.aestronglyMeasurable hpair.aemeasurable).mp hiK', ?_⟩
  change (∫ ω, K (pair ω) ∂P) = _
  rw [←integral_map hpair.aemeasurable hK.aestronglyMeasurable, hlaw]
  change (∫ p, K p ∂(P.map X).prod (stdGaussian E)) = _
  rw [htest.2, integral_map hX.aemeasurable measurable_fst.aestronglyMeasurable]

end SqrtDiffusion.Diffusion
