import SqrtDiffusion.Diffusion.BrownianPredictableGaussianStep
import SqrtDiffusion.Posterior.GaussianCompensatedTest

/-! # Conditional compensated increment tests on the original labelled law

Both the random tilt and scalar multiplier belong to the full raw past.
The test is bounded Borel. No bound or exponential moment of the tilt is assumed.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Posterior
open scoped RealInnerProductSpace
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι

/-- The actual exponential step makes its compensated increment Gaussian and
independent of every integrable raw-past multiplier, including the initial label. -/
theorem brownianHistory_weighted_compensated_test (hab : a≤b) (μ : Measure H)
    [IsProbabilityMeasure μ] {s t : Icc a b} (hst : s≤t) (lambda : ℝ)
    (theta : H × VectorPath a b ι → E) (f : H × VectorPath a b ι → ℝ)
    (htheta : Measurable[brownianHistoryFiltration hab s] theta)
    (hf : Measurable[brownianHistoryFiltration hab s] f)
    (hi : Integrable f (μ.prod (vectorPathLaw hab ι)))
    (φ : E → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) :
    Integrable (fun ω => f ω * brownianStepExponential s t lambda theta ω *
      φ (brownianIncrement s t ω - (lambda*(t.val-s.val)) • theta ω))
      (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω, f ω * brownianStepExponential s t lambda theta ω *
      φ (brownianIncrement s t ω - (lambda*(t.val-s.val)) • theta ω)
      ∂μ.prod (vectorPathLaw hab ι)) =
      (∫ ω, f ω ∂μ.prod (vectorPathLaw hab ι)) *
        ∫ g, φ (Real.sqrt (t.val-s.val) • g) ∂stdGaussian E := by
  rcases lt_or_eq_of_le hst with hlt | rfl
  swap
  · simpa [brownianStepExponential, brownianIncrement, sub_self, inner_zero_right,
      mul_zero, zero_div, Real.exp_zero, mul_one, zero_smul, sub_zero, Real.sqrt_zero,
      integral_const, one_smul] using
      (And.intro (hi.mul_const (φ 0)) (integral_mul_const (μ := μ.prod (vectorPathLaw hab ι)) (φ 0) f))
  let P := μ.prod (vectorPathLaw hab ι)
  let X : H × VectorPath a b ι → ℝ × E := fun ω => (f ω,theta ω)
  let G : H × VectorPath a b ι → E := fun ω => (Real.sqrt (t.val-s.val))⁻¹ • brownianIncrement s t ω
  let pair := fun ω => (X ω,G ω)
  let U : ℝ × E → E := fun x => (lambda*Real.sqrt (t.val-s.val)) • x.2
  let K : (ℝ × E) × E → ℝ := fun p => p.1.1 * gaussianExponential 1 p.2 (U p.1) *
    φ (Real.sqrt (t.val-s.val) • (p.2-U p.1))
  have hX : Measurable X := (hf.mono ((brownianHistoryFiltration hab).le s) le_rfl).prodMk
    (htheta.mono ((brownianHistoryFiltration hab).le s) le_rfl)
  have hG : Measurable G := by
    dsimp only [G]
    exact (measurable_brownianIncrement s t).const_smul (Real.sqrt (t.val-s.val))⁻¹
  have hU : Measurable U := by fun_prop
  have hpair : Measurable pair := hX.prodMk hG
  have hK : Measurable K := by unfold K gaussianExponential; fun_prop
  have hGlaw : P.map G=stdGaussian E := by
    change (μ.prod (vectorPathLaw hab ι)).map ((normalizedBrownianIncrement s t) ∘ Prod.snd)=_
    rw [←Measure.map_map (measurable_normalizedBrownianIncrement s t) measurable_snd,
      Measure.map_snd_prod,measure_univ,one_smul,normalizedBrownianIncrement_law hab s t hlt]
  have hI : IndepFun X G P :=
    (indepFun_history_brownianIncrement hab μ hst X (hf.prodMk htheta)).comp measurable_id (by fun_prop)
  have hlaw := hI.map_prod_eq_prod_map_map hX.aemeasurable hG.aemeasurable
  rw [hGlaw] at hlaw
  have hfX : Integrable (Prod.fst : ℝ × E → ℝ) (P.map X) :=
    (integrable_map_measure (by fun_prop) hX.aemeasurable).mpr hi
  have htest := gaussianExponential_compensated_product (P.map X) U Prod.fst hU
    measurable_fst hfX (Real.sqrt (t.val-s.val)) φ hφ C hC
  have hiK : Integrable K ((P.map X).prod (stdGaussian E)) := htest.1
  have hiK' : Integrable K (P.map pair) := by rw [hlaw]; exact hiK
  have hr : Real.sqrt (t.val-s.val)≠0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
  have hr2 : Real.sqrt (t.val-s.val)^2=t.val-s.val := Real.sq_sqrt (sub_nonneg.mpr hst)
  have hweight (ω : H × VectorPath a b ι) :
      brownianStepExponential s t lambda theta ω = gaussianExponential 1 (G ω) (U (X ω)) := by
    unfold brownianStepExponential gaussianExponential G U X
    simp only [one_mul, one_pow, real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, hr2]
    congr 1
    field_simp
  have hcomp (ω : H × VectorPath a b ι) :
      brownianIncrement s t ω - (lambda*(t.val-s.val)) • theta ω =
        Real.sqrt (t.val-s.val) • (G ω-U (X ω)) := by
    dsimp only [G,U,X]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr, one_smul, smul_smul]
    congr 2
    calc
      lambda * (t.val-s.val) = lambda * Real.sqrt (t.val-s.val)^2 := congrArg (lambda * ·) hr2.symm
      _ = _ := by ring
  have he : (fun ω => f ω * brownianStepExponential s t lambda theta ω *
      φ (brownianIncrement s t ω - (lambda*(t.val-s.val)) • theta ω)) = K ∘ pair := by
    funext ω
    change f ω * brownianStepExponential s t lambda theta ω * φ _ =
      f ω * gaussianExponential 1 (G ω) (U (X ω)) * φ _
    rw [hweight, hcomp]
  rw [he]
  refine ⟨(integrable_map_measure hK.aestronglyMeasurable hpair.aemeasurable).mp hiK', ?_⟩
  change (∫ ω, K (pair ω) ∂P) = _
  rw [←integral_map hpair.aemeasurable hK.aestronglyMeasurable, hlaw]
  change (∫ p, K p ∂(P.map X).prod (stdGaussian E)) = _
  rw [htest.2, integral_map hX.aemeasurable measurable_fst.aestronglyMeasurable]

end SqrtDiffusion.Diffusion
