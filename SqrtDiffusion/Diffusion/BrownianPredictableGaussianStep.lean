import SqrtDiffusion.Diffusion.BrownianVectorIncrement
import SqrtDiffusion.Posterior.GaussianPredictableKernel

/-! # Genuine random-prefix Gaussian step normalization

The vector parameter and multiplier are measurable in the full actual past.
Neither is replaced by a deterministic value globally. Gaussian positivity
and normalization prove product L1 before the integral identity.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Posterior
open scoped RealInnerProductSpace
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι

def brownianStepExponential (s t : Icc a b) (lambda : ℝ)
    (theta : H × VectorPath a b ι → E) (ω : H × VectorPath a b ι) : ℝ :=
  Real.exp (lambda*⟪theta ω,brownianIncrement s t ω⟫-lambda^2*‖theta ω‖^2*(t.val-s.val)/2)

/-- The one-step Gaussian identity is valid even for an unbounded measurable vector parameter.
Only the earlier scalar multiplier needs genuine L1. -/
theorem brownianHistory_weighted_step (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (lambda : ℝ)
    (theta : H × VectorPath a b ι → E) (f : H × VectorPath a b ι → ℝ)
    (htheta : Measurable[brownianHistoryFiltration hab s] theta)
    (hf : Measurable[brownianHistoryFiltration hab s] f)
    (hi : Integrable f (μ.prod (vectorPathLaw hab ι))) :
    Integrable (fun ω => f ω*brownianStepExponential s t lambda theta ω) (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω,f ω*brownianStepExponential s t lambda theta ω ∂μ.prod (vectorPathLaw hab ι))=
      ∫ ω,f ω ∂μ.prod (vectorPathLaw hab ι) := by
  rcases lt_or_eq_of_le hst with hlt | rfl
  swap
  · simpa only [brownianStepExponential,brownianIncrement,sub_self,inner_zero_right,mul_zero,
      zero_div,Real.exp_zero,mul_one] using (And.intro hi (rfl : (∫ ω,f ω ∂μ.prod (vectorPathLaw hab ι))=_))
  let P := μ.prod (vectorPathLaw hab ι)
  let X : H × VectorPath a b ι → ℝ × E := fun ω => (f ω,theta ω)
  let G : H × VectorPath a b ι → E := fun ω => (Real.sqrt (t.val-s.val))⁻¹ • brownianIncrement s t ω
  let pair := fun ω => (X ω,G ω)
  let K : (ℝ × E) × E → ℝ := fun p => p.1.1*gaussianExponential
    (lambda*Real.sqrt (t.val-s.val)) p.2 p.1.2
  have hX : Measurable X := (hf.mono ((brownianHistoryFiltration hab).le s) le_rfl).prodMk
    (htheta.mono ((brownianHistoryFiltration hab).le s) le_rfl)
  have hG : Measurable G := by
    dsimp only [G]
    exact (measurable_brownianIncrement s t).const_smul (Real.sqrt (t.val-s.val))⁻¹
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
  have hiK : Integrable K ((P.map X).prod (stdGaussian E)) :=
    integrable_weighted_gaussianExponential_product (P.map X) _ Prod.snd Prod.fst measurable_snd measurable_fst hfX
  have hiK' : Integrable K (P.map pair) := by rw [hlaw]; exact hiK
  have he : (fun ω => f ω*brownianStepExponential s t lambda theta ω)=K ∘ pair := by
    funext ω
    change f ω*Real.exp _=f ω*Real.exp _
    congr 1
    congr 1
    dsimp only [brownianStepExponential,K,pair,X,G]
    rw [inner_smul_right,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hst)]
    have hr : Real.sqrt (t.val-s.val)≠0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
    field_simp
  rw [he]
  refine ⟨(integrable_map_measure hK.aestronglyMeasurable hpair.aemeasurable).mp hiK',?_⟩
  change (∫ ω,K (pair ω) ∂P)=∫ ω,f ω ∂P
  rw [←integral_map hpair.aemeasurable hK.aestronglyMeasurable,hlaw]
  rw [integral_weighted_gaussianExponential_product (P.map X) _ Prod.snd Prod.fst measurable_snd measurable_fst hfX,
    integral_map hX.aemeasurable measurable_fst.aestronglyMeasurable]

end SqrtDiffusion.Diffusion
