import SqrtDiffusion.Diffusion.FilteredBrownianGaussianStep
import SqrtDiffusion.Diffusion.BrownianPredictableGaussianStep

/-! Exact conditional Gaussian normalization on arbitrary filtered Brownian
spaces. The predictable vector parameter can be unbounded; genuine absolute
integrability follows from conditional Gaussian normalization. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Posterior
open scoped RealInnerProductSpace
variable {ι Ω T : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace T]
variable {a b : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}
local notation "E" => EuclideanSpace ℝ ι

/-- A normalized positive-duration increment is standard Gaussian independently
of any observable of the original filtration's actual past. -/
theorem IsFilteredBrownianPath.joint_normalizedIncrement_law
    (hB : IsFilteredBrownianPath hab F Q B) {s t : Icc a b} (hst : s < t)
    (C : Ω → T) (hC : Measurable[F s] C) :
    Q.map (fun omega => (C omega,
      (Real.sqrt (t.val-s.val))⁻¹ • (B omega t-B omega s))) =
      (Q.map C).prod (stdGaussian E) := by
  let : IsProbabilityMeasure Q := hB.probability
  let s0 : Icc s.val b := ⟨s.val,le_rfl,s.property.2⟩
  let t0 : Icc s.val b := ⟨t.val,hst.le,t.property.2⟩
  let N := normalizedBrownianIncrement (ι := ι) s0 t0
  have hN : Measurable N := measurable_normalizedBrownianIncrement s0 t0
  have hCa : Measurable C := hC.mono (F.le s) le_rfl
  have hf : Measurable (fun omega => vectorFuture s.property.1 s.property.2 (B omega)) :=
    (measurable_vectorFuture s.property.1 s.property.2).comp hB.measurable
  have he (omega : Ω) : N (vectorFuture s.property.1 s.property.2 (B omega)) =
      (Real.sqrt (t.val-s.val))⁻¹ • (B omega t-B omega s) := by
    change (Real.sqrt (t.val-s.val))⁻¹ • ((B omega t-B omega s)-(B omega s-B omega s)) = _
    simp only [sub_self, sub_zero]
  have hj := congrArg (Measure.map (Prod.map (id : T → T) N))
    (hB.joint_future_law s C hC)
  rw [Measure.map_map (measurable_id.prodMap hN) (hCa.prodMk hf)] at hj
  have hp := Measure.map_prod_map (Q.map C) (vectorPathLaw s.property.2 ι) measurable_id hN
  simp only [Measure.map_id] at hp
  rw [← hp, normalizedBrownianIncrement_law s.property.2 s0 t0 hst] at hj
  simpa only [Function.comp_def, Prod.map_apply, id_eq, he] using hj

/-- The one-step exponential has conditional mass one, even for unbounded
predictable vector parameters. Signed earlier multipliers require only L1. -/
theorem IsFilteredBrownianPath.weighted_step
    (hB : IsFilteredBrownianPath hab F Q B) {s t : Icc a b} (hst : s ≤ t)
    (lambda : ℝ) (theta : Ω → E) (f : Ω → ℝ)
    (htheta : Measurable[F s] theta) (hf : Measurable[F s] f) (hi : Integrable f Q) :
    Integrable (fun omega => f omega * Real.exp
      (lambda*⟪theta omega,B omega t-B omega s⟫-
        lambda^2*‖theta omega‖^2*(t.val-s.val)/2)) Q ∧
    (∫ omega, f omega * Real.exp
      (lambda*⟪theta omega,B omega t-B omega s⟫-
        lambda^2*‖theta omega‖^2*(t.val-s.val)/2) ∂Q) = ∫ omega,f omega ∂Q := by
  let : IsProbabilityMeasure Q := hB.probability
  rcases lt_or_eq_of_le hst with hlt | rfl
  swap
  · simpa only [sub_self, inner_zero_right, mul_zero, zero_div, sub_zero,
      Real.exp_zero, mul_one] using And.intro hi (rfl : (∫ omega,f omega ∂Q) = _)
  let X : Ω → ℝ × E := fun omega => (f omega,theta omega)
  let G : Ω → E := fun omega => (Real.sqrt (t.val-s.val))⁻¹ • (B omega t-B omega s)
  let pair := fun omega => (X omega,G omega)
  let K : (ℝ × E) × E → ℝ := fun p => p.1.1*gaussianExponential
    (lambda*Real.sqrt (t.val-s.val)) p.2 p.1.2
  have hX : Measurable X := (hf.prodMk htheta).mono (F.le s) le_rfl
  have hG : Measurable G := by
    exact (((ContinuousMap.measurable_eval t).comp hB.measurable).sub
      ((ContinuousMap.measurable_eval s).comp hB.measurable)).const_smul ((Real.sqrt (t.val-s.val))⁻¹)
  have hpair : Measurable pair := hX.prodMk hG
  have hK : Measurable K := by unfold K gaussianExponential; fun_prop
  have hlaw : Q.map pair = (Q.map X).prod (stdGaussian E) :=
    hB.joint_normalizedIncrement_law hlt X (hf.prodMk htheta)
  have hfX : Integrable (Prod.fst : ℝ × E → ℝ) (Q.map X) :=
    (integrable_map_measure (by fun_prop) hX.aemeasurable).mpr hi
  have hiK : Integrable K ((Q.map X).prod (stdGaussian E)) :=
    integrable_weighted_gaussianExponential_product (Q.map X) _ Prod.snd Prod.fst
      measurable_snd measurable_fst hfX
  have hiK' : Integrable K (Q.map pair) := by rw [hlaw]; exact hiK
  have he : (fun omega => f omega * Real.exp
      (lambda*⟪theta omega,B omega t-B omega s⟫-
        lambda^2*‖theta omega‖^2*(t.val-s.val)/2)) = K ∘ pair := by
    funext omega
    change f omega*Real.exp _ = f omega*Real.exp _
    congr 1
    congr 1
    dsimp only [K,pair,X,G,gaussianExponential]
    rw [inner_smul_right,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hst)]
    have hr : Real.sqrt (t.val-s.val) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
    field_simp
  rw [he]
  refine ⟨(integrable_map_measure hK.aestronglyMeasurable hpair.aemeasurable).mp hiK', ?_⟩
  change (∫ omega,K (pair omega) ∂Q) = ∫ omega,f omega ∂Q
  rw [← integral_map hpair.aemeasurable hK.aestronglyMeasurable, hlaw]
  rw [integral_weighted_gaussianExponential_product (Q.map X) _ Prod.snd Prod.fst
    measurable_snd measurable_fst hfX,
    integral_map hX.aemeasurable measurable_fst.aestronglyMeasurable]

end SqrtDiffusion.Diffusion
