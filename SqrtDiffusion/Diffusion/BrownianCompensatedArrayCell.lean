import SqrtDiffusion.Diffusion.BrownianCompensatedGaussianStep
import SqrtDiffusion.Diffusion.BrownianPredictableExponential

/-! # Compensated actual-grid cells under a terminal finite density

The original labelled probability law and raw filtration are retained. Tests
are bounded: L1 under the untilted law alone does not control multiplication
by the random prefix likelihood. Repeated grid nodes are allowed.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
/-- Later likelihood factors integrate out against every bounded original-prefix test. -/
theorem brownianPredictableExponential_weighted_prefix (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → H × VectorPath a b ι → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ)
    (j k : Fin (N+1)) (hjk : j≤k) (f : H × VectorPath a b ι → ℝ)
    (hf : Measurable[brownianHistoryFiltration hab (times j)] f)
    (F : ℝ) (hF : ∀ ω, ‖f ω‖≤F) :
    Integrable (fun ω => f ω * brownianPredictableExponential times theta lambda k ω)
      (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω, f ω * brownianPredictableExponential times theta lambda k ω
      ∂μ.prod (vectorPathLaw hab ι)) =
    (∫ ω, f ω * brownianPredictableExponential times theta lambda j ω
      ∂μ.prod (vectorPathLaw hab ι)) := by
  let P := μ.prod (vectorPathLaw hab ι)
  have hm := (brownianHistoryFiltration (H := H) (ι := ι) hab).le (times j)
  have hglobal := hf.mono hm le_rfl
  have hZ := (brownianPredictableExponential_mass hab μ times htimes theta htheta lambda k).1
  have hi := hZ.bdd_mul hglobal.aestronglyMeasurable (Filter.Eventually.of_forall hF)
  refine ⟨hi, ?_⟩
  have hp := condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hi hZ
  have hc := condExp_brownianPredictableExponential hab μ times htimes theta htheta lambda j k hjk
  have he : P[(fun ω => f ω * brownianPredictableExponential times theta lambda k ω) |
      brownianHistoryFiltration hab (times j)] =ᵐ[P]
      (fun ω => f ω * brownianPredictableExponential times theta lambda j ω) := by
    filter_upwards [hp,hc] with ω hω hω'
    exact hω.trans (congrArg (f ω * ·) hω')
  exact (integral_condExp hm).symm.trans (integral_congr_ae he)

/-- At an actual grid cell, a terminal finite density gives the compensated
Gaussian test law with every bounded full-past test. All real tilts and repeated
nodes are included; no bound on the measurable coefficients is required. -/
theorem brownianPredictableExponential_compensated_cell (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → H × VectorPath a b ι → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ)
    (j : Fin N) (k : Fin (N+1)) (hjk : j.succ≤k)
    (f : H × VectorPath a b ι → ℝ)
    (hf : Measurable[brownianHistoryFiltration hab (times j.castSucc)] f)
    (F : ℝ) (hF : ∀ ω, ‖f ω‖≤F)
    (φ : E → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖≤C) :
    Integrable (fun ω => f ω * brownianPredictableExponential times theta lambda k ω *
      φ (brownianIncrement (times j.castSucc) (times j.succ) ω -
        (lambda*((times j.succ).val-(times j.castSucc).val)) • theta j ω))
      (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω, f ω * brownianPredictableExponential times theta lambda k ω *
      φ (brownianIncrement (times j.castSucc) (times j.succ) ω -
        (lambda*((times j.succ).val-(times j.castSucc).val)) • theta j ω)
      ∂μ.prod (vectorPathLaw hab ι)) =
      (∫ ω, f ω * brownianPredictableExponential times theta lambda k ω
        ∂μ.prod (vectorPathLaw hab ι)) *
      (∫ g, φ (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g) ∂stdGaussian E) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let Z := brownianPredictableExponential times theta lambda
  let D := fun ω => brownianIncrement (times j.castSucc) (times j.succ) ω -
    (lambda*((times j.succ).val-(times j.castSucc).val)) • theta j ω
  let T := fun ω => f ω * φ (D ω)
  have hjs : j.castSucc≤j.succ := Nat.le_succ _
  have hst := htimes hjs
  have hfil := (brownianHistoryFiltration (H := H) (ι := ι) hab).mono hst
  have hfglobal := hf.mono ((brownianHistoryFiltration hab).le (times j.castSucc)) le_rfl
  have hT : Measurable[brownianHistoryFiltration hab (times j.succ)] T := by
    let : MeasurableSpace (H × VectorPath a b ι) := brownianHistoryFiltration hab (times j.succ)
    have hf' : Measurable f := hf.mono hfil le_rfl
    have ht' : Measurable (theta j) := (htheta j).mono hfil le_rfl
    have hb1 := measurable_brownianValue_at (H := H) (ι := ι) hab hst
    have hb2 := measurable_brownianValue_at (H := H) (ι := ι) hab
      (show times j.succ≤times j.succ from le_rfl)
    unfold T D brownianIncrement
    fun_prop
  have hTB : ∀ ω, ‖T ω‖≤F*C := by
    intro ω
    dsimp only [T]
    rw [norm_mul]
    exact mul_le_mul (hF ω) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hF ω))
  have hfuture := brownianPredictableExponential_weighted_prefix hab μ times htimes theta htheta
    lambda j.succ k hjk T hT (F*C) hTB
  have hpast := brownianPredictableExponential_weighted_prefix hab μ times htimes theta htheta
    lambda j.castSucc k (hjs.trans hjk) f hf F hF
  have hZmeas := measurable_brownianPredictableExponential_at hab times htimes theta htheta lambda j.castSucc
  have hZint := (brownianPredictableExponential_mass hab μ times htimes theta htheta lambda j.castSucc).1
  have hprefix : Integrable (fun ω => f ω * Z j.castSucc ω) P :=
    hZint.bdd_mul hfglobal.aestronglyMeasurable (Filter.Eventually.of_forall hF)
  have hstep := brownianHistory_weighted_compensated_test hab μ hst lambda (theta j)
    (fun ω => f ω * Z j.castSucc ω) (htheta j) (hf.mul hZmeas) hprefix φ hφ C hC
  have hTmul (r : Fin (N+1)) : (fun ω => T ω * Z r ω) =
      (fun ω => f ω * Z r ω * φ (D ω)) := by funext ω; dsimp only [T]; ring
  have hstepmul : (fun ω => (f ω * Z j.castSucc ω) *
      brownianStepExponential (times j.castSucc) (times j.succ) lambda (theta j) ω * φ (D ω)) =
      (fun ω => f ω * Z j.succ ω * φ (D ω)) := by
    funext ω
    dsimp only [Z]
    rw [brownianPredictableExponential_succ]
    ring
  change Integrable (fun ω => T ω * Z k ω) P ∧
    (∫ ω, T ω * Z k ω ∂P) = ∫ ω, T ω * Z j.succ ω ∂P at hfuture
  have hfi : Integrable (fun ω => f ω * Z k ω * φ (D ω)) P := by
    simpa only [hTmul k] using hfuture.1
  have hfe : (∫ ω, f ω * Z k ω * φ (D ω) ∂P) =
      ∫ ω, f ω * Z j.succ ω * φ (D ω) ∂P := by
    simpa only [hTmul k, hTmul j.succ] using hfuture.2
  refine ⟨hfi, ?_⟩
  change (∫ ω, f ω * Z k ω * φ (D ω) ∂P) = _
  rw [hfe, ← hstepmul, hstep.2, ← hpast.2]

end SqrtDiffusion.Diffusion
