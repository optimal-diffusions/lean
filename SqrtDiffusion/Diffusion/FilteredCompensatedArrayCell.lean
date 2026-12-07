import SqrtDiffusion.Diffusion.FilteredCompensatedGaussianStep
import SqrtDiffusion.Diffusion.FilteredBrownianFiniteExponential

/-! # Compensated actual-grid cells under a terminal finite density

The original labelled probability law and raw filtration are retained. Tests
are bounded: L1 under the untilted law alone does not control multiplication
by the random prefix likelihood. Repeated grid nodes are allowed.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ} {N : ℕ}
variable {hab : a ≤ b} {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}
local notation "E" => EuclideanSpace ℝ ι
/-- Every actual original-past conditional expectation is the earlier prefix. -/
theorem IsFilteredBrownianPath.condExp_finiteExponential
    (hB : IsFilteredBrownianPath hab F Q B)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (lambda : ℝ) (j k : Fin (N+1)) (hjk : j≤k) :
    Q[filteredPredictableExponential (B := B) times theta lambda k | F (times j)] =ᵐ[Q]
      filteredPredictableExponential (B := B) times theta lambda j := by
  let : IsProbabilityMeasure Q := hB.probability
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le (times j))
    (hB.finiteExponential_mass times htimes theta htheta lambda k).1
  · intro A _ _
    exact (hB.finiteExponential_mass times htimes theta htheta lambda j).1.integrableOn
  · intro A hA _
    exact (hB.finiteExponential_setIntegral times htimes theta htheta lambda j k hjk A hA).symm
  · exact (measurable_filteredPredictableExponential_at times htimes theta htheta hB lambda j).stronglyMeasurable.aestronglyMeasurable

/-- Later likelihood factors integrate out against every bounded original-prefix test. -/
theorem IsFilteredBrownianPath.finiteExponential_weighted_prefix (hB : IsFilteredBrownianPath hab F Q B)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (lambda : ℝ)
    (j k : Fin (N+1)) (hjk : j≤k) (f : Ω → ℝ)
    (hf : Measurable[F (times j)] f)
    (M : ℝ) (hM : ∀ ω, ‖f ω‖≤M) :
    Integrable (fun ω => f ω * filteredPredictableExponential (B := B) times theta lambda k ω)
      Q ∧
    (∫ ω, f ω * filteredPredictableExponential (B := B) times theta lambda k ω
      ∂Q) =
    (∫ ω, f ω * filteredPredictableExponential (B := B) times theta lambda j ω
      ∂Q) := by
  let : IsProbabilityMeasure Q := hB.probability
  let P := Q
  have hm := F.le (times j)
  have hglobal := hf.mono hm le_rfl
  have hZ := (hB.finiteExponential_mass times htimes theta htheta lambda k).1
  have hi := hZ.bdd_mul hglobal.aestronglyMeasurable (Filter.Eventually.of_forall hM)
  refine ⟨hi, ?_⟩
  have hp := condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hi hZ
  have hc := hB.condExp_finiteExponential times htimes theta htheta lambda j k hjk
  have he : P[(fun ω => f ω * filteredPredictableExponential (B := B) times theta lambda k ω) |
      F (times j)] =ᵐ[P]
      (fun ω => f ω * filteredPredictableExponential (B := B) times theta lambda j ω) := by
    filter_upwards [hp,hc] with ω hω hω'
    exact hω.trans (congrArg (f ω * ·) hω')
  exact (integral_condExp hm).symm.trans (integral_congr_ae he)

/-- At an actual grid cell, a terminal finite density gives the compensated
Gaussian test law with every bounded full-past test. All real tilts and repeated
nodes are included; no bound on the measurable coefficients is required. -/
theorem IsFilteredBrownianPath.finiteExponential_compensated_cell (hB : IsFilteredBrownianPath hab F Q B)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (lambda : ℝ)
    (j : Fin N) (k : Fin (N+1)) (hjk : j.succ≤k)
    (f : Ω → ℝ)
    (hf : Measurable[F (times j.castSucc)] f)
    (M : ℝ) (hM : ∀ ω, ‖f ω‖≤M)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖≤C) :
    Integrable (fun ω => f ω * filteredPredictableExponential (B := B) times theta lambda k ω *
      φ (filteredDriverIncrement (B := B) (times j.castSucc) (times j.succ) ω -
        (lambda*((times j.succ).val-(times j.castSucc).val)) • theta j ω))
      Q ∧
    (∫ ω, f ω * filteredPredictableExponential (B := B) times theta lambda k ω *
      φ (filteredDriverIncrement (B := B) (times j.castSucc) (times j.succ) ω -
        (lambda*((times j.succ).val-(times j.castSucc).val)) • theta j ω)
      ∂Q) =
      (∫ ω, f ω * filteredPredictableExponential (B := B) times theta lambda k ω
        ∂Q) *
      (∫ g, φ (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g) ∂stdGaussian (EuclideanSpace ℝ ι)) := by
  let : IsProbabilityMeasure Q := hB.probability
  let P := Q
  let Z := filteredPredictableExponential (B := B) times theta lambda
  let D := fun ω => filteredDriverIncrement (B := B) (times j.castSucc) (times j.succ) ω -
    (lambda*((times j.succ).val-(times j.castSucc).val)) • theta j ω
  let T := fun ω => f ω * φ (D ω)
  have hjs : j.castSucc≤j.succ := Nat.le_succ _
  have hst := htimes hjs
  have hfil := F.mono hst
  have hfglobal := hf.mono (F.le (times j.castSucc)) le_rfl
  have hT : Measurable[F (times j.succ)] T := by
    have hf' := hf.mono hfil le_rfl
    have ht' := (htheta j).mono hfil le_rfl
    have hb1 := (hB.adapted (times j.castSucc)).measurable.mono hfil le_rfl
    have hb2 := (hB.adapted (times j.succ)).measurable
    have hs : Measurable[F (times j.succ)]
        (fun ω => (lambda*((times j.succ).val-(times j.castSucc).val)) • theta j ω) :=
      by
        exact Measurable.smul (measurable_const : Measurable[F (times j.succ)]
          (fun _ : Ω => (lambda*((times j.succ).val-(times j.castSucc).val) : ℝ))) ht'
    exact hf'.mul (hφ.comp ((hb2.sub hb1).sub hs))
  have hTB : ∀ ω, ‖T ω‖≤M*C := by
    intro ω
    dsimp only [T]
    rw [norm_mul]
    exact mul_le_mul (hM ω) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hM ω))
  have hfuture := hB.finiteExponential_weighted_prefix times htimes theta htheta
    lambda j.succ k hjk T hT (M*C) hTB
  have hpast := hB.finiteExponential_weighted_prefix times htimes theta htheta
    lambda j.castSucc k (hjs.trans hjk) f hf M hM
  have hZmeas := measurable_filteredPredictableExponential_at times htimes theta htheta hB lambda j.castSucc
  have hZint := (hB.finiteExponential_mass times htimes theta htheta lambda j.castSucc).1
  have hprefix : Integrable (fun ω => f ω * Z j.castSucc ω) P :=
    hZint.bdd_mul hfglobal.aestronglyMeasurable (Filter.Eventually.of_forall hM)
  have hstep := hB.weighted_compensated_test hst lambda (theta j)
    (fun ω => f ω * Z j.castSucc ω) (htheta j) (hf.mul hZmeas) hprefix φ hφ C hC
  have hTmul (r : Fin (N+1)) : (fun ω => T ω * Z r ω) =
      (fun ω => f ω * Z r ω * φ (D ω)) := by funext ω; dsimp only [T]; ring
  have hstepmul : (fun ω => (f ω * Z j.castSucc ω) *
      filteredStepExponential (B := B) (times j.castSucc) (times j.succ) lambda (theta j) ω * φ (D ω)) =
      (fun ω => f ω * Z j.succ ω * φ (D ω)) := by
    funext ω
    dsimp only [Z]
    rw [filteredPredictableExponential_succ]
    unfold filteredStepExponential filteredDriverIncrement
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
