import SqrtDiffusion.Diffusion.BrownianCompensatedProductTransfer
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! # Actual increment-vector law identification from finite tilted laws

The finite-law premise uses literal finite exponential tilts and their actual
integrated drift. Bounded continuous product tests pass to the constructed
terminal tilt; finite-product measure determination then identifies its vector
law. No arbitrary-time finite Gaussian identity is assumed silently.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology

private theorem finiteVectorLaw_eq_of_product_tests {ι : Type*} [Fintype ι]
    (M : ℕ) (P R : Measure (Fin M → EuclideanSpace ℝ ι))
    [IsFiniteMeasure P] [IsFiniteMeasure R]
    (h : ∀ φ : Fin M → BoundedContinuousFunction (EuclideanSpace ℝ ι) ℝ,
      (∫ v, ∏ j, φ j (v j) ∂P) = ∫ v, ∏ j, φ j (v j) ∂R) : P = R := by
  let e := (MeasurableEquiv.prodPUnit (α:=Fin M → EuclideanSpace ℝ ι)).symm
  apply e.map_measurableEquiv_injective
  apply Measure.ext_of_integral_prod_mul_boundedContinuousFunction
  intro φ g
  rw [integral_map_equiv, integral_map_equiv]
  change (∫ v, (∏ j, φ j (v j)) * g PUnit.unit ∂P) =
    ∫ v, (∏ j, φ j (v j)) * g PUnit.unit ∂R
  rw [integral_mul_const, integral_mul_const, h φ]

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

/-- The actual terminal compensated increment-vector law is identified once the
literal approximating finite tilted laws have the stated original Brownian law.
Observation times may repeat, be unordered, or form an empty increment vector. -/
theorem brownianCompensatedIncrement_law_of_finite_laws
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K)
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n+1) → Icc a b)
    (htimes : ∀ n, Monotone (times n))
    (coeff : (n : ℕ) → Fin (N n) → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hcoeff : ∀ n j, Measurable[brownianHistoryFiltration hab (times n j.castSucc)] (coeff n j))
    (hcb : ∀ n j ω, ‖coeff n j ω‖ ≤ K)
    (hfirst : ∀ n, (times n 0).val = a)
    (hL2 : Tendsto (fun n => ∫ p : ℝ × (H × VectorPath a b ι),
      ‖brownianPredictableField (times n) (coeff n) p.1 p.2 - intervalZero Theta p.1 p.2‖ ^ 2
        ∂((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι)))) atTop (𝓝 (0:ℝ)))
    (lambda : ℝ) (M : ℕ) (obs : Fin (M+1) → Icc a b)
    (hfinite : ∀ n,
      ((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential (times n) (coeff n) lambda (Fin.last (N n)) ω))).map
        (fun ω => fun j : Fin M => brownianIncrement (obs j.castSucc) (obs j.succ) ω - lambda •
          ((∫ u in Icc a (obs j.succ).val, brownianPredictableField (times n) (coeff n) u ω) -
            (∫ u in Icc a (obs j.castSucc).val, brownianPredictableField (times n) (coeff n) u ω))) =
      (vectorPathLaw hab ι).map (fun w => fun j : Fin M => w (obs j.succ) - w (obs j.castSucc))) :
    (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).map
      (fun ω => fun j : Fin M => brownianIncrement (obs j.castSucc) (obs j.succ) ω - lambda •
        ((∫ u in Icc a (obs j.succ).val, intervalZero Theta u ω) -
          (∫ u in Icc a (obs j.castSucc).val, intervalZero Theta u ω))) =
    (vectorPathLaw hab ι).map (fun w => fun j : Fin M => w (obs j.succ) - w (obs j.castSucc)) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let Q := brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let Qn := fun n => P.withDensity (fun ω => ENNReal.ofReal
    (brownianPredictableExponential (times n) (coeff n) lambda (Fin.last (N n)) ω))
  let dn := fun n (r : Icc a b) ω => ∫ u in Icc a r.val, brownianPredictableField (times n) (coeff n) u ω
  let d := fun (r : Icc a b) ω => ∫ u in Icc a r.val, intervalZero Theta u ω
  let Xn := fun n ω (j : Fin M) => brownianIncrement (obs j.castSucc) (obs j.succ) ω -
    lambda • (dn n (obs j.succ) ω-dn n (obs j.castSucc) ω)
  let X := fun ω (j : Fin M) => brownianIncrement (obs j.castSucc) (obs j.succ) ω -
    lambda • (d (obs j.succ) ω-d (obs j.castSucc) ω)
  let W := fun (w : VectorPath a b ι) (j : Fin M) => w (obs j.succ)-w (obs j.castSucc)
  have hdn (n : ℕ) (r : Icc a b) : Measurable (dn n r) :=
    (measurable_brownianPredictableField hab (times n) (coeff n) (hcoeff n)).stronglyMeasurable.integral_prod_left.measurable
  have hd (r : Icc a b) : Measurable (d r) :=
    (measurable_intervalZero Theta (measurable_process _ hab Theta hTheta)).stronglyMeasurable.integral_prod_left.measurable
  have hb (r : Icc a b) : Measurable (brownianValue (H:=H) (ι:=ι) r) :=
    (measurable_brownianValue_at hab (s:=r) (t:=r) le_rfl).mono ((brownianHistoryFiltration hab).le r) le_rfl
  have hXn (n : ℕ) : Measurable (Xn n) := Measurable.of_eval fun j =>
    ((hb _).sub (hb _)).sub ((hdn n _).sub (hdn n _) |>.const_smul lambda)
  have hX : Measurable X := Measurable.of_eval fun j =>
    ((hb _).sub (hb _)).sub ((hd _).sub (hd _) |>.const_smul lambda)
  have hW : Measurable W := Measurable.of_eval fun j =>
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  apply finiteVectorLaw_eq_of_product_tests
  intro φ
  have hφ : Continuous (fun v : Fin M → EuclideanSpace ℝ ι => ∏ j, φ j (v j)) := by
    exact continuous_finsetProd _ (fun j _ => (φ j).continuous.comp (continuous_apply j))
  rw [integral_map hX.aemeasurable hφ.aestronglyMeasurable,
    integral_map hW.aemeasurable hφ.aestronglyMeasurable]
  have he (n : ℕ) : (∫ ω, ∏ j, φ j (Xn n ω j) ∂Qn n) =
      ∫ w, ∏ j, φ j (W w j) ∂vectorPathLaw hab ι := by
    rw [← integral_map (hXn n).aemeasurable hφ.aestronglyMeasurable,
      hfinite n, integral_map hW.aemeasurable hφ.aestronglyMeasurable]
  have ht := tendsto_integral_brownianCompensated_product_test hab μ Theta hTheta hK hbound
    N times htimes coeff hcoeff hcb hfirst hL2 lambda M obs
    (fun _ => (1:ℝ)) measurable_const 1 (by simp) (fun j => φ j)
    (fun j => (φ j).continuous) (fun j => ‖φ j‖) (fun j x => (φ j).norm_coe_le_norm x)
  simp only [one_mul] at ht
  change Tendsto (fun n => ∫ ω, ∏ j, φ j (Xn n ω j) ∂Qn n) atTop
    (𝓝 (∫ ω, ∏ j, φ j (X ω j) ∂Q)) at ht
  simp only [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end SqrtDiffusion.Diffusion
