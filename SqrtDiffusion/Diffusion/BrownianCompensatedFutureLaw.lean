import SqrtDiffusion.Diffusion.BrownianCompensatedPastTransfer
import SqrtDiffusion.Diffusion.BrownianCompensatedPathLaw
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import SqrtDiffusion.Diffusion.BrownianCompensatedFutureObservation

/-! # Actual compensated future law relative to the original raw history

For bounded progressive coefficients under the literal endpoint exponential tilt,
the compensated future path after any deterministic cut has the constructed
Brownian path law independently of the original raw prefix. The finite producer
is discharged using genuine bounded approximation, fixed-weight convergence and
literal interval-integral cancellation. No localization or simulator-law claim.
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

private theorem vectorPathLaw_eq_of_grid_increments {ι : Type*} [Fintype ι]
    {a b : ℝ} (hab : a ≤ b) (P R : Measure (VectorPath a b ι))
    [IsFiniteMeasure P] [IsFiniteMeasure R]
    (hP : ∀ᵐ w ∂P, w ⟨a, le_rfl, hab⟩ = 0)
    (hR : ∀ᵐ w ∂R, w ⟨a, le_rfl, hab⟩ = 0)
    (hinc : ∀ (n : ℕ) (obs : Fin (n+1) → Icc a b), Monotone obs →
      obs 0 = ⟨a, le_rfl, hab⟩ →
      P.map (fun w => fun j : Fin n => w (obs j.succ) - w (obs j.castSucc)) =
      R.map (fun w => fun j : Fin n => w (obs j.succ) - w (obs j.castSucc))) : P = R := by
  classical
  apply continuousPathLaw_ext
  intro I
  let e := I.orderIsoOfFin rfl
  let obs : Fin (I.card+1) → Icc a b := Fin.cons ⟨a, le_rfl, hab⟩ (fun j => (e j).val)
  have hmono : Monotone obs := by
    intro i j hij
    induction i using Fin.cases with
    | zero => exact (obs j).property.1
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j => exact e.monotone (Fin.succ_le_succ_iff.mp hij)
  have hfirst : obs 0 = ⟨a, le_rfl, hab⟩ := rfl
  let inc := fun (w : VectorPath a b ι) (j : Fin I.card) => w (obs j.succ) - w (obs j.castSucc)
  let recon := fun (v : Fin I.card → EuclideanSpace ℝ ι) (i : I) => Fin.partialSum v (e.symm i).succ
  have hm : Measurable inc := by
    apply Measurable.of_eval
    intro j
    exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hr : Measurable recon := by
    have hp (j : Fin (I.card+1)) : Measurable (fun v : Fin I.card → EuclideanSpace ℝ ι => Fin.partialSum v j) := by
      induction j using Fin.inductionOn with
      | zero => simp
      | succ j ih =>
        simp only [Fin.partialSum_succ]
        exact ih.add (measurable_pi_apply j)
    exact Measurable.of_eval (fun i => hp (e.symm i).succ)
  have hrec (w : VectorPath a b ι) (hw : w ⟨a, le_rfl, hab⟩ = 0) :
      recon (inc w) = I.restrict (w : Icc a b → EuclideanSpace ℝ ι) := by
    have hp (j : Fin (I.card+1)) : Fin.partialSum (inc w) j = w (obs j) := by
      induction j using Fin.inductionOn with
      | zero => simpa [hfirst] using hw.symm
      | succ j ih => rw [Fin.partialSum_succ, ih]; dsimp only [inc]; abel
    funext i
    change Fin.partialSum (inc w) (e.symm i).succ = w i.val
    rw [hp]
    simp [obs]
  have he := congrArg (Measure.map recon) (hinc I.card obs hmono hfirst)
  rw [Measure.map_map hr hm, Measure.map_map hr hm] at he
  calc
    P.map (fun w : VectorPath a b ι => I.restrict (w : Icc a b → EuclideanSpace ℝ ι)) = P.map (recon ∘ inc) :=
      Measure.map_congr (hP.mono fun w hw => (hrec w hw).symm)
    _ = R.map (recon ∘ inc) := he
    _ = R.map (fun w : VectorPath a b ι => I.restrict (w : Icc a b → EuclideanSpace ℝ ι)) :=
      Measure.map_congr (hR.mono fun w hw => hrec w hw)

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

/-- The actual terminal compensated increment-vector law is identified once the
literal approximating finite tilted laws have the stated original Brownian law.
Observation times may repeat, be unordered, or form an empty increment vector. -/
private theorem actual_restricted_future_increment_limit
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
    (A : Set (H × VectorPath a b ι)) (hA : MeasurableSet A)
    (hfinite : ∀ n,
      (((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential (times n) (coeff n) lambda (Fin.last (N n)) ω))).restrict A).map
        (fun ω => fun j : Fin M => brownianIncrement (obs j.castSucc) (obs j.succ) ω - lambda •
          ((∫ u in Icc a (obs j.succ).val, brownianPredictableField (times n) (coeff n) u ω) -
            (∫ u in Icc a (obs j.castSucc).val, brownianPredictableField (times n) (coeff n) u ω))) =
      ((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential (times n) (coeff n) lambda (Fin.last (N n)) ω))) A •
      (vectorPathLaw hab ι).map (fun w => fun j : Fin M => w (obs j.succ) - w (obs j.castSucc))) :
    ((brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).restrict A).map
      (fun ω => fun j : Fin M => brownianIncrement (obs j.castSucc) (obs j.succ) ω - lambda •
        ((∫ u in Icc a (obs j.succ).val, intervalZero Theta u ω) -
          (∫ u in Icc a (obs j.castSucc).val, intervalZero Theta u ω))) =
    (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda) A •
      (vectorPathLaw hab ι).map (fun w => fun j : Fin M => w (obs j.succ) - w (obs j.castSucc)) := by
  classical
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
  let _ : IsFiniteMeasure (Q A • (vectorPathLaw hab ι).map W) :=
    ((vectorPathLaw hab ι).map W).smul_finite (measure_ne_top Q A)
  apply finiteVectorLaw_eq_of_product_tests
  intro φ
  have hφ : Continuous (fun v : Fin M → EuclideanSpace ℝ ι => ∏ j, φ j (v j)) := by
    exact continuous_finsetProd _ (fun j _ => (φ j).continuous.comp (continuous_apply j))
  rw [integral_map hX.aemeasurable hφ.aestronglyMeasurable,
    integral_smul_measure, integral_map hW.aemeasurable hφ.aestronglyMeasurable]
  have he (n : ℕ) : (∫ ω, ∏ j, φ j (Xn n ω j) ∂(Qn n).restrict A) =
      (Qn n A).toReal • ∫ w, ∏ j, φ j (W w j) ∂vectorPathLaw hab ι := by
    rw [← integral_map (hXn n).aemeasurable hφ.aestronglyMeasurable,
      hfinite n, integral_smul_measure, integral_map hW.aemeasurable hφ.aestronglyMeasurable]
  have ht := tendsto_integral_brownianCompensated_measurable_product_test hab μ Theta hTheta hK hbound
    N times htimes coeff hcoeff hcb hfirst hL2 lambda M obs
    (A.indicator (fun _ => (1:ℝ))) (measurable_const.indicator hA) 1
    (fun ω => by by_cases h : ω ∈ A <;> simp [h]) (fun j => φ j)
    (fun j => (φ j).continuous) (fun j => ‖φ j‖) (fun j x => (φ j).norm_coe_le_norm x)
  have hind (f : H × VectorPath a b ι → ℝ) (R : Measure (H × VectorPath a b ι)) :
      (∫ ω, A.indicator (fun _ => (1:ℝ)) ω * f ω ∂R) = ∫ ω, f ω ∂R.restrict A := by
    rw [← integral_indicator hA]
    congr 1
    funext ω
    by_cases h : ω ∈ A <;> simp [h]
  simp only [hind] at ht
  change Tendsto (fun n => ∫ ω, ∏ j, φ j (Xn n ω j) ∂(Qn n).restrict A) atTop
    (𝓝 (∫ ω, ∏ j, φ j (X ω j) ∂Q.restrict A)) at ht
  simp only [he] at ht
  have hm := tendsto_integral_brownianCompensated_measurable_product_test hab μ Theta hTheta hK hbound
    N times htimes coeff hcoeff hcb hfirst hL2 lambda 0 (fun _ => obs 0)
    (A.indicator (fun _ => (1:ℝ))) (measurable_const.indicator hA) 1
    (fun ω => by by_cases h : ω ∈ A <;> simp [h])
    (fun _ _ => 1) (fun _ => continuous_const) (fun _ => 1) (fun _ _ => by simp)
  simp only [Fin.prod_univ_zero, mul_one, integral_indicator_const (1:ℝ) hA, smul_eq_mul, mul_one] at hm
  have hc := hm.mul_const (∫ w, ∏ j, φ j (W w j) ∂vectorPathLaw hab ι)
  exact tendsto_nhds_unique ht hc

private theorem actual_restricted_future_path_of_increment_laws
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)
    (s : Icc a b) (A : Set (H × VectorPath a b ι))
    (hinc : ∀ (M : ℕ) (obs : Fin (M+1) → Icc a b), (∀ j, s ≤ obs j) →
      ((brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).restrict A).map
        (fun ω => fun j : Fin M => brownianIncrement (obs j.castSucc) (obs j.succ) ω - lambda •
          ((∫ u in Icc a (obs j.succ).val, intervalZero Theta u ω) -
            (∫ u in Icc a (obs j.castSucc).val, intervalZero Theta u ω))) =
      (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda) A •
        (vectorPathLaw hab ι).map (fun w => fun j : Fin M => w (obs j.succ)-w (obs j.castSucc))) :
    ((brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).restrict A).map
      (fun ω => vectorFuture s.property.1 s.property.2
        (brownianCompensatedPath hab Theta hTheta hK hbound lambda ω)) =
    (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda) A •
      vectorPathLaw s.property.2 ι := by
  let Q := brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let X := brownianCompensatedPath hab Theta hTheta hK hbound lambda
  let F := fun ω => vectorFuture s.property.1 s.property.2 (X ω)
  let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let _ : IsFiniteMeasure (Q A • vectorPathLaw s.property.2 ι) :=
    (vectorPathLaw s.property.2 ι).smul_finite (measure_ne_top Q A)
  have hX : Measurable X := measurable_brownianCompensatedPath hab Theta hTheta hK hbound lambda
  have hF : Measurable F := (measurable_vectorFuture s.property.1 s.property.2).comp hX
  have hν : (vectorPathLaw hab ι).map (vectorFuture s.property.1 s.property.2) =
      vectorPathLaw s.property.2 ι := by
    have h := congrArg (Measure.map Prod.snd) (vectorPathLaw_cut (ι:=ι) s.property.1 s.property.2)
    rw [Measure.map_map measurable_snd
      ((measurable_vectorPast s.property.2).prodMk (measurable_vectorFuture s.property.1 s.property.2))] at h
    simpa only [Function.comp_def, Measure.map_snd_prod, measure_univ, one_smul] using h
  have hzero : ∀ᵐ w ∂(Q.restrict A).map F, w ⟨s.val, le_rfl, s.property.2⟩ = 0 := by
    apply (ae_map_iff hF.aemeasurable
      ((isClosed_eq (continuous_eval_const _) continuous_const).measurableSet)).mpr
    apply Eventually.of_forall
    intro ω
    change X ω s - X ω s = 0
    exact sub_self _
  apply vectorPathLaw_eq_of_grid_increments s.property.2 ((Q.restrict A).map F)
    (Q A • vectorPathLaw s.property.2 ι) hzero
    (Measure.ae_smul_measure (vectorPathLaw_initial (ι:=ι) s.property.2) (Q A))
  intro M obs _ _
  let lift : Icc s.val b → Icc a b := fun u => ⟨u.val, s.property.1.trans u.property.1, u.property.2⟩
  have hm : Measurable (fun w : VectorPath s.val b ι => fun j : Fin M => w (obs j.succ)-w (obs j.castSucc)) :=
    Measurable.of_eval fun j => (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  rw [Measure.map_map hm hF, Measure.map_smul (Q A) hm.aemeasurable, ← hν,
    Measure.map_map hm (measurable_vectorFuture s.property.1 s.property.2)]
  have he (ω : H × VectorPath a b ι) (j : Fin M) :
      F ω (obs j.succ) - F ω (obs j.castSucc) =
      brownianIncrement (lift (obs j.castSucc)) (lift (obs j.succ)) ω - lambda •
        ((∫ u in Icc a (lift (obs j.succ)).val, intervalZero Theta u ω) -
          (∫ u in Icc a (lift (obs j.castSucc)).val, intervalZero Theta u ω)) := by
    change (X ω (lift (obs j.succ)) - X ω s) - (X ω (lift (obs j.castSucc)) - X ω s) = _
    simp only [X, brownianCompensatedPath_apply, brownianIncrement, smul_sub]
    abel
  have hr (w : VectorPath a b ι) (j : Fin M) :
      vectorFuture s.property.1 s.property.2 w (obs j.succ) -
        vectorFuture s.property.1 s.property.2 w (obs j.castSucc) =
      w (lift (obs j.succ)) - w (lift (obs j.castSucc)) := by
    change (w (lift (obs j.succ)) - w s) - (w (lift (obs j.castSucc)) - w s) = _
    abel
  simpa only [Function.comp_def, he, hr] using hinc M (fun j => lift (obs j)) (fun j => (obs j).property.1)

private theorem actual_joint_future_path_of_restricted_laws
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)
    (s : Icc a b)
    (hrest : ∀ (A : Set (H × VectorPath a b ι)),
      MeasurableSet[brownianHistoryFiltration hab s] A →
      ((brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).restrict A).map
        (fun ω => vectorFuture s.property.1 s.property.2
          (brownianCompensatedPath hab Theta hTheta hK hbound lambda ω)) =
      (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda) A •
        vectorPathLaw s.property.2 ι) :
    (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).map
      (fun ω => (prefixObservation s ω, vectorFuture s.property.1 s.property.2
        (brownianCompensatedPath hab Theta hTheta hK hbound lambda ω))) =
    ((brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).map
      (prefixObservation s)).prod (vectorPathLaw s.property.2 ι) := by
  let Q := brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let X := brownianCompensatedPath hab Theta hTheta hK hbound lambda
  let F := fun ω => vectorFuture s.property.1 s.property.2 (X ω)
  let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hF : Measurable F := (measurable_vectorFuture s.property.1 s.property.2).comp
    (measurable_brownianCompensatedPath hab Theta hTheta hK hbound lambda)
  apply Measure.ext_prod
  intro S T hS hT
  have h := congrArg (fun R : Measure (VectorPath s.val b ι) => R T)
    (hrest ((prefixObservation s) ⁻¹' S) ((measurable_prefixObservation_at hab s) hS))
  rw [Measure.map_apply hF hT, Measure.restrict_apply (hF hT), Measure.smul_apply] at h
  rw [Measure.map_apply ((measurable_prefixObservation s).prodMk hF) (hS.prod hT),
    Measure.prod_prod, Measure.map_apply (measurable_prefixObservation s) hS]
  convert h using 1
  congr 1
  ext ω
  simp [Set.mem_prod, and_comm]

private theorem integrable_finite_field {ι H : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
    (times : Fin (N+1) → Icc a b)
    (coeff : Fin N → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (ω : H × VectorPath a b ι) :
    Integrable (fun u => brownianPredictableField times coeff u ω) volume := by
  classical
  have he : (fun u => brownianPredictableField times coeff u ω) =
      fun u => ∑ j : Fin N, (Ico (times j.castSucc).val (times j.succ).val).indicator
        (fun _ : ℝ => coeff j ω) u := by
    funext u
    simp only [brownianPredictableField, Set.indicator, mem_Ico]
  rw [he]
  apply integrable_finsetSum
  intro j _
  exact (integrable_indicator_iff measurableSet_Ico).2
    (integrable_const (μ := volume.restrict (Ico (times j.castSucc).val (times j.succ).val)) (coeff j ω))
private theorem integral_interval_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : Integrable f volume) {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t) :
    (∫ u in Icc s t, f u) = (∫ u in Icc a t, f u) - ∫ u in Icc a s, f u := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (has.trans hst),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le has]
  exact (intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable).symm


/-- Under the actual terminal tilt, the compensated future path is Brownian
independently of every event in the original raw history at the cut time. -/
theorem brownianCompensatedPath_restricted_future_law
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)
    (s : Icc a b) (A : Set (H × VectorPath a b ι))
    (hA : MeasurableSet[brownianHistoryFiltration hab s] A) :
    ((brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).restrict A).map
      (fun ω => vectorFuture s.property.1 s.property.2
        (brownianCompensatedPath hab Theta hTheta hK hbound lambda ω)) =
    (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda) A •
      vectorPathLaw s.property.2 ι := by
  obtain ⟨N, times, coeff, ht, hfirst, _, hc, hcb, _, hL2⟩ :=
    exists_brownianPredictableApproximation hab μ Theta hTheta hK hbound
  apply actual_restricted_future_path_of_increment_laws hab μ Theta hTheta hK hbound lambda s A
  intro M obs hs
  apply actual_restricted_future_increment_limit hab μ Theta hTheta hK hbound
    N times ht coeff hc hcb hfirst hL2 lambda M obs A
    (((brownianHistoryFiltration hab).le s) A hA)
  intro n
  let D := fun (r : Icc a b) ω => ∫ u in Icc a r.val, brownianPredictableField (times n) (coeff n) u ω
  let T := fun (v : Fin (M+1) → EuclideanSpace ℝ ι) (j : Fin M) => v j.succ - v j.castSucc
  have hT : Measurable T := Measurable.of_eval fun j =>
    (measurable_pi_apply j.succ).sub (measurable_pi_apply j.castSucc)
  have hD (r : Icc a b) : Measurable (fun ω => ∫ u in Icc s.val r.val,
      brownianPredictableField (times n) (coeff n) u ω) :=
    (measurable_brownianPredictableField hab (times n) (coeff n) (hc n)).stronglyMeasurable.integral_prod_left.measurable
  have hB (r : Icc a b) : Measurable (brownianValue (H:=H) (ι:=ι) r) :=
    (measurable_brownianValue_at hab (s:=r) (t:=r) le_rfl).mono ((brownianHistoryFiltration hab).le r) le_rfl
  have hY : Measurable (fun ω q => brownianValue (obs q) ω-brownianValue s ω-lambda •
      ∫ u in Icc s.val (obs q).val, brownianPredictableField (times n) (coeff n) u ω) :=
    Measurable.of_eval fun q => ((hB _).sub (hB _)).sub ((hD _).const_smul lambda)
  have hY0 : Measurable (fun ω q => brownianValue (obs q) ω-brownianValue s ω) :=
    Measurable.of_eval fun q => (hB _).sub (hB _)
  have h := congrArg (Measure.map T)
    (brownianPredictableExponential_compensated_future_observationLaw hab μ
      (times n) (ht n) (coeff n) (hc n) lambda s obs hs A hA)
  rw [Measure.map_map hT hY, Measure.map_smul _ hT.aemeasurable,
    Measure.map_map hT hY0] at h
  have he (ω : H × VectorPath a b ι) (j : Fin M) :
      (brownianValue (obs j.succ) ω-brownianValue s ω-lambda •
        ∫ u in Icc s.val (obs j.succ).val, brownianPredictableField (times n) (coeff n) u ω) -
      (brownianValue (obs j.castSucc) ω-brownianValue s ω-lambda •
        ∫ u in Icc s.val (obs j.castSucc).val, brownianPredictableField (times n) (coeff n) u ω) =
      brownianIncrement (obs j.castSucc) (obs j.succ) ω - lambda •
        (D (obs j.succ) ω-D (obs j.castSucc) ω) := by
    rw [integral_interval_difference _ (integrable_finite_field (times n) (coeff n) ω) s.property.1 (hs _),
      integral_interval_difference _ (integrable_finite_field (times n) (coeff n) ω) s.property.1 (hs _)]
    simp only [brownianIncrement, smul_sub]
    dsimp only [D]
    abel
  have hr (ω : H × VectorPath a b ι) (j : Fin M) :
      (brownianValue (obs j.succ) ω-brownianValue s ω) -
      (brownianValue (obs j.castSucc) ω-brownianValue s ω) =
      ω.2 (obs j.succ)-ω.2 (obs j.castSucc) := by
    simp only [brownianValue]
    abel
  simp only [Function.comp_def, T, he, hr] at h
  have hW : Measurable (fun w : VectorPath a b ι => fun j : Fin M =>
      w (obs j.succ)-w (obs j.castSucc)) :=
    Measurable.of_eval fun j => (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hz := (Measure.map_map (μ:=μ.prod (vectorPathLaw hab ι)) hW measurable_snd).symm
  simp only [Measure.map_snd_prod, measure_univ, one_smul] at hz
  exact h.trans (congrArg (fun R => _ • R) hz)

/-- Joint law of the original raw prefix and the actual compensated future.
The prefix marginal is its law under the terminal tilt. -/
theorem brownianCompensatedPath_joint_future_law
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)
    (s : Icc a b) :
    (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).map
      (fun ω => (prefixObservation s ω, vectorFuture s.property.1 s.property.2
        (brownianCompensatedPath hab Theta hTheta hK hbound lambda ω))) =
    ((brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).map
      (prefixObservation s)).prod (vectorPathLaw s.property.2 ι) := by
  apply actual_joint_future_path_of_restricted_laws hab μ Theta hTheta hK hbound lambda s
  intro A hA
  exact brownianCompensatedPath_restricted_future_law hab μ Theta hTheta hK hbound lambda s A hA

end SqrtDiffusion.Diffusion
