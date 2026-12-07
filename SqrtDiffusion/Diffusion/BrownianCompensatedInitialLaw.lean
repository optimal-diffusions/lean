import SqrtDiffusion.Diffusion.BrownianCompensatedPathLaw
import SqrtDiffusion.Diffusion.BrownianCompensatedInitialHistory

/-! # Actual compensated path law with initial history retained

The literal finite tilted measures restricted by a raw F_a event are compared
without normalization. Their finite observation identities pass to the actual
terminal tilt through the existing bounded initial-weight product-test limit.
Finite-vector and continuous-path measure determination preserve the entire
restriction, including null events. Label cylinders then identify the joint law
of the unchanged label and actual compensated path with the original product.
The raw sigma-algebra, probability, actual endpoint density and integrated drift
are unchanged. This proves initial-label independence but does not assert the
Brownian increment property relative to the original filtration at later times.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian ProgressiveAverage Filter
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

private theorem actual_restricted_increment_law
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K)
    (lambda : ℝ) (M : ℕ) (obs : Fin (M+1) → Icc a b)
    (A : Set (H × VectorPath a b ι))
    (hA : MeasurableSet[brownianHistoryFiltration hab ⟨a, le_rfl, hab⟩] A) :
    ((brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).restrict A).map
      (fun ω => fun j : Fin M => brownianIncrement (obs j.castSucc) (obs j.succ) ω - lambda •
        ((∫ u in Icc a (obs j.succ).val, intervalZero Theta u ω) -
          (∫ u in Icc a (obs j.castSucc).val, intervalZero Theta u ω))) =
    ((μ.prod (vectorPathLaw hab ι)).restrict A).map
      (fun ω => fun j : Fin M => brownianIncrement (obs j.castSucc) (obs j.succ) ω) := by
  classical
  obtain ⟨N, times, coeff, htimes, hfirst, _, hcoeff, hcb, _, hL2⟩ :=
    exists_brownianPredictableApproximation hab μ Theta hTheta hK hbound
  have hAg : MeasurableSet A := (brownianHistoryFiltration hab).le _ _ hA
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
  let W := fun (ω : H × VectorPath a b ι) (j : Fin M) => brownianIncrement (obs j.castSucc) (obs j.succ) ω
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
    (hb _).sub (hb _)
  let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hfinite (n : ℕ) : ((Qn n).restrict A).map (Xn n) = (P.restrict A).map W := by
    let T := fun (v : Fin (M+1) → EuclideanSpace ℝ ι) (j : Fin M) => v j.succ - v j.castSucc
    have hT : Measurable T := Measurable.of_eval fun j =>
      (measurable_pi_apply j.succ).sub (measurable_pi_apply j.castSucc)
    have hY : Measurable (fun ω q => brownianValue (obs q) ω-lambda • dn n (obs q) ω) :=
      Measurable.of_eval fun q => (hb _).sub ((hdn n _).const_smul lambda)
    have hY0 : Measurable (fun ω q => brownianValue (obs q) ω) := Measurable.of_eval fun q => hb _
    have h := congrArg (Measure.map T)
      (brownianPredictableExponential_compensated_restricted_observationLaw hab μ
        (times n) (htimes n) (coeff n) (hcoeff n) lambda obs A hA)
    rw [Measure.map_map hT hY, Measure.map_map hT hY0] at h
    have he (ω : H × VectorPath a b ι) (j : Fin M) :
        (brownianValue (obs j.succ) ω-lambda • dn n (obs j.succ) ω) -
          (brownianValue (obs j.castSucc) ω-lambda • dn n (obs j.castSucc) ω) = Xn n ω j := by
      dsimp only [Xn]
      simp only [brownianIncrement, smul_sub]
      abel
    simpa only [Function.comp_def, T, he, W, brownianIncrement] using h
  apply finiteVectorLaw_eq_of_product_tests
  intro φ
  have hφ : Continuous (fun v : Fin M → EuclideanSpace ℝ ι => ∏ j, φ j (v j)) := by
    exact continuous_finsetProd _ (fun j _ => (φ j).continuous.comp (continuous_apply j))
  rw [integral_map hX.aemeasurable hφ.aestronglyMeasurable,
    integral_map hW.aemeasurable hφ.aestronglyMeasurable]
  have he (n : ℕ) : (∫ ω, ∏ j, φ j (Xn n ω j) ∂(Qn n).restrict A) =
      ∫ w, ∏ j, φ j (W w j) ∂P.restrict A := by
    rw [← integral_map (hXn n).aemeasurable hφ.aestronglyMeasurable,
      hfinite n, integral_map hW.aemeasurable hφ.aestronglyMeasurable]
  have ht := tendsto_integral_brownianCompensated_product_test hab μ Theta hTheta hK hbound
    N times htimes coeff hcoeff hcb hfirst hL2 lambda M obs
    (A.indicator (fun _ => (1:ℝ))) (measurable_const.indicator hA) 1
    (fun ω => by by_cases h : ω ∈ A <;> simp [h]) (fun j => φ j)
    (fun j => (φ j).continuous) (fun j => ‖φ j‖) (fun j x => (φ j).norm_coe_le_norm x)
  have hind (f : H × VectorPath a b ι → ℝ) (R : Measure (H × VectorPath a b ι)) :
      (∫ ω, A.indicator (fun _ => (1:ℝ)) ω * f ω ∂R) = ∫ ω, f ω ∂R.restrict A := by
    rw [← integral_indicator hAg]
    congr 1
    funext ω
    by_cases h : ω ∈ A <;> simp [h]
  simp only [hind] at ht
  change Tendsto (fun n => ∫ ω, ∏ j, φ j (Xn n ω j) ∂(Qn n).restrict A) atTop
    (𝓝 (∫ ω, ∏ j, φ j (X ω j) ∂Q.restrict A)) at ht
  simp only [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds


/-- The actual compensated path preserves every unnormalized restriction by an
original initial-history event. Null events need no exceptional branch. -/
theorem brownianCompensatedPath_restricted_initial_law
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)
    (A : Set (H × VectorPath a b ι))
    (hA : MeasurableSet[brownianHistoryFiltration hab ⟨a, le_rfl, hab⟩] A) :
    ((brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).restrict A).map
      (brownianCompensatedPath hab Theta hTheta hK hbound lambda) =
    ((μ.prod (vectorPathLaw hab ι)).restrict A).map Prod.snd := by
  let P := μ.prod (vectorPathLaw hab ι)
  let Q := brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let X := brownianCompensatedPath hab Theta hTheta hK hbound lambda
  let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hX : Measurable X := measurable_brownianCompensatedPath hab Theta hTheta hK hbound lambda
  have hQP : Q ≪ P := (brownianEndpointTiltedMeasure_equivalent hab μ Theta hTheta hK hbound lambda).1
  have hzero : ∀ᵐ ω ∂P, ω.2 ⟨a, le_rfl, hab⟩ = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (vectorPathLaw_initial (ι:=ι) hab)
  have hXzero : ∀ᵐ w ∂(Q.restrict A).map X, w ⟨a, le_rfl, hab⟩ = 0 := by
    apply (ae_map_iff hX.aemeasurable ((isClosed_eq (continuous_eval_const _) continuous_const).measurableSet)).mpr
    filter_upwards [ae_restrict_of_ae (hQP.ae_le hzero)] with ω hω
    change brownianCompensatedPath hab Theta hTheta hK hbound lambda ω _ = 0
    rw [brownianCompensatedPath_initial]
    exact hω
  have hWzero : ∀ᵐ w ∂(P.restrict A).map Prod.snd, w ⟨a, le_rfl, hab⟩ = 0 := by
    apply (ae_map_iff measurable_snd.aemeasurable
      ((isClosed_eq (continuous_eval_const _) continuous_const).measurableSet)).mpr
    exact ae_restrict_of_ae hzero
  apply vectorPathLaw_eq_of_grid_increments hab ((Q.restrict A).map X)
    ((P.restrict A).map Prod.snd) hXzero hWzero
  intro M obs _ _
  have hinc : Measurable (fun w : VectorPath a b ι => fun j : Fin M => w (obs j.succ)-w (obs j.castSucc)) :=
    Measurable.of_eval fun j => (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  rw [Measure.map_map hinc hX, Measure.map_map hinc measurable_snd]
  have he (ω : H × VectorPath a b ι) (j : Fin M) :
      X ω (obs j.succ) - X ω (obs j.castSucc) =
      brownianIncrement (obs j.castSucc) (obs j.succ) ω - lambda •
        ((∫ u in Icc a (obs j.succ).val, intervalZero Theta u ω) -
          (∫ u in Icc a (obs j.castSucc).val, intervalZero Theta u ω)) := by
    simp only [X, brownianCompensatedPath_apply, brownianIncrement, smul_sub]
    abel
  simpa only [Function.comp_def, he, brownianIncrement, brownianValue] using
    actual_restricted_increment_law hab μ Theta hTheta hK hbound lambda M obs A hA

/-- The unchanged initial label and the actual compensated continuous path have
exactly their original product law under the actual terminal tilt. -/
theorem brownianCompensatedPath_joint_label_law
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ) :
    (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).map
      (fun ω => (ω.1, brownianCompensatedPath hab Theta hTheta hK hbound lambda ω)) =
    μ.prod (vectorPathLaw hab ι) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let Q := brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let X := brownianCompensatedPath hab Theta hTheta hK hbound lambda
  let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hX : Measurable X := measurable_brownianCompensatedPath hab Theta hTheta hK hbound lambda
  apply Measure.ext_prod
  intro S T hS hT
  have hA : MeasurableSet[brownianHistoryFiltration hab ⟨a, le_rfl, hab⟩] ((fun ω : H × VectorPath a b ι => ω.1) ⁻¹' S) :=
    (measurable_label_at hab ⟨a, le_rfl, hab⟩ id measurable_id) hS
  have h := congrArg (fun R : Measure (VectorPath a b ι) => R T)
    (brownianCompensatedPath_restricted_initial_law hab μ Theta hTheta hK hbound lambda
      (Prod.fst ⁻¹' S) hA)
  rw [Measure.map_apply hX hT, Measure.map_apply measurable_snd hT,
    Measure.restrict_apply (hX hT), Measure.restrict_apply (measurable_snd hT)] at h
  rw [Measure.map_apply (measurable_fst.prodMk hX) (hS.prod hT)]
  convert h using 1 <;> congr 1 <;> ext ω <;> simp [Set.mem_prod, and_comm]

end SqrtDiffusion.Diffusion
