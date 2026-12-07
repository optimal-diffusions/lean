import SqrtDiffusion.Corrector.NovemberPathScoreMarginal
import SqrtDiffusion.Corrector.NovemberImplementedEndpoint
import SqrtDiffusion.Corrector.NovemberBoundedPerturbationHellinger
import SqrtDiffusion.Corrector.NovemberExactClippedComparison

/-! # The learned clipped corrector from the exact law

For the same affine guide, compare the two weak solutions whose residuals are
projected onto the same ball. Girsanov controls their path distance under the
exact-*clipped* law. The bounded-loss transfer changes that expectation to the
original exact law. The input on the learned field is only relative Borel
measurability and an exact-law score-energy budget (a lower integral): it need
not be bounded, continuous, or integrable on every possible continuous path.
-/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {h : ℝ}

/-- Actual difference between the learned and exact residuals *after* clipping. -/
def clippedResidualDifference (R : ℝ) (gLearn g : ℝ → E → E) (u : ℝ) (y : E) : E :=
  clipField R gLearn u y - clipField R g u y

private theorem difference_rel_measurable {R : ℝ} {gLearn g : ℝ → E → E}
    (hm : Measurable (fun p : Icc 0 h × E => gLearn p.1 p.2))
    (hg : Measurable (fun p : Icc 0 h × E => g p.1 p.2)) :
    Measurable (fun p : Icc 0 h × E => clippedResidualDifference R gLearn g p.1 p.2) :=
  (measurable_radialClip (R := fun _ => R) measurable_const hm).sub
    (measurable_radialClip (R := fun _ => R) measurable_const hg)

private theorem physical_energy_measurable {f : ℝ → E → E}
    (hf : Measurable (fun p : Icc 0 h × E => f p.1 p.2)) :
    Measurable (pathDriftEnergyReal (h := h) f (fun _ _ => 0)) := by
  have he := funext (pathDriftEnergyReal_intervalDriftExtension (h := h) f (fun _ _ => 0))
  rw [← he]
  exact measurable_pathDriftEnergyReal _ _ (measurable_intervalDriftExtension f hf)
    (measurable_intervalDriftExtension (fun _ _ => 0) measurable_const)

/-- Deterministic bound used in the transfer between path laws. -/
theorem clippedResidualDifference_energy_le (hh : 0 ≤ h) {R : ℝ} (hR : 0 ≤ R)
    (gLearn g : ℝ → E → E) (w : VectorPath 0 h ι) :
    pathDriftEnergyReal (clippedResidualDifference R gLearn g) (fun _ _ => 0) w ≤
      h * (2 * R) ^ 2 := by
  unfold pathDriftEnergyReal
  calc
    _ ≤ ∫ _u in Icc (0 : ℝ) h, (2*R)^2 := by
      apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      simp only [intervalZero,hu,dite_true,sub_zero,clippedResidualDifference,clipField]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_radialClip_sub_le_two_mul hR _ _) 2
    _ = _ := by
      rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,Real.volume_real_Icc_of_le hh,
        sub_zero]

/-- Pathwise comparison to the *unclipped* lower-integral score error. Using
an extended integral here avoids Lean's totalized Bochner integral on paths
where the learned residual has infinite energy. -/
theorem ofReal_clippedResidualDifference_energy_le {R : ℝ} (hR : 0 ≤ R)
    (gLearn g : ℝ → E → E)
    (hm : Measurable (fun p : Icc 0 h × E => gLearn p.1 p.2))
    (hg : Measurable (fun p : Icc 0 h × E => g p.1 p.2)) (w : VectorPath 0 h ι) :
    ENNReal.ofReal (pathDriftEnergyReal (clippedResidualDifference R gLearn g) (fun _ _ => 0) w) ≤
      pathDriftEnergy gLearn g w := by
  let d := clippedResidualDifference R gLearn g
  let z : ℝ → E → E := fun _ _ => 0
  have hd := difference_rel_measurable (R := R) hm hg
  have hdL : IsLocallyBoundedDrift h d := fun p =>
    ⟨univ,isOpen_univ,mem_univ p,2*R,by positivity,fun q _ => norm_radialClip_sub_le_two_mul hR _ _⟩
  have hzL : IsLocallyBoundedDrift h z := fun p =>
    ⟨univ,isOpen_univ,mem_univ p,0,le_rfl,fun _ _ => by simp [z]⟩
  have hconvert := ofReal_pathDriftEnergyReal (intervalDriftExtension (h := h) d)
    (intervalDriftExtension (h := h) z) (measurable_intervalDriftExtension _ hd)
    (measurable_intervalDriftExtension _ measurable_const) hdL.with_intervalDriftExtension
    hzL.with_intervalDriftExtension w
  simp only [pathDriftEnergyReal_intervalDriftExtension,pathDriftEnergy_intervalDriftExtension] at hconvert
  change ENNReal.ofReal (pathDriftEnergyReal d z w) ≤ _
  rw [hconvert]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  simp only [intervalZero,hu,dite_true,d,z,sub_zero,clippedResidualDifference,clipField]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_radialClip_sub_le hR _ _) 2)

section WeakLaws
variable {ΩR ΩQ : Type*} [MeasurableSpace ΩR] [MeasurableSpace ΩQ]
variable {η : ℝ} {hh : 0 ≤ h} {x : EuclideanSpace ℝ ι}
variable {FR : Filtration (Icc 0 h) (inferInstance : MeasurableSpace ΩR)}
variable {FQ : Filtration (Icc 0 h) (inferInstance : MeasurableSpace ΩQ)}
variable {μR : Measure ΩR} {μQ : Measure ΩQ}
variable {BR ZR : ΩR → VectorPath 0 h ι} {BQ ZQ : ΩQ → VectorPath 0 h ι}

/-- The paper's learned path comparison. `P` is any exact comparator law: no
weak realization of it is needed until the separate Gaussian-overflow lemma.
Both clipped laws, by contrast, are literal solutions on physical path space.
Only the final score budget is an input, not an H² or KL estimate. -/
theorem learnedClipped_path_hellinger (P : Measure (VectorPath 0 h ι)) [IsProbabilityMeasure P]
    (hη : 0 < η) {R : ℝ} (hR : 0 ≤ R) (b g gLearn : ℝ → E → E)
    (hb : Measurable (fun p : Icc 0 h × E => b p.1 p.2))
    (hg : Measurable (fun p : Icc 0 h × E => g p.1 p.2))
    (hm : Measurable (fun p : Icc 0 h × E => gLearn p.1 p.2))
    (hbLocal : IsLocallyBoundedDrift h b)
    (hC : IsWeakAdditiveSolution hh η x (driftPlus b (clipField R g)) FR μR BR ZR)
    (hQ : IsWeakAdditiveSolution hh η x (driftPlus b (clipField R gLearn)) FQ μQ BQ ZQ)
    {S : ℝ} (hS : 0 ≤ S) (hScore : (∫⁻ w,pathDriftEnergy gLearn g w ∂P) ≤ ENNReal.ofReal S) :
    let _ : IsProbabilityMeasure μR := hC.brownian.probability
    let _ : IsProbabilityMeasure μQ := hQ.brownian.probability
    squaredHellinger P (μQ.map ZQ) ≤
      (2 + 4*h*R^2/η)*squaredHellinger P (μR.map ZR) + S/η := by
  let : IsProbabilityMeasure μR := hC.brownian.probability
  let : IsProbabilityMeasure μQ := hQ.brownian.probability
  let d := clippedResidualDifference R gLearn g
  let A := pathDriftEnergyReal (h := h) d (fun _ _ => 0)
  have hd := difference_rel_measurable (R := R) hm hg
  have hA : Measurable A := physical_energy_measurable hd
  have hA0 (w : VectorPath 0 h ι) : 0 ≤ A w := pathDriftEnergyReal_nonneg _ _ w
  have hAmax (w : VectorPath 0 h ι) : A w ≤ h*(2*R)^2 :=
    clippedResidualDifference_energy_le hh hR gLearn g w
  have hAint : Integrable A P := by
    refine (integrable_const (h*(2*R)^2)).mono' hA.aestronglyMeasurable (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (hA0 w)]
    exact hAmax w
  have hMean : (∫ w,A w ∂P) ≤ S := by
    apply (ENNReal.ofReal_le_ofReal_iff hS).mp
    rw [ofReal_integral_eq_lintegral_ofReal hAint (.of_forall hA0)]
    exact (lintegral_mono (ofReal_clippedResidualDifference_energy_le hR gLearn g hm hg)).trans hScore
  have hClip : Measurable (fun p : Icc 0 h × E => clipField R g p.1 p.2) :=
    measurable_radialClip measurable_const hg
  have hbound (u : Icc 0 h) (y : E) : ‖clipField R g u y‖ ≤ R := norm_radialClip_le hR _
  have hdbound (u : Icc 0 h) (y : E) : ‖d u y‖ ≤ 2*R := norm_radialClip_sub_le_two_mul hR _ _
  have hEq : (fun t y => driftPlus b (clipField R g) t y + d t y) =
      driftPlus b (clipField R gLearn) := by
    funext t y
    change b t y + clipField R g t y + (clipField R gLearn t y - clipField R g t y) = _
    unfold driftPlus
    abel
  have hG := boundedPerturbation_path_hellinger (G := FQ) (Q := μQ) (C := BQ) (Y := ZQ) hη hC (hb.add hClip)
    (locallyBounded_add_bounded hbLocal (clipField R g) R hR hbound)
    d hd (2*R) (by positivity) hdbound (by rw [hEq]; exact hQ)
  dsimp only at hG
  have htransfer := SqrtDiffusion.Corrector.NovemberClipped.compare_through_exact_clipping
    P (μR.map ZR) (μQ.map ZQ) (fun w => (1/η)*A w) (measurable_const.mul hA)
    (B := 4*h*R^2/η) (Etrue := S/η)
    (fun w => mul_nonneg (by positivity) (hA0 w))
    (fun w => calc
      _ ≤ (1/η)*(h*(2*R)^2) := mul_le_mul_of_nonneg_left (hAmax w) (by positivity)
      _ = _ := by ring)
    (by rw [integral_const_mul]; change _ ≤ ((1/η)*(∫ w,A w ∂μR.map ZR))/4; convert hG using 1; ring)
    (by rw [integral_const_mul]; simpa only [one_div,div_eq_inv_mul,mul_one] using
          mul_le_mul_of_nonneg_left hMean (inv_nonneg.mpr hη.le))
  exact htransfer

/-- Cancellation of the common guide leaves exactly the paper's score scale.
This lower-integral identity also holds on paths of infinite raw score energy. -/
theorem pathDriftEnergy_of_residual_difference (c : ℝ) (gLearn g mLearn m : ℝ → E → E)
    (hdiff : ∀ u : Icc 0 h, ∀ y, gLearn u y - g u y = c • (mLearn u y - m u y))
    (w : VectorPath 0 h ι) :
    pathDriftEnergy gLearn g w = ENNReal.ofReal (c^2)*pathDriftEnergy mLearn m w := by
  unfold pathDriftEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  simp only [intervalZero,hu,dite_true]
  rw [hdiff ⟨u,hu⟩,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,ENNReal.ofReal_mul (sq_nonneg c)]

/-- Exact-law raw-score budget after cancellation, with no pathwise boundedness
or integrability hypothesis on the learned score. -/
theorem integrated_residual_energy_le (P : Measure (VectorPath 0 h ι))
    (c : ℝ) (gLearn g mLearn m : ℝ → E → E)
    (hdiff : ∀ u : Icc 0 h, ∀ y, gLearn u y - g u y = c • (mLearn u y - m u y))
    {M : ℝ} (hmse : (∫⁻ w,pathDriftEnergy mLearn m w ∂P) ≤ ENNReal.ofReal M) :
    (∫⁻ w,pathDriftEnergy gLearn g w ∂P) ≤ ENNReal.ofReal (c^2*M) := by
  simp_rw [pathDriftEnergy_of_residual_difference c gLearn g mLearn m hdiff]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (sq_nonneg c)]
  gcongr

/-- The two source residuals have the same forcing, including for the actual
causal guide. No cancellation identity is required from a caller. -/
def scoreResidual (η : ℝ) (force : ℝ → E) (m : ℝ → E → E) (u : ℝ) (y : E) : E :=
  (1+η) • m u y - force u

omit [Fintype ι] in
theorem scoreResidual_difference (η : ℝ) (force : ℝ → E) (mLearn m : ℝ → E → E)
    (u : ℝ) (y : E) :
    scoreResidual η force mLearn u y - scoreResidual η force m u y =
      (1+η) • (mLearn u y - m u y) := by
  unfold scoreResidual
  rw [smul_sub]
  abel

/-- Physical four-law result through affine Gaussian overflow with the exact
paper constants. This theorem produces a genuine endpoint sampling-error
bound; the learned score is only measured along the original exact law. -/
theorem learnedClipped_implementedEndpoint_of_overflow
    {ΩG ΩP Y : Type*} [MeasurableSpace ΩG] [MeasurableSpace ΩP] [MeasurableSpace Y]
    {FG : Filtration (Icc 0 h) (inferInstance : MeasurableSpace ΩG)}
    {FP : Filtration (Icc 0 h) (inferInstance : MeasurableSpace ΩP)}
    {μG : Measure ΩG} {μP : Measure ΩP}
    {BG ZG : ΩG → VectorPath 0 h ι} {BP ZP : ΩP → VectorPath 0 h ι}
    (hη : 0 < η) {R : ℝ} (hR : 0 ≤ R) (b : ℝ → E → E) (force : ℝ → E) (m mLearn : ℝ → E → E)
    (hb : Measurable (fun p : Icc 0 h × E => b p.1 p.2))
    (hForce : Measurable (fun t : Icc 0 h => force t))
    (hMean : Measurable (fun p : Icc 0 h × E => m p.1 p.2))
    (hLearn : Measurable (fun p : Icc 0 h × E => mLearn p.1 p.2))
    (hbLocal : IsLocallyBoundedDrift h b)
    (hpLocal : IsLocallyBoundedDrift h (driftPlus b (scoreResidual η force m)))
    (hG : IsWeakAdditiveSolution hh η x b FG μG BG ZG)
    (hP : IsWeakAdditiveSolution hh η x (driftPlus b (scoreResidual η force m)) FP μP BP ZP)
    (hQ : IsWeakAdditiveSolution hh η x (driftPlus b (clipField R (scoreResidual η force mLearn)))
      FQ μQ BQ ZQ)
    {M ε : ℝ} (hM : 0 ≤ M)
    (hmse : (∫⁻ u in Icc (0:ℝ) h,∫⁻ y,ENNReal.ofReal (‖mLearn u y-m u y‖^2)
      ∂(μP.map ZP).map (fun w => forcingExtension hh w u)) ≤ ENNReal.ofReal M)
    (hpos : 0 < ε/1000) (hsmall : ε/1000 < 1)
    (hcap : h*R^2/(2*η) ≤ boundedLossEnergyThreshold (ε/1000))
    (hInt : Integrable (exactClippingOverflow η R b (scoreResidual η force m)) (μG.map ZG))
    (endpt : VectorPath 0 h ι → Y) (he : Measurable endpt)
    (K : Measure Y) [IsProbabilityMeasure K]
    (hTV : let _ : IsProbabilityMeasure μQ := hQ.brownian.probability
           totalVariationDistance ((μQ.map ZQ).map endpt) K ≤ ε) :
    let _ : IsProbabilityMeasure μP := hP.brownian.probability
    squaredHellinger ((μP.map ZP).map endpt) K ≤
      90*Real.exp 1*(∫ w,exactClippingOverflow η R b (scoreResidual η force m) w ∂μG.map ZG) +
      4*((1+η)^2*M/η) + 4*ε := by
  let : IsProbabilityMeasure μG := hG.brownian.probability
  let : IsProbabilityMeasure μP := hP.brownian.probability
  let g := scoreResidual η force m
  let gLearn := scoreResidual η force mLearn
  have hg : Measurable (fun p : Icc 0 h × E => g p.1 p.2) :=
    ((measurable_const (a := 1+η)).smul hMean).sub (hForce.comp measurable_fst)
  have hm : Measurable (fun p : Icc 0 h × E => gLearn p.1 p.2) :=
    ((measurable_const (a := 1+η)).smul hLearn).sub (hForce.comp measurable_fst)
  have hClip : Measurable (fun p : Icc 0 h × E => clipField R g p.1 p.2) :=
    measurable_radialClip measurable_const hg
  have hC := weakSolution_of_clipped_tilt hη hG (clipField R g) hClip R hR
    (fun _ _ => norm_radialClip_le hR _)
  dsimp only at hC
  let _ := hC.brownian.probability
  let : IsProbabilityMeasure μQ := hQ.brownian.probability
  have hexc := exactClipped_overflow_hellinger hη R hR b g hb hg hbLocal hpLocal
    hG hP hC hpos hsmall hcap hInt
  have hraw := (pathScoreEnergy_eq_time_marginals hh (μP.map ZP) mLearn m hLearn hMean).le.trans hmse
  have hscore := integrated_residual_energy_le (μP.map ZP) (1+η) gLearn g mLearn m
    (fun u y => scoreResidual_difference η force mLearn m u y) hraw
  have hpath := learnedClipped_path_hellinger (μP.map ZP) hη hR b g gLearn hb hg hm hbLocal
    hC hQ (mul_nonneg (sq_nonneg _) hM) hscore
  have hend := implementedEndpoint_hellinger_le (μP.map ZP) (μQ.map ZQ) endpt he K hTV
  have hlog := Real.log_nonneg (show 1 ≤ 1/(ε/1000) from (le_div_iff₀ hpos).mpr (by linarith))
  have hu : boundedLossEnergyThreshold (ε/1000) ≤ 1 := by
    unfold boundedLossEnergyThreshold
    rw [← one_div]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hprod := (div_le_iff₀ (show 0 < 2*η by positivity)).mp (hcap.trans hu)
  have hfac : 2 + 4*h*R^2/η ≤ 10 := by
    have hv : 4*h*R^2/η ≤ 8 := (div_le_iff₀ hη).mpr (by linarith)
    linarith
  exact learnedEndpoint_precision_budget (squaredHellinger_nonneg _ _) hfac hpath hexc hend rfl (by linarith)

end WeakLaws
end SqrtDiffusion.Corrector.November
