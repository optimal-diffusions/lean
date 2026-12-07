import SqrtDiffusion.Diffusion.BrownianDriftConvergence

/-! # Actual compensated-increment test transfer

Bounded continuous tests of Brownian increments minus the actual integrated
drift pass from literal finite exponential tilts to the constructed terminal
tilt. The same bounded original raw-past weight is retained throughout.
Density L1 convergence controls the varying measure; drift convergence under
the fixed terminal tilt and dominated convergence control the varying test.
No Gaussian identity or transformed-process adaptedness is asserted.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology ENNReal

private theorem integral_tilt_difference_le {X : Type*} [MeasurableSpace X]
    (P : Measure X) (Z W F : X → ℝ) (hZ : Integrable Z P) (hW : Integrable W P)
    (hZpos : ∀ ω, 0 ≤ Z ω) (hWpos : ∀ ω, 0 ≤ W ω)
    (hF : AEStronglyMeasurable F P) (C : ℝ) (hC : ∀ ω, ‖F ω‖ ≤ C) :
    |(∫ ω, F ω ∂P.withDensity (fun ω => ENNReal.ofReal (Z ω))) -
      (∫ ω, F ω ∂P.withDensity (fun ω => ENNReal.ofReal (W ω)))| ≤
        C * ∫ ω, |Z ω-W ω| ∂P := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hZ.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F,
    integral_withDensity_eq_integral_toReal_smul₀ hW.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F]
  simp only [ENNReal.toReal_ofReal (hZpos _), ENNReal.toReal_ofReal (hWpos _), smul_eq_mul]
  have hZF := hZ.mul_bdd hF (Eventually.of_forall hC)
  have hWF := hW.mul_bdd hF (Eventually.of_forall hC)
  rw [← integral_sub hZF hWF, ← integral_const_mul]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono_ae (hZF.sub hWF).abs (((hZ.sub hW).abs).const_mul C)
  apply Eventually.of_forall
  intro ω
  change |Z ω * F ω-W ω * F ω| ≤ C * |Z ω-W ω|
  rw [← sub_mul, abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg _)

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

/-- Actual compensated-increment bounded continuous tests pass from literal finite
exponential tilts to the constructed terminal tilt, retaining the same raw-past weight. -/
theorem tendsto_integral_brownianCompensated_test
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
    (lambda : ℝ) (s t : Icc a b)
    (f : H × VectorPath a b ι → ℝ) (hf : Measurable[brownianHistoryFiltration hab s] f)
    (F : ℝ) (hF : ∀ ω, ‖f ω‖ ≤ F)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ : Continuous φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) :
    Tendsto (fun n => ∫ ω, f ω * φ (brownianIncrement s t ω - lambda •
      ((∫ u in Icc a t.val, brownianPredictableField (times n) (coeff n) u ω) -
        (∫ u in Icc a s.val, brownianPredictableField (times n) (coeff n) u ω)))
      ∂(μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential (times n) (coeff n) lambda (Fin.last (N n)) ω)))
      atTop (𝓝 (∫ ω, f ω * φ (brownianIncrement s t ω - lambda •
        ((∫ u in Icc a t.val, intervalZero Theta u ω) -
          (∫ u in Icc a s.val, intervalZero Theta u ω)))
        ∂brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda)) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let Q := brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let Z := brownianEndpointExponential hab μ Theta hTheta hK hbound lambda
  let Zn := fun n => brownianPredictableExponential (times n) (coeff n) lambda (Fin.last (N n))
  let dn := fun n (r : Icc a b) ω => ∫ u in Icc a r.val, brownianPredictableField (times n) (coeff n) u ω
  let d := fun (r : Icc a b) ω => ∫ u in Icc a r.val, intervalZero Theta u ω
  let Tn := fun n ω => f ω * φ (brownianIncrement s t ω - lambda • (dn n t ω-dn n s ω))
  let T := fun ω => f ω * φ (brownianIncrement s t ω-lambda • (d t ω-d s ω))
  have hfg : Measurable f := hf.mono ((brownianHistoryFiltration hab).le s) le_rfl
  have hdn (n : ℕ) (r : Icc a b) : Measurable (dn n r) :=
    (measurable_brownianPredictableField hab (times n) (coeff n) (hcoeff n)).stronglyMeasurable.integral_prod_left.measurable
  have hd (r : Icc a b) : Measurable (d r) :=
    (measurable_intervalZero Theta (measurable_process _ hab Theta hTheta)).stronglyMeasurable.integral_prod_left.measurable
  have hbs : Measurable (brownianValue (H:=H) (ι:=ι) s) :=
    (measurable_brownianValue_at hab (s:=s) (t:=s) le_rfl).mono ((brownianHistoryFiltration hab).le s) le_rfl
  have hbt : Measurable (brownianValue (H:=H) (ι:=ι) t) :=
    (measurable_brownianValue_at hab (s:=t) (t:=t) le_rfl).mono ((brownianHistoryFiltration hab).le t) le_rfl
  have hTn (n : ℕ) : Measurable (Tn n) := by
    dsimp only [Tn]
    exact hfg.mul (hφ.measurable.comp ((hbt.sub hbs).sub ((hdn n t).sub (hdn n s) |>.const_smul lambda)))
  have hT : Measurable T := by
    dsimp only [T]
    exact hfg.mul (hφ.measurable.comp ((hbt.sub hbs).sub ((hd t).sub (hd s) |>.const_smul lambda)))
  have hTB (n : ℕ) (ω : H × VectorPath a b ι) : ‖Tn n ω‖ ≤ F*C := by
    dsimp only [Tn];rw [norm_mul]
    exact mul_le_mul (hF ω) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hF ω))
  let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hdt := tendstoInMeasure_brownianPredictableDrift_tilted hab μ Theta hTheta hK hbound
    N times htimes coeff hcoeff hcb hL2 lambda t
  have hds := tendstoInMeasure_brownianPredictableDrift_tilted hab μ Theta hTheta hK hbound
    N times htimes coeff hcoeff hcb hL2 lambda s
  have htest : Tendsto (fun n => ∫ ω, Tn n ω ∂Q) atTop (𝓝 (∫ ω, T ω ∂Q)) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, hms, htlim⟩ := (hdt.comp hns).exists_seq_tendsto_ae
    obtain ⟨ks, hks, hslim⟩ := (hds.comp (hns.comp hms.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨ms ∘ ks, tendsto_integral_of_dominated_convergence (fun _ => F*C)
      (fun n => (hTn _).aestronglyMeasurable) (integrable_const _) (fun n => Eventually.of_forall (hTB _)) ?_⟩
    filter_upwards [htlim, hslim] with ω htω hsω
    exact tendsto_const_nhds.mul (hφ.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (((htω.comp hks.tendsto_atTop).sub hsω).const_smul lambda)))
  have hZn (n : ℕ) : Integrable (Zn n) P :=
    (brownianPredictableExponential_mass hab μ (times n) (htimes n) (coeff n) (hcoeff n) lambda (Fin.last (N n))).1
  have hZ := (brownianEndpointExponential_normalization hab μ Theta hTheta hK hbound lambda).1
  have hconv := tendstoInMeasure_brownianEndpointExponential hab μ Theta hTheta hK hbound
    N times htimes coeff hcoeff hcb hL2 lambda
  have hm := brownianPredictableExponential_limit_mass hab μ N times htimes coeff hcoeff
    lambda K hK hcb hfirst (fun n => Fin.last (N n)) _ hconv
  have he (n : ℕ) : (eLpNorm (Zn n - Z) 1 P).toReal = ∫ ω, |Zn n ω-Z ω| ∂P := by
    rw [eLpNorm_one_eq_lintegral_enorm ((hZn n).sub hZ).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm ((hZn n).sub hZ),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)];rfl
  have hL1 : Tendsto (fun n => ∫ ω, |Zn n ω-Z ω| ∂P) atTop (𝓝 (0:ℝ)) := by
    have h := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp hm.2.1
    change Tendsto (fun n => (eLpNorm (Zn n-Z) 1 P).toReal) atTop (𝓝 (0:ℝ)) at h
    simpa only [he] using h
  have herr : Tendsto (fun n => (∫ ω, Tn n ω ∂P.withDensity (fun ω => ENNReal.ofReal (Zn n ω))) -
      (∫ ω, Tn n ω ∂Q)) atTop (𝓝 (0:ℝ)) := by
    apply squeeze_zero_norm _ (by simpa using hL1.const_mul (F*C))
    intro n
    exact integral_tilt_difference_le P (Zn n) Z (Tn n) (hZn n) hZ
      (fun ω => (brownianPredictableExponential_pos _ _ _ _ ω).le)
      (fun _ => (Real.exp_pos _).le) (hTn n).aestronglyMeasurable (F*C) (hTB n)
  have h := herr.add htest
  simpa only [sub_add_cancel, zero_add] using h

end SqrtDiffusion.Diffusion
