import DiffusionLower.Revision20261203.PreprocessingWrappedMomentBound
import DiffusionLower.Revision20261203.PreprocessingWrappedNativeTarget

/-! Genuine second-moment calibration of the unbounded wrapped prior.
A gate reassigns payload weight, but does not rescale the label law. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set Filter
open scoped ENNReal NNReal BigOperators
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3400000
variable {r m n k : ℕ}

theorem wrapped_gaussian_centered_second_moment {s : ℝ} (hs : 0<s) (c : Euc m) :
    MemLp (fun y => y-c) 2 (physicalShiftGaussian s c) ∧
      (∫ y, ‖y-c‖^2 ∂physicalShiftGaussian s c) ≤ 2*s*log 2*m := by
  let μ := physicalShiftGaussian s c
  let _ : IsProbabilityMeasure μ := physicalShiftGaussian_probability hs c
  let f := fun y : Euc m => ENNReal.ofReal (exp (‖y-c‖^2/(4*s)))
  have hF : Measurable f := by unfold f; fun_prop
  have hD : Measurable fun y : Euc m => ENNReal.ofReal (gaussianKernel m s (y-c)) := by
    unfold gaussianKernel
    fun_prop
  have hf : (∫⁻ y, f y ∂μ)=ENNReal.ofReal (2^((m:ℝ)/2)) := by
    unfold μ physicalShiftGaussian
    rw [lintegral_withDensity_eq_lintegral_mul _ hD hF]
    simp only [Pi.mul_apply]
    have e (y : Euc m) :
        ENNReal.ofReal (gaussianKernel m s (y-c))*f y =
          ENNReal.ofReal (2^((m:ℝ)/2))*ENNReal.ofReal (gaussianKernel m (2*s) (y-c)) := by
      rw [mul_comm,← ENNReal.ofReal_mul (exp_nonneg _),← ENNReal.ofReal_mul (by positivity)]
      exact congrArg ENNReal.ofReal (wrapped_gaussian_square_tilt_factor hs (y-c))
    simp_rw [e]
    have hD' : Measurable fun y : Euc m => ENNReal.ofReal (gaussianKernel m (2*s) (y-c)) := by
      unfold gaussianKernel
      fun_prop
    rw [lintegral_const_mul _ hD']
    have h := (physicalShiftGaussian_probability (by positivity : 0<2*s) c).measure_univ
    unfold physicalShiftGaussian at h
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    rw [h,mul_one]
  let a := (4*s)⁻¹
  let B := (m:ℝ)/2*log 2
  have hB : (∫⁻ y, ENNReal.ofReal (exp (a*‖y-c‖^2)) ∂μ)≤ENNReal.ofReal (exp B) := by
    simp only [a,← div_eq_mul_inv,mul_comm ((4*s)⁻¹)]
    rw [hf,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    simp [B,mul_comm]
  have h := true_second_moment_from_log_exp_moment μ c (show 0<a by positivity) hB
  refine ⟨h.1,h.2.trans_eq ?_⟩
  unfold a B
  rw [div_inv_eq_mul]
  ring

theorem wrapped_gaussian_centered_lintegral_second_moment {s : ℝ} (hs : 0<s) (c : Euc m) :
    (∫⁻ y, ENNReal.ofReal (‖y-c‖^2) ∂physicalShiftGaussian s c)≤
      ENNReal.ofReal (2*s*log 2*m) := by
  have H := wrapped_gaussian_centered_second_moment hs c
  have hI := (memLp_two_iff_integrable_sq_norm (by fun_prop :
    AEStronglyMeasurable (fun y : Euc m => y-c) (physicalShiftGaussian s c))).1 H.1
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal H.2

theorem wrapped_gaussian_uncentered_lintegral_second_moment {s : ℝ} (hs : 0<s) (c : Euc m) :
    (∫⁻ y, ENNReal.ofReal (‖y‖^2) ∂physicalShiftGaussian s c)≤
      ENNReal.ofReal (4*s*log 2*m+2*‖c‖^2) := by
  let μ := physicalShiftGaussian s c
  let _ : IsProbabilityMeasure μ := physicalShiftGaussian_probability hs c
  let f := fun y : Euc m => ENNReal.ofReal (‖y-c‖^2)
  have hF : Measurable f := by unfold f; fun_prop
  calc
    _ ≤ ∫⁻ y, (2:ℝ≥0∞)*f y+ENNReal.ofReal (2*‖c‖^2) ∂μ := by
      apply lintegral_mono
      intro y
      have h := norm_add_le (y-c) c
      rw [sub_add_cancel] at h
      have h' := (sq_le_sq₀ (norm_nonneg y) (by positivity)).2 h
      have H : ‖y‖^2≤2*‖y-c‖^2+2*‖c‖^2 := by nlinarith only [h',sq_nonneg (‖y-c‖-‖c‖)]
      have h2 : (2:ℝ≥0∞)*f y = ENNReal.ofReal (2*‖y-c‖^2) := by
        unfold f
        simp [ENNReal.ofReal_mul (show (0:ℝ)≤2 by norm_num)]
      change ENNReal.ofReal (‖y‖^2)≤2*f y+ENNReal.ofReal (2*‖c‖^2)
      rw [h2,← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal H
    _ = 2*(∫⁻ y, f y ∂μ)+ENNReal.ofReal (2*‖c‖^2) := by
      have hMul : Measurable (fun y => (2:ℝ≥0∞)*f y) := measurable_const.mul hF
      rw [lintegral_add_left hMul,lintegral_const_mul _ hF,lintegral_const,
        measure_univ,mul_one]
    _ ≤ _ := by
      have H := wrapped_gaussian_centered_lintegral_second_moment hs c
      refine (add_le_add_left (mul_le_mul' (le_refl (2:ℝ≥0∞)) H) (ENNReal.ofReal (2*‖c‖^2))).trans_eq ?_
      have eq : (2:ℝ≥0∞)*ENNReal.ofReal (2*s*log 2*m)=ENNReal.ofReal (4*s*log 2*m) := by
        rw [show 4*s*log 2*m=2*(2*s*log 2*m) by ring,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
        simp
      rw [eq,← ENNReal.ofReal_add _ (by positivity)]
      positivity [log_nonneg (show (1:ℝ)≤2 by norm_num)]

theorem wrapped_gated_label_payload_second_moment
    (c : Euc r) (A : Euc r → ℝ) (hA : Measurable A) (hB : ∀ y, A y∈Icc 0 1)
    (cloud base : Measure (Euc m)) [IsProbabilityMeasure cloud] [IsProbabilityMeasure base]
    {P : ℝ≥0∞} (hc : (∫⁻ y, ENNReal.ofReal (‖y‖^2) ∂cloud)≤P)
    (hb : (∫⁻ y, ENNReal.ofReal (‖y‖^2) ∂base)≤P) :
    (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂(wrappedGatedLabelPayload c A cloud base).map
      (physicalBlockSplit r m).symm) ≤
        (∫⁻ y,ENNReal.ofReal (‖y‖^2) ∂physicalShiftGaussian 1 c)+P := by
  let μ := physicalShiftGaussian 1 c
  let _ : IsProbabilityMeasure μ := physicalShiftGaussian_probability (by norm_num) c
  let f := fun y => ENNReal.ofReal (A y/2)
  let g := fun y => ENNReal.ofReal (1-A y/2)
  have hf : Measurable f := (hA.div_const 2).ennreal_ofReal
  have hg : Measurable g := ((hA.div_const 2).const_sub 1).ennreal_ofReal
  have hfg (y : Euc r) : f y+g y=1 := by
    unfold f g
    rw [← ENNReal.ofReal_add (by linarith [(hB y).1]) (by linarith [(hB y).2])]
    simp
  let F := fun y : Euc r => ENNReal.ofReal (‖y‖^2)
  let G := fun y : Euc m => ENNReal.ofReal (‖y‖^2)
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  let e := physicalBlockSplit r m
  have he : Measurable (fun y : Euc (r+m) => ENNReal.ofReal (‖y‖^2)) := by fun_prop
  rw [lintegral_map he e.symm.continuous.measurable]
  have hn (p : Euc r × Euc m) : ENNReal.ofReal (‖e.symm p‖^2)=F p.1+G p.2 := by
    rw [physicalBlockSplit_norm_sq,e.apply_symm_apply]
    exact ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)
  simp_rw [hn]
  let V := fun ρ : Measure (Euc m) => ∫⁻ y, G y ∂ρ
  have hProd (q : ℝ≥0∞) (a : Euc r → ℝ≥0∞) (ha : Measurable a)
      (payload : Measure (Euc m)) [IsProbabilityMeasure payload] (h : V payload ≤ q) :
      (∫⁻ p : Euc r × Euc m, F p.1+G p.2 ∂((μ.withDensity a).prod payload))≤
        (∫⁻ y, a y*F y ∂μ)+ (∫⁻ y,a y ∂μ)*q := by
    have hF' : Measurable (fun p : Euc r × Euc m => F p.1) := hF.comp measurable_fst
    rw [lintegral_add_left hF',← lintegral_map hF measurable_fst,
      ← lintegral_map hG measurable_snd,Measure.map_fst_prod,Measure.map_snd_prod,
      measure_univ,one_smul,lintegral_smul_measure,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,lintegral_withDensity_eq_lintegral_mul _ ha hF]
    change (∫⁻ y, a y*F y ∂μ)+(∫⁻ y,a y ∂μ)*V payload ≤ _
    exact add_le_add_right (mul_le_mul' le_rfl h) _
  unfold wrappedGatedLabelPayload
  rw [lintegral_add_measure]
  refine (add_le_add (hProd P f hf cloud hc) (hProd P g hg base hb)).trans_eq ?_
  have hFF : Measurable (fun y => f y*F y) := hf.mul hF
  rw [add_add_add_comm,← add_mul,← lintegral_add_left hFF,← lintegral_add_left hf]
  simp_rw [← add_mul,hfg,lintegral_const,measure_univ,one_mul]
  rfl

theorem wrapped_gated_ambient_prior_second_moment {I : Type*} [Fintype I] [Nonempty I]
    (c : I → Euc r) (A : I → Euc r → ℝ)
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i y, A i y∈Icc 0 1)
    (cloud : I → Measure (Euc m)) (base : Measure (Euc m))
    (hP : ∀ i, IsProbabilityMeasure (cloud i)) [IsProbabilityMeasure base]
    {P C : ℝ≥0∞} (hc : ∀ i, (∫⁻ y, ENNReal.ofReal (‖y‖^2) ∂cloud i)≤P)
    (hb : (∫⁻ y, ENNReal.ofReal (‖y‖^2) ∂base)≤P)
    (hC : ∀ i, (∫⁻ y, ENNReal.ofReal (‖y‖^2) ∂physicalShiftGaussian 1 (c i))≤C) :
    (∫⁻ y, ENNReal.ofReal (‖y‖^2) ∂wrappedGatedAmbientPrior c A cloud base) ≤ C+P := by
  unfold wrappedGatedAmbientPrior
  rw [lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure,smul_eq_mul]
  calc
    _ ≤ ∑ i : I,(Fintype.card I:ℝ≥0∞)⁻¹*(C+P) := by
      apply Finset.sum_le_sum
      intro i _
      let _ : IsProbabilityMeasure (cloud i) := hP i
      exact mul_le_mul' le_rfl
        ((wrapped_gated_label_payload_second_moment (c i) (A i) (hA i) (hB i)
          (cloud i) base (hc i) hb).trans (add_le_add_left (hC i) P))
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc,ENNReal.mul_inv_cancel
        (by exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I›).ne') (ENNReal.natCast_ne_top _),
        one_mul]

theorem wrapped_true_prior_uniform_moment {ell v : ℝ} (hl : 0<ell) (hv : 0<v) :
    ∃ C : ℝ, 0<C ∧ ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I]
      [∀ i : I, Nonempty {j : I // j≠i}] (r m k : ℕ)
      (c : I → Euc r) (n : Fin k → ℕ) (_hn : ∀ i,0<n i) (p : I → WrappedPrivateBook m n)
      (R : ℝ) (_hR : ∀ i, ‖c i‖^2≤R),
      let P := wrappedPrivateTruePrior c n ell v p
      MemLp id 2 P ∧ (∫ x,‖x‖^2 ∂P)≤4*log 2*r+2*R+C*m := by
  let s := Real.toNNReal v
  have hs : 0<s := Real.toNNReal_pos.2 hv
  have hs' : (s:ℝ)=v := Real.coe_toNNReal _ hv.le
  let C₀ := 4*(s:ℝ)*log (sqrt 2*wrappedScalarUpper ell (2*s)/wrappedScalarLower ell s)
  let C := 1+max C₀ (2*v*log 2)
  have hV : 0≤2*v*log 2 := by positivity [log_nonneg (show (1:ℝ)≤2 by norm_num)]
  have hC : 0<C := by linarith only [hV,le_max_right C₀ (2*v*log 2)]
  refine ⟨C,hC,fun I _ _ _ _ r m k c n hn p R hR => ?_⟩
  intro P
  let base := physicalShiftGaussian v (0:Euc m)
  let _ : IsProbabilityMeasure base := physicalShiftGaussian_probability hv _
  let A := fun i => wrappedPrivateActualGate c n i (p i)
  let cloud := fun i => wrappedPrivateActualCloud n ell v (p i)
  have hClo (i : I) : IsProbabilityMeasure (cloud i) := wrapped_cloud_probability hl hv (hn (p i).1) (p i).2.2
  have hA (i : I) : Measurable (A i) := (wrappedPrivateActualGate_measurable c n i).comp measurable_prodMk_left
  have hB (i : I) (y : Euc r) : A i y∈Icc 0 1 := wrappedCloudActivation_properties.2.2.2.1 _
  have hc (i : I) : (∫⁻ y,ENNReal.ofReal (‖y‖^2) ∂cloud i)≤ENNReal.ofReal (C*m) := by
    let U := wrappedPhaseCloud (p i).2.2
    have hh := wrapped_periodicPayload_moment_bound U (hn (p i).1) hl hs
    have ht : (∫ y,‖y‖^2 ∂cloud i)≤C₀*m := by
      change (∫ y,‖y‖^2 ∂periodicPayload U ell v)≤C₀*m
      simpa only [C₀,hs'] using hh.2
    have hL : MemLp id 2 (cloud i) := by
      change MemLp id 2 (periodicPayload U ell v)
      simpa only [hs'] using hh.1
    have hI : Integrable (fun y : Euc m => ‖y‖^2) (cloud i) := (memLp_two_iff_integrable_sq_norm (by fun_prop :
      AEStronglyMeasurable (id : Euc m → Euc m) (cloud i))).1 hL
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (ht.trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith only [le_max_left C₀ (2*v*log 2)]) (Nat.cast_nonneg _)))
  have hb : (∫⁻ y,ENNReal.ofReal (‖y‖^2) ∂base)≤ENNReal.ofReal (C*m) := by
    have h := wrapped_gaussian_centered_lintegral_second_moment hv (0:Euc m)
    simp only [sub_zero] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by unfold C; linarith only [le_max_right C₀ (2*v*log 2)]) (Nat.cast_nonneg _)))
  have hR0 : 0≤R := (sq_nonneg _).trans (hR (Classical.choice ‹Nonempty I›))
  let T := 4*log 2*(r:ℝ)+2*R
  have hT0 : 0≤T := by unfold T; positivity [log_nonneg (show (1:ℝ)≤2 by norm_num)]
  have ht (i : I) : (∫⁻ y,ENNReal.ofReal (‖y‖^2) ∂physicalShiftGaussian 1 (c i))≤
      ENNReal.ofReal T := by
    have h := wrapped_gaussian_uncentered_lintegral_second_moment (by norm_num : (0:ℝ)<1) (c i)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold T
    linarith only [hR i]
  have hM := wrapped_gated_ambient_prior_second_moment c A hA hB cloud base hClo hc hb ht
  change (∫⁻ y, ENNReal.ofReal (‖y‖^2) ∂P) ≤ ENNReal.ofReal T+ENNReal.ofReal (C*m) at hM
  rw [← ENNReal.ofReal_add hT0 (by positivity)] at hM
  have hI : Integrable (fun x : Euc (r+m) => ‖x‖^2) P :=
    ⟨by fun_prop,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).2
      (hM.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hI,?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
  rw [ENNReal.toReal_ofReal (add_nonneg hT0 (by positivity)),
    ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at h
  exact h

end
end DiffusionLower.Revision20261203
