import DiffusionLower.Revision20261203.PreprocessingWrappedOracleSpatial

/-! Instantiate posterior regularity at the actual main, public, and
single-label conditioned score fields used by the same clipped oracle. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set Filter
open scoped ENNReal NNReal BigOperators RealInnerProductSpace ContDiff
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 4200000
variable {r m k : ℕ} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
local notation "Pst" => Dense.PhysicalChannel.posterior

omit [DecidableEq I] in
theorem wrapped_gated_periodic_source_memLp
    (c : I → Euc r) (A : I → Euc r → ℝ) (hA : ∀ i,Measurable (A i))
    (hB : ∀ i y,A i y∈Icc 0 1)
    (N : I → ℕ) (hN : ∀ i,0<N i) (U : ∀ i,Fin (N i) → Euc m)
    {ell v : ℝ} (hl : 0<ell) (hv : 0<v) (R : ℝ) (hR : ∀ i,‖c i‖^2≤R) :
    MemLp id 2 (wrappedGatedAmbientPrior c A (fun i => periodicPayload (U i) ell v)
      (physicalShiftGaussian v 0)) := by
  let s := Real.toNNReal v
  have hs : 0<s := Real.toNNReal_pos.2 hv
  have hsv : (s:ℝ)=v := Real.coe_toNNReal _ hv.le
  let cloud := fun i => periodicPayload (U i) ell v
  let base := physicalShiftGaussian v (0:Euc m)
  let _ : IsProbabilityMeasure base := physicalShiftGaussian_probability hv _
  let K := 4*(s:ℝ)*log (sqrt 2*wrappedScalarUpper ell (2*s)/wrappedScalarLower ell s)
  let C := max K (2*v*log 2)
  have hCloud (i : I) : IsProbabilityMeasure (cloud i) :=
    (wrapped_periodic_normalizer_positive_finite (U i) (hN i) hl hv 0).elim
      (fun h0 hT => periodicPayload_probability _ _ _ h0 hT)
  have hC (i : I) : (∫⁻ y,ENNReal.ofReal (‖y‖^2) ∂cloud i)≤ENNReal.ofReal (C*m) := by
    have h := wrapped_periodicPayload_moment_bound (U i) (hN i) hl hs
    have hM : MemLp id 2 (cloud i) := by
      change MemLp id 2 (periodicPayload (U i) ell v)
      simpa only [hsv] using h.1
    have hI : Integrable (fun y : Euc m => ‖y‖^2) (cloud i) :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop :
      AEStronglyMeasurable (id : Euc m → Euc m) (cloud i))).1 hM
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hK : (∫ y,‖y‖^2 ∂cloud i)≤K*m := by
      change (∫ y,‖y‖^2 ∂periodicPayload (U i) ell v)≤K*m
      simpa only [K,hsv] using h.2
    exact hK.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
  have hb : (∫⁻ y,ENNReal.ofReal (‖y‖^2) ∂base)≤ENNReal.ofReal (C*m) := by
    have H := wrapped_gaussian_centered_lintegral_second_moment hv (0:Euc m)
    simp only [sub_zero] at H
    exact H.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)))
  let L := 4*log 2*(r:ℝ)+2*R
  have hL (i : I) : (∫⁻ y,ENNReal.ofReal (‖y‖^2) ∂physicalShiftGaussian 1 (c i))≤ENNReal.ofReal L := by
    refine (wrapped_gaussian_uncentered_lintegral_second_moment (by norm_num : (0:ℝ)<1) (c i)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    unfold L
    linarith only [hR i]
  have h := wrapped_gated_ambient_prior_second_moment c A hA hB cloud base hCloud hC hb hL
  have hI : Integrable (fun y : Euc (r+m) => ‖y‖^2) (wrappedGatedAmbientPrior c A cloud base) :=
    ⟨by fun_prop,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).2
      (h.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩))⟩
  exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hI

variable [∀ i : I, Nonempty {j : I // j≠i}]

theorem wrapped_true_book_spatial_uniform {ell v : ℝ} (hl : 0<ell) (hv : 0<v) :
    ∃ K : ℝ, 0<K ∧ ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I]
        [∀ i : I, Nonempty {j : I // j≠i}] (r m k : ℕ) (_hm : 1≤m)
        (c : I → Euc r) (n : Fin k → ℕ) (_hn : ∀ i,0<n i)
        (p : I → WrappedPrivateBook m n)
        (_hZ : ∀ i,1/2≤empiricalWrappedReal (wrappedPhaseCloud (p i).2.2) ell v 0)
        (R : ℝ) (_hR : ∀ i,‖c i‖^2≤R)
        (T eps : ℝ) (_hT : 0<T) (_he : 0<eps)
        (seen : Finset I) (t : ℝ) (_ht : 1≤t) (x y : Euc (r+m)),
      let b := wrappedPrivateTruePrior c n ell v p
      let f := wrappedPrivateClippedField c n ell v T eps seen p
      let L := t⁻¹+K*(r+m+R)/t^2
      ‖exactScore b t x-exactScore b t y‖≤L*‖x-y‖ ∧ ‖f t x-f t y‖≤L*‖x-y‖ := by
  obtain ⟨C,hC,hEnergy⟩ := wrapped_true_ambient_posterior_energy_uniform hl hv
  obtain ⟨M,hM,hχ⟩ := Dense.exists_bound_deriv_cutoff
  let K := C+4*(1+3*M)*C+48*M*(1+C)
  have hK : 0<K := by unfold K; positivity
  refine ⟨K,hK,fun I _ _ _ _ r m k hm c n hn p hZ R hR T eps hT he seen t ht x y => ?_⟩
  intro prior f L
  let N := fun i => n (p i).1
  let U := fun i => (p i).2.2
  let U' := fun i => wrappedPhaseCloud (U i)
  let A := wrappedActualManuscriptGate c (fun i => (p i).2.1)
  have hA (i : I) : Measurable (A i) := wrapped_actual_manuscript_gate_measurable c _ i
  have hA0 (i : I) (x : Euc r) : A i x∈Icc 0 1 := wrapped_actual_manuscript_gate_range c _ i x
  let Ag := fun i => wrappedSingleLabelGate A i
  have hg (i j : I) : Measurable (Ag i j) := by
    by_cases H : j=i <;> simp [Ag,wrappedSingleLabelGate,H,hA,measurable_const]
  have hg0 (i j : I) (x : Euc r) : Ag i j x∈Icc 0 1 := by
    by_cases H : j=i <;> simp [Ag,wrappedSingleLabelGate,H,hA0]
  let base := physicalShiftGaussian v (0:Euc m)
  let _ : IsProbabilityMeasure base := physicalShiftGaussian_probability hv _
  let cloud := fun i => periodicPayload (U' i) ell v
  let Pub := wrappedGatedAmbientPrior c (fun _ _ => 0) cloud base
  let Single := fun i => wrappedGatedAmbientPrior c (Ag i) cloud base
  have hCloud (i : I) : IsProbabilityMeasure (cloud i) := wrapped_cloud_probability hl hv (hn (p i).1) (U i)
  let _ : IsProbabilityMeasure prior := wrapped_private_true_prior_probability c n hn hl hv p
  let _ : IsProbabilityMeasure Pub := wrappedGatedAmbientPrior_probability c (fun _ _ => 0)
    (fun _ => measurable_const) (fun _ _ => by norm_num) cloud hCloud base
  let _ (i : I) : IsProbabilityMeasure (Single i) := wrappedGatedAmbientPrior_probability c (Ag i)
    (hg i) (hg0 i) cloud hCloud base
  have hPr : MemLp id 2 prior :=
    wrapped_gated_periodic_source_memLp c A hA hA0 N (fun i => hn (p i).1) U' hl hv R hR
  have hPu : MemLp id 2 Pub := wrapped_gated_periodic_source_memLp c (fun _ _ => 0)
    (fun _ => measurable_const) (fun _ _ => by norm_num) N (fun i => hn (p i).1) U' hl hv R hR
  have hSi (i : I) : MemLp id 2 (Single i) :=
    wrapped_gated_periodic_source_memLp c (Ag i) (hg i) (hg0 i) N (fun i => hn (p i).1) U' hl hv R hR
  let center := fun t (w : Euc (r+m)) => (physicalBlockSplit r m).symm
    ((1/(1+t)) • (physicalBlockSplit r m w).1,wrappedBridgeCenter v t (physicalBlockSplit r m w).2)
  have hMom (t : ℝ) (ht : 1≤t) (w : Euc (r+m)) :
      (∫ z,‖z-center t w‖^2 ∂Pst prior t w)≤C*(r+m+R) ∧
      (∫ z,‖z-center t w‖^2 ∂Pst Pub t w)≤C*(r+m+R) ∧
      ∀ i,(∫ z,‖z-center t w‖^2 ∂Pst (Single i) t w)≤C*(r+m+R) :=
    ⟨(hEnergy I r m hm c A hA hA0 N (fun i => hn (p i).1) U' hZ R hR t ht w).2,
      (hEnergy I r m hm c (fun _ _ => 0) (fun _ => measurable_const) (fun _ _ => by norm_num)
        N (fun i => hn (p i).1) U' hZ R hR t ht w).2,
      fun i => (hEnergy I r m hm c (Ag i) (hg i) (hg0 i) N (fun i => hn (p i).1)
        U' hZ R hR t ht w).2⟩
  have hR0 : 0≤R := (sq_nonneg _).trans (hR (Classical.choice ‹Nonempty I›))
  have H := wrapped_actual_score_and_clipped_spatial_from_posterior hM hR0
    (show R≤(r:ℝ)+m+R from le_add_of_nonneg_left (by positivity)) hC.le hχ c hR prior Pub Single hPr hPu hSi center hMom hT he seen t ht x y
  have hPub : Pub = wrappedGatedAmbientPrior c (fun _ _ => 0) (fun _ => base) base := by
    unfold Pub wrappedGatedAmbientPrior
    apply Finset.sum_congr rfl
    intro i _
    simp [wrappedGatedLabelPayload]
  have hF (w : Euc (r+m)) : f t w=exactScore Pub t w+wrappedTimeGate T t •
      ∑ i ∈ seen, wrappedResponsibilityGate (wrappedPublicLabelPosterior c (physicalBlockSplit r m w).1 t i) •
        wrappedScoreClip t eps (exactScore (Single i) t w-exactScore Pub t w) := by
    unfold f wrappedPrivateClippedField wrappedClippedOracle wrappedPrivatePublicScore
    rw [hPub]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    have h := wrapped_single_label_actual_correction c A hA hA0 N (fun i => hn (p i).1)
      U hl hv (by linarith : 0<t) w i
    change wrappedSingleLabelCorrection c A N U ell v t w i=
      exactScore (Single i) t w-exactScore Pub t w at h
    rwa [hPub] at h
  refine ⟨H.1,?_⟩
  rw [hF x,hF y]
  exact H.2

end
end DiffusionLower.Revision20261203
