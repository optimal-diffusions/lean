import DiffusionLower.Revision20261203.PreprocessingWrappedClippedSmooth
import DiffusionLower.Revision20261203.PreprocessingWrappedGeometricScales

/-! Bookwise literal all-positive field and normalized pointwise bound
on true retained good books at t≥1, in the exact constructed score. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal BigOperators
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3800000
variable {r m k : ℕ} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
variable [∀ i : I, Nonempty {j : I // j≠i}]

omit [Fintype I] [Nonempty I] [DecidableEq I] [∀ i : I, Nonempty {j : I // j≠i}] in
theorem wrapped_book_retained_normalizer_lower
    (n : Fin k → ℕ) (p : I → WrappedPrivateBook m n)
    {ell v T θ lo hi : ℝ} (hθ : θ≤1/2)
    (hG : ∀ i, wrappedPrivateBookGood n ell v T θ lo hi (p i)) :
    ∀ i,1/2≤empiricalWrappedReal (wrappedPhaseCloud (p i).2.2) ell v 0 := by
  intro i
  have W := (hG i).2 T le_rfl (0:Euc m)
  unfold wrappedA19Envelope at W
  have H₁ := neg_abs_le (empiricalWrappedReal (wrappedPhaseCloud (p i).2.2) ell v 0-1)
  linarith only [W,H₁,hθ,abs_nonneg (wrappedPayloadRatioReal (wrappedPhaseCloud (p i).2.2) ell v T 0-1),
    mul_nonneg (sqrt_nonneg T) (norm_nonneg (fderiv ℝ
      (wrappedPayloadRatioReal (wrappedPhaseCloud (p i).2.2) ell v T) 0))]

theorem wrapped_retained_actual_pointwise_accuracy
    (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ i,0<n i)
    (p : I → WrappedPrivateBook m n)
    {ell v T eps C R L b θ a lo hi : ℝ} (hl : 0<ell) (hv : 0<v) (hT : 0<T)
    (he : 0<eps) (_hC : 0<C) (hR : 0≤R) (hL : 0≤L) (hb : 0<b)
    (hθ : 0≤θ) (hθ1 : θ≤1/2) (ha : 0≤a)
    (hLip : ∀ x y, |wrappedCloudActivation x-wrappedCloudActivation y|≤L*|x-y|)
    (hCenters : ∀ i j,‖c j-c i‖≤R) (hSep : ∀ i j,i≠j→b≤‖c i-c j‖^2)
    (hG : ∀ i, wrappedPrivateBookGood n ell v T θ lo hi (p i))
    (hLate : θ*(1+R+L)≤eps/2)
    (hEarly : ∀ t, 1≤t → t≤T →
      let s := Real.toNNReal (wrappedBridgeVariance v t)
      let K := exp (C*m)
      (Fintype.card I:ℝ)*exp (-b/(4*(1+t)))≤1/4 ∧
      (∀ i j,j≠i→hi+1+a≤‖c j-c i‖/(4*(1+t))) ∧
      (1+2*(wrappedScalarUpper ell s)^m*(1+wrappedLogGradientUpper m ell s)≤K) ∧
      sqrt t*(exp (-a^2/2)*K*(1+L+R)+2*exp (-a^2/2)*K^2*(1+L+R))≤eps/2) :
    ∀ t, 1≤t → ∀ x,
      sqrt t*‖wrappedPrivateClippedField c n ell v T eps Finset.univ p t x-
        exactScore (wrappedPrivateTruePrior c n ell v p) t x‖≤eps := by
  intro t ht x
  let V := fun i => (p i).2.1
  let N := fun i => n (p i).1
  let U := fun i => (p i).2.2
  let K := exp (C*m)
  let base := physicalShiftGaussian v (0:Euc m)
  let cloud := fun i => periodicPayload (wrappedPhaseCloud (U i)) ell v
  let pubRef := wrappedGatedAmbientPrior c (fun _ _ => 0) cloud base
  have hR₀ : pubRef=wrappedGatedAmbientPrior c (fun _ _ => 0) (fun _ => base) base := by
    unfold pubRef wrappedGatedAmbientPrior
    apply Finset.sum_congr rfl
    intro i _
    simp [wrappedGatedLabelPayload]
  have hZ := wrapped_book_retained_normalizer_lower n p hθ1 hG
  have hEnvelope (i : I) :=
    actual_wrapped_compact_payload_envelope (wrappedPhaseCloud (U i)) (hn (p i).1)
      hl hv (by linarith : 0<t) (hZ i) (physicalBlockSplit r m x).2
  have hV (i : I) : V i+1+a≤hi+1+a := by
    have h := (hG i).1.2
    unfold V
    linarith only [h]
  have H := actual_wrapped_all_scale_normalized_pointwise_accuracy c V N (fun i => hn (p i).1) U
    hl hv hT ht he (exp_nonneg (C*m)) hR hL hb hθ ha hLip hCenters x hSep
    (fun h => (hEarly t ht h).1)
    (fun h i j hij => (hV i).trans
      ((hEarly t ht h).2.1 i j hij))
    (fun h i => (hEnvelope i).1.trans (hEarly t ht h).2.2.1)
    (fun h i => (hEnvelope i).2.trans (hEarly t ht h).2.2.1)
    (fun i => (hG i).2) hLate (fun h => (hEarly t ht h).2.2.2)
  change sqrt t*‖wrappedClippedOracle (exactScore pubRef) c (wrappedActualManuscriptGate c V) N U
    ell v T eps Finset.univ t x-exactScore (wrappedPrivateTruePrior c n ell v p) t x‖≤eps at H
  rw [hR₀] at H
  exact H

end
end DiffusionLower.Revision20261203
