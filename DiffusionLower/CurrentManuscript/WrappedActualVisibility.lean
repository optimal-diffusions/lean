import DiffusionLower.CurrentManuscript.WrappedPrivateVisibility
import DiffusionLower.Revision20261203.PreprocessingWrappedActualVisibility

/-! Fixed-query visibility of every actual private book in the
nonzero time window. A nonisolated label is exactly dormant a.e.;
an isolated label pays only its independent threshold and size odds. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal BigOperators

namespace DiffusionLower.CurrentManuscript
open Revision20261203
noncomputable section
set_option maxHeartbeats 4100000
variable {r m k : ℕ} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]

theorem current_wrapped_private_actual_visibility
    (c : I → Euc r) (i : I) [Nonempty {j : I // j≠i}]
    (n : Fin k → ℕ) (hk : 0<k) (hn : ∀ j,0<n j)
    {ell v T θ t ρ eps L lo hi B b a R : ℝ}
    (hl : 0<ell) (hv : 0<v) (ht : 0<t) (hθ : θ≤1/2)
    (hρ : 0≤ρ) (hρ1 : ρ≤1) (he : 0<eps) (hSize : sqrt t*(7*ρ)≤eps/4)
    (hL : 0≤L) (hLip : ∀ x y, |wrappedCloudActivation x-wrappedCloudActivation y|≤L*|x-y|)
    (hInt : lo<hi) (hB : 0≤B) (ha : 0≤a) (hR : 0≤R)
    (hC : ∀ j,‖c j-c i‖≤R) (hb : 0<b) (hSep : ∀ j≠i,b≤‖c j-c i‖^2)
    (hThr : (L/(1+t))*exp (-B^2/(2*(π/2)^2))≤ρ)
    (hW : R*((Fintype.card I:ℝ)*exp (-b/(4*(1+t))))≤ρ)
    (q : Euc (r+m))
    (hH : ∀ j, (1/2:ℝ≥0∞) ≤ (iidLaw
      (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (n j))
      (originalWrappedRetentionEvent ell v T θ m (n j)))
    (hE : ∀ j, MeasurableSet (originalWrappedRetentionEvent ell v T θ m (n j)))
    (hGap : ∀ j≠i, hi+1+a≤‖c j-c i‖/(4*(1+t)))
    (hBudget : let s := Real.toNNReal (wrappedBridgeVariance v t)
      let K := 1+2*(wrappedScalarUpper ell s)^m*(1+wrappedLogGradientUpper m ell s)
      sqrt t*(exp (-a^2/2)*K*(1+L+R))≤eps/4) :
    let ν := fun j => retainedBookLaw (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (n j))
      (originalWrappedRetentionEvent ell v T θ m (n j))
    let x := (physicalBlockSplit r m q).2
    (wrappedPrivateBookLaw n ell v T θ lo hi : Measure (WrappedPrivateBook m n))
      {p | wrappedPrivateCorrectionVisible c i n ell v t eps q p} ≤
      ENNReal.ofReal (2*(B+3)/(hi-lo))+(k:ℝ≥0∞)⁻¹*∑ j, ν j (currentWrappedPayloadBad ell v t ρ x) := by
  intro ν x
  let z := (physicalBlockSplit r m q).1
  have hSep' (j : I) (h : j≠i) : c j≠c i := by
    intro H
    have W := hSep j h
    simp [H] at W
    linarith only [W,hb]
  by_cases hIso : isolatedLabel c z i
  · have hWeight := wrapped_isolated_public_weight_slope_small c z i ht hR hC hSep hIso hW
    exact current_wrapped_private_mixed_size_visibility c i hSep' n hk hn hl hv ht hρ hρ1 he hSize
      hL hLip hInt hB hThr q hWeight hH
  · have hPack := wrapped_private_book_support n hl hInt hH hE
    let μ := (wrappedPrivateBookLaw n ell v T θ lo hi : Measure (WrappedPrivateBook m n))
    let E := {p | wrappedPrivateCorrectionVisible c i n ell v t eps q p}
    have hZero : μ E=0 := by
      apply measure_mono_null _ ((ae_iff).1 hPack)
      intro p hp
      change ¬wrappedPrivateBookGood n ell v T θ lo hi p
      intro hg
      have hK : 0≤1+2*(wrappedScalarUpper ell (Real.toNNReal (wrappedBridgeVariance v t)))^m*
          (1+wrappedLogGradientUpper m ell (Real.toNNReal (wrappedBridgeVariance v t))) := by
        have hs : 0<Real.toNNReal (wrappedBridgeVariance v t) :=
          Real.toNNReal_pos.2 (wrappedBridgeVariance_pos hv ht)
        have hl' := wrappedScalarLower_pos hl hs
        have hG := wrappedDerivativeUpper_nonneg hl (Real.toNNReal (wrappedBridgeVariance v t))
        unfold wrappedLogGradientUpper
        positivity [wrappedScalarUpper_nonneg hl (Real.toNNReal (wrappedBridgeVariance v t))]
      have hZ : 1/2≤empiricalWrappedReal (wrappedPhaseCloud p.2.2) ell v 0 := by
        have W := hg.2 T le_rfl (0:Euc m)
        unfold wrappedA19Envelope at W
        have H₁ := neg_abs_le (empiricalWrappedReal (wrappedPhaseCloud p.2.2) ell v 0-1)
        linarith only [W,H₁,hθ,abs_nonneg (wrappedPayloadRatioReal (wrappedPhaseCloud p.2.2) ell v T 0-1),
          mul_nonneg (sqrt_nonneg T) (norm_nonneg (fderiv ℝ
            (wrappedPayloadRatioReal (wrappedPhaseCloud p.2.2) ell v T) 0))]
      have hNative := actual_wrapped_compact_payload_envelope (wrappedPhaseCloud p.2.2) (hn p.1) hl hv ht hZ x
      exact hp (actual_wrapped_nonisolated_local_clip_zero c i hSep' p.2.2 (hn p.1)
        hl hv ht he hK hR hL ha hLip hC q hIso
        (fun j hj => (by linarith only [hg.1.2] : p.2.1+1+a≤hi+1+a).trans (hGap j hj))
        hNative.1 hNative.2 hBudget)
    change μ E≤_
    rw [hZero]
    exact zero_le

end
end DiffusionLower.CurrentManuscript
