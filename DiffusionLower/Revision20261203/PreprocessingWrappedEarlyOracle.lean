import DiffusionLower.Revision20261203.PreprocessingWrappedEarlyScore

/-! Actual early oracle error from physical nonisolated tails, with
the surviving label selected by its public posterior. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I] {r m : ℕ}
set_option maxHeartbeats 3200000

theorem wrapped_early_true_log_score_competition
    (c : I → Euc r) (A : I → Euc r → ℝ) (hA : ∀ i, Measurable (A i))
    (hB : ∀ i y,A i y∈Icc 0 1) (n : I → ℕ) (hn : ∀ i,0<n i)
    (U : (i : I) → Fin (n i) → Fin m → ℝ)
    {ell v t K R L η b : ℝ} (hl : 0<ell) (hv : 0<v) (ht : 0<t)
    (hK : 0≤K) (hR : 0≤R) (hL : 0≤L) (hη : 0≤η) (_hb : 0<b)
    (hC : ∀ i j,‖c j-c i‖≤R) (q : Euc (r+m))
    (hSep : ∀ i j,i≠j → b≤‖c i-c j‖^2)
    (hW : (Fintype.card I:ℝ)*exp (-b/(4*(1+t)))≤1/4)
    (hGate : ∀ i, ¬isolatedLabel c (physicalBlockSplit r m q).1 i →
      trueWrappedBridgeGate (c i) (physicalBlockSplit r m q).1 t (A i) ≤ η)
    (hGateD : ∀ i, ‖fderiv ℝ (fun z => trueWrappedBridgeGate (c i) z t (A i))
      (physicalBlockSplit r m q).1‖≤L)
    (hBadGateD : ∀ i, ¬isolatedLabel c (physicalBlockSplit r m q).1 i →
      ‖fderiv ℝ (fun z => trueWrappedBridgeGate (c i) z t (A i)) (physicalBlockSplit r m q).1‖≤L*η)
    (hPayload : ∀ i, |wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t (physicalBlockSplit r m q).2-1|≤K)
    (hPayloadD : ∀ i, ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t)
      (physicalBlockSplit r m q).2‖≤K) :
    let cloud := fun i => periodicPayload (wrappedPhaseCloud (U i)) ell v
    let base := physicalShiftGaussian v (0:Euc m)
    let prior := wrappedGatedAmbientPrior c A cloud base
    let pubRef := wrappedGatedAmbientPrior c (fun _ _ => 0) cloud base
    let s := exactScore prior t q-exactScore pubRef t q
    let e := 2*η*K*(1+L+R)+4*η*K^2*(1+L+R)
    (∃ i, 3/4≤wrappedPublicLabelPosterior c (physicalBlockSplit r m q).1 t i ∧
      ‖wrappedSingleLabelCorrection c A n U ell v t q i-s‖≤e) ∨
      (‖s‖≤e ∧ ∀ i, ‖wrappedSingleLabelCorrection c A n U ell v t q i‖≤e) := by
  intro cloud base prior pubRef s e
  let z := (physicalBlockSplit r m q).1
  let F := wrappedPhysicalFieldRatio c A n U ell v t
  have hScore : s=gradient (fun q' => log (F q')) q :=
    wrapped_actual_ambient_score_correction c A hA hB n hn U hl hv ht q
  by_cases H : ∃ i, isolatedLabel c z i
  · obtain ⟨i,hi⟩ := H
    left
    refine ⟨i,?_,?_⟩
    · have W := isolatedLabel_public_weight c z (by positivity : 0<1+t)
        (fun j hj => hSep j i hj) hi
      rw [wrappedPublicLabelPosterior_eq_publicLabelWeight c z ht i]
      linarith only [W,hW]
    · rw [hScore,norm_sub_rev]
      have hS (j : I) (hj : j∉({i}:Finset I)) : ¬isolatedLabel c z j :=
        fun H => hj (Finset.mem_singleton.2 (isolatedLabel_unique c z H hi))
      have hDel := wrapped_ambient_delete_book_terms c A hA hB n hn U {i} hl hv ht hK hR hL hη
        hC q (fun j hj => hGate j (hS j hj)) (fun j => by
          split
          · simpa only [mul_one] using hGateD j
          · exact hBadGateD j (hS j ‹j∉({i}:Finset I)›)) hPayload hPayloadD
      have hMask : (fun j : I => if j∈({i}:Finset I) then A j else fun _ => 0) =
          wrappedSingleLabelGate A i := by
        funext j
        by_cases h : j=i
        · simp [h,wrappedSingleLabelGate]
        · simp [h,wrappedSingleLabelGate]
      change ‖gradient (fun q' => log (F q')) q-
        gradient (fun q' => log (wrappedPhysicalFieldRatio c (wrappedSingleLabelGate A i)
          n U ell v t q')) q‖≤e
      rw [← hMask]
      exact hDel
  · right
    have hN (i : I) : ¬isolatedLabel c z i := fun hi => H ⟨i,hi⟩
    constructor
    · have hDel := wrapped_ambient_delete_book_terms c A hA hB n hn U ∅ hl hv ht hK hR hL hη hC q
        (fun j _ => hGate j (hN j)) (fun j => by
          simpa only [Finset.notMem_empty,ite_false] using hBadGateD j (hN j)) hPayload hPayloadD
      have hG : wrappedPhysicalFieldRatio c (fun _ _ => 0) n U ell v t=fun _ => 1 := by
        funext q'
        simp [wrappedPhysicalFieldRatio,trueWrappedBridgeGate_zero]
      have hG0 : gradient (fun _ : Euc (r+m) => (0:ℝ)) q=0 := by
        unfold gradient
        simp
      rw [hScore]
      simpa only [Finset.notMem_empty,ite_false,hG,log_one,hG0,sub_zero,F,e] using hDel
    · intro i
      let f := wrappedAmbientBookTerm c (A i) i (U i) ell v t
      let G := wrappedLocalRatio c i (A i) (U i) ell v t
      let w := wrappedPublicLabelPosterior c z t i
      have hOne := wrapped_ambient_single_book_value_gradient_budget c (A i) i (hA i) (hB i)
        (U i) (hn i) hl hv ht hK hR hL hη (hC i) q (hGate i (hN i)) (hBadGateD i (hN i))
        (hPayload i) (hPayloadD i)
      have hEq : G=fun q' => 1+f q' := rfl
      have hDiff : HasFDerivAt G (fderiv ℝ f q) q := by
        rw [hEq]
        exact hOne.1.hasFDerivAt.const_add 1
      have hBF (j : I) : Measurable (wrappedSingleLabelGate A i j) := by
        by_cases H : j=i <;> simp [wrappedSingleLabelGate,H,hA,measurable_const]
      have hBB (j : I) (y : Euc r) : wrappedSingleLabelGate A i j y∈Icc 0 1 := by
        by_cases H : j=i <;> simp [wrappedSingleLabelGate,H,hB]
      have hFloor : 1/2≤G q := by
        change 1/2≤wrappedLocalRatio c i (A i) (U i) ell v t q
        rw [← wrapped_single_ratio_is_literal_local_ratio c A n U ell v t q i]
        exact wrapped_span_joint_ratio_floor c (wrappedSingleLabelGate A i) hBF hBB n hn U hl hv ht _ _
      rw [wrapped_single_correction_is_literal_local]
      change ‖gradient (fun q' => log (G q')) q‖≤e
      refine (wrapped_log_ratio_gradient_norm_le G q hDiff.differentiableAt hFloor).trans ?_
      rw [hDiff.fderiv]
      have hW1 : w≤1 := by
        change wrappedPublicLabelPosterior c z t i≤1
        rw [← wrappedPublicLabelPosterior_sum c z ht]
        apply Finset.single_le_sum (fun j _ => wrappedPublicLabelPosterior_nonnegative c z ht j)
        exact Finset.mem_univ _
      have H₁ := mul_le_mul_of_nonneg_left hOne.2.2 (by norm_num : (0:ℝ)≤2)
      change 2*‖fderiv ℝ f q‖≤2*(w*η*K*(1+L+R)) at H₁
      have H₂ := mul_le_mul_of_nonneg_right hW1 (by positivity : 0≤2*η*K*(1+L+R))
      have H₃ : 0≤4*η*K^2*(1+L+R) := by positivity
      dsimp only [e]
      nlinarith only [H₁,H₂,H₃]

end
end DiffusionLower.Revision20261203
