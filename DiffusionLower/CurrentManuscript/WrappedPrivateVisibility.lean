import DiffusionLower.CurrentManuscript.WrappedRetainedProbability
import DiffusionLower.Revision20261203.PreprocessingWrappedPrivateVisibility

/-! Mixed-size bound for an actual private correction. The two rare
events are under the true independent threshold / retained phases law. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal BigOperators

namespace DiffusionLower.CurrentManuscript
open Revision20261203
noncomputable section
set_option maxHeartbeats 4600000
variable {r m k n : ℕ} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]

omit [DecidableEq I] in
theorem current_wrapped_local_clip_zero
    (c : I → Euc r) (i : I) (A : Euc r → ℝ)
    (hA : Measurable A) (hB : ∀ y, A y∈Icc 0 1)
    (U : Fin n → Fin m → ℝ) (hn : 0<n)
    {ell v t ρ eps : ℝ} (hl : 0<ell) (hv : 0<v) (ht : 0<t)
    (hρ : 0≤ρ) (_hρ1 : ρ≤1) (he : 0<eps) (hSize : sqrt t*(7*ρ)≤eps/4)
    (q : Euc (r+m))
    (hWeight : ‖fderiv ℝ (fun z => wrappedPublicLabelPosterior c z t i) (physicalBlockSplit r m q).1‖≤ρ)
    (hGate : ‖fderiv ℝ (fun z => trueWrappedBridgeGate (c i) z t A) (physicalBlockSplit r m q).1‖≤ρ)
    (hPayload : U∉currentWrappedPayloadBad ell v t ρ (physicalBlockSplit r m q).2) :
    wrappedScoreClip t eps (gradient (fun y => log (wrappedLocalRatio c i A U ell v t y)) q)=0 := by
  refine wrappedScoreClip_zero ht he _ ?_
  exact (mul_le_mul_of_nonneg_left
    (current_wrapped_local_log_gradient_small c i A hA hB U hn hl hv ht hρ q hWeight hGate hPayload)
    (sqrt_nonneg _)).trans hSize

theorem current_wrapped_private_mixed_size_visibility
    (c : I → Euc r) (i : I) [Nonempty {j : I // j≠i}] (hSep : ∀ j≠i,c j≠c i)
    (n : Fin k → ℕ) (hk : 0<k) (hn : ∀ j,0<n j)
    {ell v T θ t ρ eps L lo hi B : ℝ} (hl : 0<ell) (hv : 0<v) (ht : 0<t)
    (hρ : 0≤ρ) (hρ1 : ρ≤1) (he : 0<eps) (hSize : sqrt t*(7*ρ)≤eps/4)
    (hL : 0≤L) (hLip : ∀ x y, |wrappedCloudActivation x-wrappedCloudActivation y|≤L*|x-y|)
    (hInt : lo<hi) (hB : 0≤B)
    (hThr : (L/(1+t))*exp (-B^2/(2*(π/2)^2))≤ρ)
    (q : Euc (r+m))
    (hWeight : ‖fderiv ℝ (fun z => wrappedPublicLabelPosterior c z t i) (physicalBlockSplit r m q).1‖≤ρ)
    (hH : ∀ j, (1/2:ℝ≥0∞) ≤ (iidLaw
      (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (n j))
      (originalWrappedRetentionEvent ell v T θ m (n j))) :
    let ν := fun j => retainedBookLaw (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (n j))
      (originalWrappedRetentionEvent ell v T θ m (n j))
    let x := (physicalBlockSplit r m q).2
    (wrappedPrivateBookLaw n ell v T θ lo hi : Measure (WrappedPrivateBook m n))
      {p | wrappedPrivateCorrectionVisible c i n ell v t eps q p} ≤
      ENNReal.ofReal (2*(B+3)/(hi-lo)) + (k:ℝ≥0∞)⁻¹ * ∑ j, ν j (currentWrappedPayloadBad ell v t ρ x) := by
  intro ν x
  let μ := wrappedUniformThresholdLaw lo hi
  let _ : IsProbabilityMeasure μ := wrappedUniformThresholdLaw_probability hInt
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hl
  let _ (j : Fin k) : IsProbabilityMeasure (ν j) := retainedBookLaw_probability _ _
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<1/2) (hH j))) (measure_ne_top _ _)
  let z := (physicalBlockSplit r m q).1
  let Th := fun V => ‖fderiv ℝ (fun y => trueWrappedBridgeGate (c i) y t
    (fun g => wrappedCloudActivation (V-wrappedLabelConeMaximum c i g))) z‖
  let E := {V : ℝ | ρ<Th V}
  let F := fun j => currentWrappedPayloadBad (n:=n j) ell v t ρ x
  let G := {p : WrappedPrivateBook m n | p.2.1∈E ∨ p.2.2∈F p.1}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (wrapped_actual_threshold_gradient_borel c i ht z)
  have hF (j : Fin k) : MeasurableSet (F j) := currentWrappedPayloadBad_measurable hl hv ht (hn j) x
  have hG : MeasurableSet G := by
    change @MeasurableSet _ (⨅ j : Fin k, MeasurableSpace.map (Sigma.mk j) inferInstance) G
    apply MeasurableSpace.measurableSet_iInf.2
    intro j
    change MeasurableSet (Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' F j)
    exact (hE.preimage measurable_fst).union ((hF j).preimage measurable_snd)
  have hSub : {p | wrappedPrivateCorrectionVisible c i n ell v t eps q p}⊆G := by
    intro p hp
    by_contra! H
    let A := fun g => wrappedCloudActivation (p.2.1-wrappedLabelConeMaximum c i g)
    have hAm : Measurable A := wrappedCloudActivation_properties.1.comp
      (measurable_const.sub (gaussianHardMaximum_continuous _ _).measurable)
    have hBr : ∀ g,A g∈Icc 0 1 := fun _ => wrappedCloudActivation_properties.2.2.2.1 _
    have hEt : Th p.2.1≤ρ := le_of_not_gt (fun W => H (Or.inl W))
    have hFt : p.2.2∉F p.1 := fun W => H (Or.inr W)
    exact hp (current_wrapped_local_clip_zero c i A hAm hBr p.2.2 (hn p.1) hl hv ht hρ hρ1 he
      hSize q hWeight hEt hFt)
  refine (measure_mono hSub).trans ?_
  let b := ENNReal.ofReal (2*(B+3)/(hi-lo))
  have hMb : μ E≤b := (measure_mono (fun V h => hThr.trans_lt h)).trans
    (wrapped_threshold_derivative_visible_rare c z i hSep wrappedCloudActivation
      wrappedCloudActivation_properties.1 ht hL hLip wrappedCloudActivation_properties.2.1
      wrappedCloudActivation_properties.2.2.1 wrappedCloudActivation_properties.2.2.2.1 hInt hB)
  unfold wrappedPrivateBookLaw
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul]
  have H (j : Fin k) : (μ.prod (ν j)) (Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' F j) ≤ b+ν j (F j) := by
    refine (measure_union_le _ _).trans ?_
    rw [← Measure.map_apply measurable_fst hE,← Measure.map_apply measurable_snd (hF j),
      (measurePreserving_fst (μ:=μ) (ν:=ν j)).map_eq,(measurePreserving_snd (μ:=μ) (ν:=ν j)).map_eq]
    exact add_le_add_left hMb _
  calc
    _ ≤ ∑ j, (k:ℝ≥0∞)⁻¹*(b+ν j (F j)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Measure.map_apply (wrapped_measurable_sigma_section j) hG]
      exact mul_le_mul' le_rfl (H j)
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [←mul_assoc,ENNReal.mul_inv_cancel (by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top k),
        one_mul,Finset.mul_sum]
      unfold b F
      rw [show 2*(B+3)=2*B+2*3 by ring]

end
end DiffusionLower.CurrentManuscript
