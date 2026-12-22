import DiffusionLower.Revision20261203.PreprocessingWrappedResponsibilityLip
import DiffusionLower.Revision20261203.PreprocessingWrappedScoreMoment
import DiffusionLower.Revision20261203.PreprocessingWrappedTruePosteriorEnergy
import DiffusionLower.Revision20261203.PreprocessingWrappedClippedSmooth

/-! True common-center posterior energy gives the literal clipped
oracle spatial modulus, with no cardinality-of-labels loss. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal NNReal BigOperators RealInnerProductSpace
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3500000
variable {r m : ℕ} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
local notation "Pst" => Dense.PhysicalChannel.posterior
local notation "PM" => Dense.PhysicalChannel.posteriorMean

omit [Fintype I] [Nonempty I] [DecidableEq I] in
theorem wrapped_two_posterior_score_difference {d : ℕ}
    (P Q : Measure (Euc d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : MemLp id 2 P) (hQ : MemLp id 2 Q) {t E : ℝ} (ht : 0<t) (hE : 0≤E)
    (s : Euc d → Euc d)
    (hP' : ∀ x,(∫ z,‖z-s x‖^2 ∂Pst P t x)≤E)
    (hQ' : ∀ x,(∫ z,‖z-s x‖^2 ∂Pst Q t x)≤E) :
    let W := fun x => exactScore P t x-exactScore Q t x
    (∀ x,‖W x‖≤2*sqrt E/t) ∧
    ∀ x y,‖W x-W y‖≤(2*E/t^2)*‖x-y‖ := by
  intro W
  have hNative (x : Euc d) : W x=t⁻¹ • (PM P t x-PM Q t x) := by
    unfold W
    rw [Dense.PhysicalChannel.exactScore_eq P hP ht,Dense.PhysicalChannel.exactScore_eq Q hQ ht,← smul_sub]
    congr 1
    abel
  constructor
  · intro x
    rw [hNative,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ht)]
    have H : ‖PM P t x-PM Q t x‖≤2*sqrt E := by
      rw [show PM P t x-PM Q t x=(PM P t x-s x)-(PM Q t x-s x) by abel]
      refine (norm_sub_le _ _).trans ?_
      exact (add_le_add
        (wrapped_physical_moment_controls_covariance_mean P ht hE x _ (hP' x)).2
        (wrapped_physical_moment_controls_covariance_mean Q ht hE x _ (hQ' x)).2).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring)
  · intro x y
    have hDer (x : Euc d) : HasFDerivAt W
        (t⁻¹ • (physicalCovariance P t x-physicalCovariance Q t x)) x := by
      have H := ((hasFDerivAt_physicalMean P hP ht x).sub
        (hasFDerivAt_physicalMean Q hQ ht x)).const_smul t⁻¹
      rw [funext hNative]
      exact H
    apply (convex_univ : Convex ℝ (univ : Set (Euc d))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hDer z).differentiableAt) _ (mem_univ _) (mem_univ _)
    intro x _
    rw [(hDer x).fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ht)]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (wrapped_physical_moment_controls_covariance_mean P ht hE x _ (hP' x)).1
        (wrapped_physical_moment_controls_covariance_mean Q ht hE x _ (hQ' x)).1)
      (by positivity)).trans_eq (by ring)

theorem wrapped_actual_score_and_clipped_spatial_from_posterior
    {M R D C : ℝ} (hM : 0≤M) (hR : 0≤R) (hRD : R≤D) (hC : 0≤C)
    (hχ : ∀ z, |deriv Dense.cutoff z|≤M)
    (c : I → Euc r) (hCenters : ∀ i,‖c i‖^2≤R)
    (P basePrior : Measure (Euc (r+m))) (single : I → Measure (Euc (r+m)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure basePrior] [∀ i, IsProbabilityMeasure (single i)]
    (hP : MemLp id 2 P) (hPublic : MemLp id 2 basePrior) (hSingle : ∀ i,MemLp id 2 (single i))
    (s : ℝ → Euc (r+m) → Euc (r+m))
    (hEnergy : ∀ t≥1, ∀ x,
      (∫ y, ‖y-s t x‖^2 ∂Pst P t x)≤C*D ∧
      (∫ y, ‖y-s t x‖^2 ∂Pst basePrior t x)≤C*D ∧
      ∀ i,(∫ y, ‖y-s t x‖^2 ∂Pst (single i) t x)≤C*D)
    {T eps : ℝ} (_hT : 0<T) (he : 0<eps) (seen : Finset I)
    (t : ℝ) (ht : 1≤t) (x y : Euc (r+m)) :
    let _E := C*D
    let w := fun i z => wrappedResponsibilityGate (wrappedPublicLabelPosterior c (physicalBlockSplit r m z).1 t i)
    let W := fun i z => exactScore (single i) t z-exactScore basePrior t z
    let F := fun z => exactScore basePrior t z + wrappedTimeGate T t •
      ∑ i ∈ seen, w i z • wrappedScoreClip t eps (W i z)
    let K := C+4*(1+3*M)*C+48*M*(1+C)
    ‖exactScore P t x-exactScore P t y‖≤(t⁻¹+K*D/t^2)*‖x-y‖ ∧
      ‖F x-F y‖≤(t⁻¹+K*D/t^2)*‖x-y‖ := by
  intro E w W F K
  have ht0 : 0<t := by linarith
  have hD : 0≤D := hR.trans hRD
  have hE : 0≤E := by unfold E; positivity
  have hK : C≤K := by
    have h₁ : 0≤4*(1+3*M)*C := by positivity
    have h₂ : 0≤48*M*(1+C) := by positivity
    unfold K
    linarith only [h₁,h₂]
  have hTrue : ‖exactScore P t x-exactScore P t y‖≤(t⁻¹+E/t^2)*‖x-y‖ := by
    apply (convex_univ : Convex ℝ (univ : Set (Euc (r+m)))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hasFDerivAt_exactPhysicalScore P hP ht0 z).differentiableAt)
      (fun z _ => wrapped_physical_score_fderiv_from_energy P hP ht0 hE z _ (hEnergy t ht z).1)
      (mem_univ _) (mem_univ _)
  have hBase : ‖exactScore basePrior t x-exactScore basePrior t y‖≤(t⁻¹+E/t^2)*‖x-y‖ := by
    exact (convex_univ : Convex ℝ (univ : Set (Euc (r+m)))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hasFDerivAt_exactPhysicalScore basePrior hPublic ht0 z).differentiableAt)
      (fun z _ => wrapped_physical_score_fderiv_from_energy basePrior hPublic ht0 hE z _ (hEnergy t ht z).2.1)
      (mem_univ _) (mem_univ _)
  have hR' (i j : I) : ‖c j-c i‖≤2*sqrt R := by
    apply (norm_sub_le _ _).trans
    rw [two_mul]
    exact add_le_add ((le_sqrt (norm_nonneg _) hR).2 (hCenters j))
      ((le_sqrt (norm_nonneg _) hR).2 (hCenters i))
  have hW (i : I) := wrapped_two_posterior_score_difference (single i) basePrior (hSingle i) hPublic
    ht0 hE (s t) (fun z => (hEnergy t ht z).2.2 i) (fun z => (hEnergy t ht z).2.1)
  have hSum := wrapped_aggregate_responsibility_lip ht0 he hM (by positivity : 0≤2*sqrt R)
    (by positivity : 0≤2*sqrt E/t) (by positivity : 0≤2*E/t^2)
    hχ c hR' seen W (fun i => (hW i).1) (fun i => (hW i).2) x y
  let S := fun z => ∑ i ∈ seen, w i z • wrappedScoreClip t eps (W i z)
  let k := wrappedTimeGate T t
  have hk : k∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (Dense.cutoff_nonneg _) (Dense.cutoff_nonneg _),
      (mul_le_of_le_one_left (Dense.cutoff_nonneg _) (Dense.cutoff_le_one _)).trans (Dense.cutoff_le_one _)⟩
  have HScale : 2*((1+3*M)*(2*E/t^2)+(12*M*(2*sqrt R)/(1+t))*(2*sqrt E/t))≤
      (4*(1+3*M)*E+48*M*(R+E))/t^2 := by
    have hCross : 2*sqrt R*sqrt E≤R+E := by
      nlinarith only [sq_sqrt hR,sq_sqrt hE,sq_nonneg (sqrt R-sqrt E)]
    have hRatio : 1/(1+t)≤1/t := div_le_div_of_nonneg_left zero_le_one ht0 (by linarith)
    have H : (12*M*(2*sqrt R)/(1+t))*(2*sqrt E/t)≤
        (12*M*(2*sqrt R)/t)*(2*sqrt E/t) :=
      mul_le_mul_of_nonneg_right
        (by simp_rw [div_eq_mul_inv,← one_div]; exact mul_le_mul_of_nonneg_left hRatio (by positivity))
        (by positivity)
    calc
      _ ≤ 2*((1+3*M)*(2*E/t^2)+(12*M*(2*sqrt R)/t)*(2*sqrt E/t)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right H _) (by norm_num)
      _ = (4*(1+3*M)*E+48*M*(2*sqrt R*sqrt E))/t^2 := by ring
      _ ≤ _ := by gcongr
  constructor
  · refine hTrue.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    apply add_le_add_right
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK hD) (sq_nonneg _)
  · change ‖exactScore basePrior t x+k • S x-(exactScore basePrior t y+k • S y)‖ ≤ _
    rw [show exactScore basePrior t x+k • S x-(exactScore basePrior t y+k • S y)=
      (exactScore basePrior t x-exactScore basePrior t y)+k • (S x-S y) by rw [smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hk.1]
    have H := (mul_le_of_le_one_left (norm_nonneg (S x-S y)) hk.2).trans (hSum.trans
      (mul_le_mul_of_nonneg_right HScale (norm_nonneg _)))
    refine (add_le_add hBase H).trans ?_
    rw [←add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hK' : E+(4*(1+3*M)*E+48*M*(R+E))≤K*D := by
      unfold E K
      nlinarith only [mul_nonneg hM (sub_nonneg.2 hRD)]
    rw [add_assoc,←add_div]
    exact add_le_add_right (div_le_div_of_nonneg_right hK' (sq_nonneg _)) _

end
end DiffusionLower.Revision20261203
