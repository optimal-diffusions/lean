import DiffusionLower.Revision20261203.PreprocessingWrappedClipLip
import DiffusionLower.Revision20261203.PreprocessingWrappedWeightDerivatives

/-! Pairwise spatial Lipschitz bound for the true clipped aggregate.
At most two labels can contribute to a two-point difference, regardless
of the total number of books. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace BigOperators
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3100000
variable {r m : ℕ} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]

omit [DecidableEq I] in
theorem wrapped_responsibility_lip {M R t : ℝ} (ht : 0<t) (hM : 0≤M) (hR : 0≤R)
    (hD : ∀ z, |deriv Dense.cutoff z|≤M)
    (c : I → Euc r) (hC : ∀ i j,‖c j-c i‖≤R) (i : I) (x y : Euc (r+m)) :
    |wrappedResponsibilityGate (wrappedPublicLabelPosterior c (physicalBlockSplit r m x).1 t i)-
      wrappedResponsibilityGate (wrappedPublicLabelPosterior c (physicalBlockSplit r m y).1 t i)|≤
        (12*M*R/(1+t))*‖x-y‖ := by
  let f := fun z : Euc r => wrappedPublicLabelPosterior c z t i
  let e := physicalBlockSplit r m
  have hW (z z' : Euc r) : ‖f z-f z'‖≤(R/(1+t))*‖z-z'‖ := by
    apply (convex_univ : Convex ℝ (univ : Set (Euc r))).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => wrappedPublicLabelPosterior_differentiable c ht i x) _ (mem_univ _) (mem_univ _)
    intro x _
    refine (wrappedPublicLabelPosterior_fderiv_bound c x ht hR i (hC i)).trans ?_
    have H : 0≤f x := wrappedPublicLabelPosterior_nonnegative c x ht i
    have H' : f x≤1 := by
      rw [←wrappedPublicLabelPosterior_sum c x ht]
      exact Finset.single_le_sum (fun j _ => wrappedPublicLabelPosterior_nonnegative c x ht j)
        (Finset.mem_univ i)
    have h1 : f x/(1+t)≤1/(1+t) := div_le_div_of_nonneg_right H' (by positivity)
    have h2 : R*(1-f x)≤R := mul_le_of_le_one_right hR (by linarith)
    exact (mul_le_mul h1 h2 (by positivity [sub_nonneg.2 H']) (by positivity)).trans_eq (by ring)
  have hχ (a b : ℝ) : |Dense.cutoff a-Dense.cutoff b|≤M*|a-b| := by
    change ‖Dense.cutoff a-Dense.cutoff b‖≤M*‖a-b‖
    exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => Dense.contDiff_cutoff.differentiable (by simp) z) (fun z _ => hD z)
      (mem_univ _) (mem_univ _)
  change |wrappedResponsibilityGate (f (e x).1)-wrappedResponsibilityGate (f (e y).1)|≤_
  unfold wrappedResponsibilityGate
  apply (hχ _ _).trans
  rw [show 12*f (e x).1-7-(12*f (e y).1-7)=12*(f (e x).1-f (e y).1) by ring,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤12),←Real.norm_eq_abs]
  have hE : ‖(e x).1-(e y).1‖≤‖x-y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [physicalBlockSplit_norm_sq]
    change ‖(e x).1-(e y).1‖^2≤‖(e (x-y)).1‖^2+‖(e (x-y)).2‖^2
    rw [map_sub]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have H := (hW (e x).1 (e y).1).trans (mul_le_mul_of_nonneg_left hE (by positivity : 0≤R/(1+t)))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤12))
    hM).trans_eq (by ring)

theorem wrapped_aggregate_responsibility_lip {M R t eps B L : ℝ}
    (ht : 0<t) (he : 0<eps) (hM : 0≤M) (hR : 0≤R) (hB : 0≤B) (hL : 0≤L)
    (hD : ∀ z, |deriv Dense.cutoff z|≤M)
    (c : I → Euc r) (hC : ∀ i j,‖c j-c i‖≤R)
    (seen : Finset I) (W : I → Euc (r+m) → Euc (r+m))
    (hW : ∀ i x,‖W i x‖≤B)
    (hWL : ∀ i x y,‖W i x-W i y‖≤L*‖x-y‖)
    (x y : Euc (r+m)) :
    let w := fun i z => wrappedResponsibilityGate (wrappedPublicLabelPosterior c
      (physicalBlockSplit r m z).1 t i)
    let C := fun z => ∑ i ∈ seen, w i z • wrappedScoreClip t eps (W i z)
    ‖C x-C y‖≤2*((1+3*M)*L+(12*M*R/(1+t))*B)*‖x-y‖ := by
  intro w C
  classical
  let p := fun i z => wrappedPublicLabelPosterior c (physicalBlockSplit r m z).1 t i
  let good := fun z => seen.filter (fun i => 2/3<p i z)
  let U := good x ∪ good y
  have hU (z : Euc (r+m)) : (good z).card≤1 := by
    apply Finset.card_le_one_iff.2
    intro i j hi hj
    have hi0 := (Finset.mem_filter.1 hi).2
    have hj0 := (Finset.mem_filter.1 hj).2
    exact wrappedPublicLabelPosterior_gtHalf_unique c (physicalBlockSplit r m z).1 ht
      (by linarith only [hi0]) (by linarith only [hj0])
  have hCard : U.card≤2 := (Finset.card_union_le _ _).trans (Nat.add_le_add (hU x) (hU y))
  let f := fun i z => wrappedScoreClip t eps (W i z)
  let G := fun i => w i x • f i x-w i y • f i y
  have hSub : U⊆seen := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hEq : C x-C y=∑ i ∈ U, G i := by
    unfold C
    rw [← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset hSub
    intro i hi hu
    have hx : p i x≤2/3 := le_of_not_gt (fun h => hu (Finset.mem_union_left _
      (Finset.mem_filter.2 ⟨hi,h⟩)))
    have hy : p i y≤2/3 := le_of_not_gt (fun h => hu (Finset.mem_union_right _
      (Finset.mem_filter.2 ⟨hi,h⟩)))
    unfold G
    rw [show w i x=0 from wrappedResponsibilityGate_zero hx,
      show w i y=0 from wrappedResponsibilityGate_zero hy,zero_smul,zero_smul,sub_zero]
  let D := ((1+3*M)*L+(12*M*R/(1+t))*B)*‖x-y‖
  have hD0 : 0≤D := by unfold D; positivity
  have hBound (i : I) : ‖G i‖≤D := by
    have hF : ‖f i x-f i y‖≤(1+3*M)*L*‖x-y‖ := by
      refine (wrapped_clip_uniform_spatial_modulus hM hD ht he (W i x) (W i y)).trans ?_
      exact (mul_le_mul_of_nonneg_left (hWL i x y) (by positivity : 0≤1+3*M)).trans_eq (by ring)
    have hW0 : 0≤w i x := Dense.cutoff_nonneg _
    have hW1 : w i x≤1 := Dense.cutoff_le_one _
    have hdiff : G i=w i x • (f i x-f i y)+(w i x-w i y) • f i y := by
      unfold G
      rw [smul_sub,sub_smul]
      abel
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hW0]
    have h₁ := (mul_le_of_le_one_left (norm_nonneg (f i x-f i y)) hW1).trans hF
    have h₂ := mul_le_mul (wrapped_responsibility_lip ht hM hR hD c hC i x y)
      ((wrappedScoreClip_norm_le t eps (W i y)).trans (hW i y)) (norm_nonneg _) (by positivity)
    unfold D
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  calc
    _ = ‖∑ i ∈ U, G i‖ := congrArg norm hEq
    _ ≤ ∑ i ∈ U, ‖G i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ U, D := Finset.sum_le_sum (fun i _ => hBound i)
    _ = (U.card:ℝ)*D := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 2*D := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hD0
    _ = _ := by unfold D;ring

end
end DiffusionLower.Revision20261203
