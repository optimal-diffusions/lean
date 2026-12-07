import DiffusionLower.Dense.RevisedWeights

/-!
# Quantitative spatial Lipschitz estimate for the actual dense oracle

At fixed t the outer loss gate is constant in the position. The per-atom
derivative bound is proportional to its true posterior probability, so the
sum does not cost the number of codebook words.
-/

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff BigOperators

namespace DiffusionLower.Dense.Revised
noncomputable section

open DiffusionLower.Dense (cutoff contDiff_cutoff)

variable {d M : ℕ}

def retainedDerivative (C : Book d M) (β K E t : ℝ) (i : WordIndex M) (x : Euc d) :
    Euc d →L[ℝ] ℝ :=
  innerSL ℝ ((gate C β K E t*(deriv cutoff (likelihoodWeight C t x i/K) *
      (likelihoodWeight C t x i/K))/t) • posteriorResidual C t x i)

theorem hasFDerivAt_retained (hd : 0 < d) (C : Book d M)
    {t : ℝ} (ht : 0 < t) (β K E : ℝ) (i : WordIndex M) (x : Euc d) :
    HasFDerivAt (retained C β K E t i) (retainedDerivative C β K E t i x) x := by
  let g := gate C β K E t
  let r (z : Euc d) := likelihoodWeight C t z i/K
  have hw := (hasFDerivAt_likelihoodWeight hd C ht i x).const_mul K⁻¹
  have he : (fun z => K⁻¹*likelihoodWeight C t z i) = r := by
    funext z
    dsimp [r]
    rw [div_eq_mul_inv, mul_comm]
  rw [he] at hw
  have hc : HasDerivAt cutoff (deriv cutoff (r x)) (r x) :=
    (contDiff_cutoff.differentiable (by simp) (r x)).hasDerivAt
  have hc' := hc.comp_hasFDerivAt x hw
  have h := (hc'.const_mul g).const_add (1-g)
  convert h using 1
  · funext z
    dsimp [retained,g,r,Function.comp_def]
    ring
  · ext v : 1
    simp only [retainedDerivative,g,r,innerSL_apply_apply, real_inner_smul_left,
      smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring

theorem norm_retainedDerivative_le (hd : 0 < d) (C : Book d M)
    {t K : ℝ} (ht : 0 < t) (hK : 0 < K) (β E : ℝ) (i : WordIndex M) (x : Euc d) :
    ‖retainedDerivative C β K E t i x‖ ≤
      cutoffWeightedDerivativeConstant/t*(2*Real.sqrt d) := by
  have hr : 0 ≤ likelihoodWeight C t x i/K :=
    div_nonneg (likelihoodWeight_nonneg hd C ht x i) hK.le
  have hg0 := gate_nonneg C β K E t
  have hg1 := gate_le_one C β K E t
  have hR := norm_posteriorResidual_le hd C t x i
  unfold retainedDerivative
  rw [innerSL_apply_norm,norm_smul,Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
    abs_of_nonneg hg0, abs_of_nonneg hr, abs_of_pos ht]
  have h := abs_cutoff_deriv_mul_le hr
  have hcoef : gate C β K E t*(|deriv cutoff (likelihoodWeight C t x i/K)| *
      (likelihoodWeight C t x i/K))/t ≤ cutoffWeightedDerivativeConstant/t := by
    apply div_le_div_of_nonneg_right _ ht.le
    calc
      _ ≤ 1 * (|deriv cutoff (likelihoodWeight C t x i/K)| * (likelihoodWeight C t x i/K)) :=
        mul_le_mul_of_nonneg_right hg1 (mul_nonneg (abs_nonneg _) hr)
      _ ≤ _ := by simpa only [one_mul] using h
  exact mul_le_mul hcoef hR (norm_nonneg _) (div_nonneg cutoffWeightedDerivativeConstant_nonneg ht.le)

def correctionDerivativeConstant : ℝ := 8 + 4*cutoffWeightedDerivativeConstant

theorem correctionDerivativeConstant_pos : 0 < correctionDerivativeConstant := by
  unfold correctionDerivativeConstant
  linarith [cutoffWeightedDerivativeConstant_nonneg]

private theorem atomTerm_derivative (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    {β K t : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (hK : 0 < K) (ht : 0 < t)
    (E : ℝ) (i : WordIndex M) (x : Euc d) :
    ∃ A : Euc d →L[ℝ] Euc d,
      HasFDerivAt (fun z => (atomPosterior C β t i z*retained C β K E t i z) •
        posteriorResidual C t z i) A x ∧
      ‖A‖ ≤ correctionDerivativeConstant * atomPosterior C β t i x*(d:ℝ)/t := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  let _ := isProbabilityMeasure_prior hd hM C hβ (hβ'.trans (by norm_num))
  let R := Real.sqrt (d:ℝ)
  let p := atomPosterior C β t i
  let c := retained C β K E t i
  let z := fun y => posteriorResidual C t y i
  let A := innerSL ℝ ((p x/t) • ((C i : Euc d)-PhysicalChannel.posteriorMean (prior C β) t x))
  let B := retainedDerivative C β K E t i x
  let D := -physicalCovariance (Cloud.Revised.reference d) t x
  have hp : HasFDerivAt p A x := hasFDerivAt_atomPosterior hd hM C hβ hβ' ht i x
  have hc : HasFDerivAt c B x := hasFDerivAt_retained hd C ht β K E i x
  have hz : HasFDerivAt z D x :=
    (hasFDerivAt_physicalMean (Cloud.Revised.reference d)
      (Cloud.Revised.memLp_reference (show 1 ≤ d from hd)) ht x).const_sub (C i : Euc d)
  refine ⟨_,(hp.mul hc).smul hz,?_⟩
  have hp0 : 0 ≤ p x := atomPosterior_nonneg hd C hβ hβ' ht i x
  have hc01 : c x ∈ Set.Icc (0:ℝ) 1 := retained_mem_Icc C β K E t i x
  have hR2 : R^2 = (d:ℝ) := Real.sq_sqrt (by positivity)
  have hZ : ‖z x‖ ≤ 2*R := norm_posteriorResidual_le hd C t x i
  have hA : ‖A‖ ≤ p x/t*(2*R) := by
    dsimp [A]
    rw [innerSL_apply_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hp0 ht.le)]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hp0 ht.le)
    apply (norm_sub_le _ _).trans
    have h1 := Cloud.Revised.norm_word (C i)
    have h2 := PhysicalChannel.norm_posteriorMean_le (prior C β) t x (ae_norm_prior_le C β)
    dsimp [R]
    linarith
  have hB : ‖B‖ ≤ cutoffWeightedDerivativeConstant/t*(2*R) :=
    norm_retainedDerivative_le hd C ht hK β E i x
  have hD : ‖D‖ ≤ 4*R^2/t := by
    dsimp [D]
    rw [norm_neg]
    exact norm_physicalCovariance_le (Cloud.Revised.reference d) (Real.sqrt_nonneg _) ht
      (Cloud.Revised.ae_norm_reference_le d) x
  have hmulc : p x*c x ≤ p x := mul_le_of_le_one_right hp0 hc01.2
  have hsum : ‖p x • B+c x • A‖ ≤
      p x*(cutoffWeightedDerivativeConstant/t*(2*R)) + p x/t*(2*R) := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hp0,abs_of_nonneg hc01.1]
    have hh := mul_le_mul hc01.2 hA (norm_nonneg _) zero_le_one
    exact add_le_add (mul_le_mul_of_nonneg_left hB hp0) (by simpa only [one_mul] using hh)
  change ‖(p x*c x) • D + (p x • B+c x • A).smulRight (z x)‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp0 hc01.1),
    ContinuousLinearMap.norm_smulRight_apply]
  have hprod := mul_le_mul hmulc hD (norm_nonneg _) hp0
  have hnorm := mul_le_mul hsum hZ (norm_nonneg _) (by have h := cutoffWeightedDerivativeConstant_nonneg; positivity)
  apply (add_le_add hprod hnorm).trans_eq
  rw [show (d:ℝ)=R^2 from hR2.symm]
  unfold correctionDerivativeConstant
  ring

/-- The precise raw spatial modulus required by Appendix A.1 and (4.4). -/
theorem norm_sub_oracle_le (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    {β K t : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (hK : 0 < K) (ht : 0 < t)
    (E : ℝ) (x y : Euc d) :
    ‖oracle C β K E t x - oracle C β K E t y‖ ≤
      (t⁻¹ + (4+correctionDerivativeConstant)*(d:ℝ)/t^2)*‖x-y‖ := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  let ν := Cloud.Revised.reference d
  have hν := Cloud.Revised.memLp_reference (show 1 ≤ d from hd)
  have hmem := Cloud.Revised.ae_norm_reference_le d
  let f (i : WordIndex M) (z : Euc d) :=
    (atomPosterior C β t i z*retained C β K E t i z) • posteriorResidual C t z i
  have hF (z : Euc d) : ∃ L : Euc d →L[ℝ] Euc d,
      HasFDerivAt (oracle C β K E t) L z ∧
      ‖L‖ ≤ t⁻¹+(4+correctionDerivativeConstant)*(d:ℝ)/t^2 := by
    classical
    choose L hL hNorm using fun i : WordIndex M => atomTerm_derivative hd hM C hβ hβ' hK ht E i z
    have hS : HasFDerivAt (fun w => ∑ i, f i w) (∑ i, L i) z :=
      HasFDerivAt.fun_sum (fun i _ => hL i)
    have hExact := hasFDerivAt_exactPhysicalScore ν hν ht z
    have hp := hExact.add (hS.const_smul t⁻¹)
    have hEq : oracle C β K E t = fun w => exactScore ν t w + t⁻¹ • ∑ i, f i w :=
      funext (oracle_retained_sum hd hM C hβ hβ' ht K E)
    change HasFDerivAt (fun w => exactScore ν t w + t⁻¹ • ∑ i, f i w) _ z at hp
    rw [← hEq] at hp
    refine ⟨_,hp,?_⟩
    have hNormSum : ‖∑ i,L i‖ ≤ correctionDerivativeConstant*(d:ℝ)/t := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ i, correctionDerivativeConstant*atomPosterior C β t i z*(d:ℝ)/t :=
          Finset.sum_le_sum (fun i _ => hNorm i)
        _ = correctionDerivativeConstant*(d:ℝ)/t*(∑ i, atomPosterior C β t i z) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ _ := mul_le_of_le_one_right (by have h := correctionDerivativeConstant_pos; positivity)
          (sum_atomPosterior_le_one hd C hβ hβ' ht z)
    apply (norm_add_le _ _).trans
    have hEg := norm_fderiv_exactPhysicalScore_le ν (Real.sqrt_nonneg _) ht hmem z
    rw [hExact.fderiv,Real.sq_sqrt (by positivity : (0:ℝ)≤d)] at hEg
    have hS2 : ‖t⁻¹ • (∑ i,L i)‖ ≤ t⁻¹*(correctionDerivativeConstant*(d:ℝ)/t) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
      exact mul_le_mul_of_nonneg_left hNormSum (inv_nonneg.mpr ht.le)
    apply (add_le_add hEg hS2).trans_eq
    field_simp
    ring
  apply (convex_univ : Convex ℝ (Set.univ : Set (Euc d))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ((hF z).choose_spec.1).differentiableAt)
    (fun z _ => (hF z).choose_spec.1.fderiv.symm ▸ (hF z).choose_spec.2)
    (Set.mem_univ _) (Set.mem_univ _)

end
end DiffusionLower.Dense.Revised
