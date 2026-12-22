import DiffusionLower.Revision20261203.PreprocessingWrappedLaplaceSmooth
import DiffusionLower.Revision20261203.PreprocessingWrappedAmbientScore
import DiffusionLower.Smoothness.ParametricIntegral
import DiffusionLower.Smoothness.Kernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual positive Gaussian heat and score are jointly smooth
for every finite prior, including the unbounded periodic/Gaussian
measure of Appendix A.17. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3700000
variable {m : ℕ}

private theorem wrapped_uniform_polynomial_exp_bound (j : ℕ) {c : ℝ} (hc : 0<c) :
    ∃ B : ℝ, 0<B ∧ ∀ r≥0, (1+r)^j*exp (-c*r)≤B := by
  have hT := tendsto_exp_mul_div_rpow_atTop (j:ℝ) c hc
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hT.eventually (eventually_ge_atTop (1:ℝ)))
  let B := max ((max 1 A)^j) (exp c)
  refine ⟨B,(exp_pos c).trans_le (le_max_right _ _),fun r hr => ?_⟩
  by_cases h : A≤1+r
  · have hR : 0<1+r := by linarith
    have W := hA (1+r) h
    rw [rpow_natCast,le_div_iff₀ (pow_pos hR _),one_mul] at W
    refine le_trans ?_ (le_max_right _ _)
    calc
      _ ≤ exp (c*(1+r))*exp (-c*r) := mul_le_mul_of_nonneg_right W (exp_nonneg _)
      _ = _ := by rw [←exp_add]; congr 1; ring
  · refine le_trans ?_ (le_max_left _ _)
    exact (mul_le_of_le_one_right (pow_nonneg (by linarith : 0≤1+r) _) (exp_le_one_iff.2 (by nlinarith))).trans
      (pow_le_pow_left₀ (by linarith) ((le_of_not_ge h).trans (le_max_right _ _)) _)

def wrappedGaussianLaplaceLinear (y : Euc m) : (ℝ × Euc m) →L[ℝ] ℝ :=
  ‖y‖^2 • ContinuousLinearMap.fst ℝ ℝ (Euc m) +
    (innerSL ℝ y).comp (ContinuousLinearMap.snd ℝ ℝ (Euc m))

theorem wrappedGaussianLaplaceLinear_continuous :
    Continuous (wrappedGaussianLaplaceLinear (m:=m)) := by
  unfold wrappedGaussianLaplaceLinear
  exact (continuous_norm.pow 2 |>.smul continuous_const).add
    ((innerSL ℝ).continuous.clm_comp continuous_const)

theorem wrappedGaussianLaplaceLinear_apply (y : Euc m) (q : ℝ × Euc m) :
    wrappedGaussianLaplaceLinear y q=q.1*‖y‖^2+⟪y,q.2⟫ := by
  simp [wrappedGaussianLaplaceLinear,mul_comm]

private theorem wrappedGaussianLaplaceLinear_norm (y : Euc m) :
    ‖wrappedGaussianLaplaceLinear y‖≤2*(1+‖y‖^2) := by
  unfold wrappedGaussianLaplaceLinear
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hF := ContinuousLinearMap.norm_fst_le (𝕜:=ℝ) (E:=ℝ) (F:=Euc m)
  have hS := ContinuousLinearMap.norm_snd_le (𝕜:=ℝ) (E:=ℝ) (F:=Euc m)
  have hB := (ContinuousLinearMap.opNorm_comp_le (innerSL ℝ y)
    (ContinuousLinearMap.snd ℝ ℝ (Euc m))).trans
      (mul_le_of_le_one_right (norm_nonneg _) hS)
  rw [innerSL_apply_norm] at hB
  refine (add_le_add (mul_le_of_le_one_right (sq_nonneg _) hF) hB).trans ?_
  nlinarith only [sq_nonneg (‖y‖-1)]

theorem wrapped_finite_prior_heat_joint_smooth (P : Measure (Euc m)) [IsFiniteMeasure P] :
    ContDiffOn ℝ ∞ (fun q : ℝ × Euc m => smoothedDensity P q.1 q.2) (positiveTime m) := by
  let U := {q : ℝ × Euc m | q.1<0}
  have hU : IsOpen U := isOpen_lt continuous_fst continuous_const
  let a := wrappedGaussianLaplaceLinear (m:=m)
  let L := fun q : ℝ × Euc m => ∫ y : Euc m, wrappedLaplaceIntegrand a (fun _ => (1:ℝ)) q y ∂P
  have hL : ContDiffOn ℝ ∞ L U := by
    apply wrapped_laplace_contDiff_of_all_local_bounds hU a wrappedGaussianLaplaceLinear_continuous _ continuous_const
    intro j q₀ hq₀
    let δ := -q₀.1/2
    have hq : q₀.1<0 := hq₀
    have hδ : 0<δ := by unfold δ; linarith
    have hDist {q : ℝ × Euc m} (h : q∈ball q₀ δ) : ‖q-q₀‖<δ := by
      rwa [mem_ball,dist_eq_norm] at h
    have hLeft (q : ℝ × Euc m) (h : q∈ball q₀ δ) : q.1≤-δ := by
      have W := (norm_fst_le (q-q₀)).trans_lt (hDist h)
      change |q.1-q₀.1|<δ at W
      have H := le_abs_self (q.1-q₀.1)
      unfold δ at *
      linarith only [W,H]
    let M := ‖q₀.2‖+δ
    have hM : 0≤M := add_nonneg (norm_nonneg _) hδ.le
    have hRight (q : ℝ × Euc m) (h : q∈ball q₀ δ) : ‖q.2‖≤M := by
      have W := (norm_snd_le (q-q₀)).trans (hDist h).le
      change ‖q.2-q₀.2‖≤δ at W
      calc
        _ = ‖(q.2-q₀.2)+q₀.2‖ := by rw [sub_add_cancel]
        _ ≤ ‖q.2-q₀.2‖+‖q₀.2‖ := norm_add_le _ _
        _ ≤ _ := (add_le_add_left W _).trans_eq (add_comm _ _)
    obtain ⟨B,hB,hBound⟩ := wrapped_uniform_polynomial_exp_bound j (by positivity : 0<δ/2)
    refine ⟨δ,hδ,fun q h => (hLeft q h).trans_lt (neg_lt_zero.2 hδ),
      2^j*B*exp (M^2/(2*δ)),fun q hq y => ?_⟩
    have hYoung : M*‖y‖ ≤ (δ/2)*‖y‖^2+M^2/(2*δ) := by
      have H := sq_nonneg (δ*‖y‖-M)
      apply (le_of_mul_le_mul_right ?_ (show 0<2*δ by positivity))
      field_simp [hδ.ne']
      nlinarith only [H]
    have he : a y q ≤ -(δ/2)*‖y‖^2+M^2/(2*δ) := by
      rw [wrappedGaussianLaplaceLinear_apply]
      have hA := mul_le_mul_of_nonneg_right (hLeft q hq) (sq_nonneg ‖y‖)
      have hI := (real_inner_le_norm y q.2).trans (mul_le_mul_of_nonneg_left (hRight q hq) (norm_nonneg _))
      nlinarith only [hA,hI,hYoung]
    rw [norm_one,mul_one]
    calc
      _ ≤ (2*(1+‖y‖^2))^j * exp (-(δ/2)*‖y‖^2+M^2/(2*δ)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (wrappedGaussianLaplaceLinear_norm y) _)
          (exp_le_exp.2 he) (exp_nonneg _) (by positivity)
      _ = (2:ℝ)^j*((1+‖y‖^2)^j*exp (-(δ/2)*‖y‖^2))*exp (M^2/(2*δ)) := by
        rw [mul_pow,exp_add]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [neg_mul] using hBound (‖y‖^2) (sq_nonneg _)
  let V := positiveTime m
  have hV : IsOpen V := isOpen_positiveTime m
  let g := fun q : ℝ × Euc m => (-1/(2*q.1),(q.1)⁻¹ • q.2)
  have hTs (q : ℝ × Euc m) (hq : q∈V) : 0<q.1 := hq
  have hG : ContDiffOn ℝ ∞ g V := by
    apply ContDiffOn.prodMk
    · exact contDiffOn_const.div (contDiffOn_const.mul contDiffOn_fst) (fun q hq => by positivity [hTs q hq])
    · exact (contDiffOn_fst.inv (fun q hq => (hTs q hq).ne')).smul contDiffOn_snd
  have hgU : MapsTo g V U := by
    intro q hq
    change -1/(2*q.1)<0
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity [hTs q hq])
  have hK : ContDiffOn ℝ ∞ (fun q : ℝ × Euc m => gaussianKernel m q.1 q.2) V :=
    contDiffOn_gaussianKernel m
  refine (hK.mul (hL.comp hG hgU)).congr ?_
  intro q hq
  have ht := hTs q hq
  symm
  change gaussianKernel m q.1 q.2*L (g q)=smoothedDensity P q.1 q.2
  unfold L smoothedDensity
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [wrappedLaplaceIntegrand,smul_eq_mul,mul_one,wrappedGaussianLaplaceLinear_apply]
  unfold gaussianKernel g
  simp only [real_inner_smul_right]
  rw [mul_assoc,←exp_add]
  congr 2
  rw [norm_sub_sq_real,real_inner_comm q.2 y]
  field_simp [ht.ne']
  ring

theorem wrapped_true_exact_score_joint_smooth (P : Measure (Euc m)) [IsProbabilityMeasure P] :
    ContDiffOn ℝ ∞ (fun q : ℝ × Euc m => exactScore P q.1 q.2) (positiveTime m) := by
  let V := positiveTime m
  let f := fun q : ℝ × Euc m => smoothedDensity P q.1 q.2
  let A := fun q : ℝ × Euc m => fderiv ℝ (fun z => smoothedDensity P q.1 z) q.2
  let C := ContinuousLinearMap.inr ℝ ℝ (Euc m)
  have hV : IsOpen V := isOpen_positiveTime m
  have hF : ContDiffOn ℝ ∞ f V := wrapped_finite_prior_heat_joint_smooth P
  have hA : ContDiffOn ℝ ∞ A V := by
    have H := hF.fderiv_of_isOpen hV (by simp : (∞ : WithTop ℕ∞)+1≤∞)
    refine (H.clm_comp (contDiffOn_const (c:=C))).congr (fun q hq => ?_)
    have H1 : HasFDerivAt (fun z : Euc m => (q.1,z)) C q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have H2 := ((hF.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hq)).hasFDerivAt
    exact (H2.comp q.2 H1).fderiv
  let W := (toDual ℝ (Euc m)).symm
  have hGrad : ContDiffOn ℝ ∞ (fun q => W (A q)) V := W.contDiff.contDiffOn.comp hA (mapsTo_univ _ _)
  have hInv : ContDiffOn ℝ ∞ (fun q => (f q)⁻¹) V :=
    hF.inv (fun q hq => (Dense.PhysicalChannel.smoothedDensity_pos P hq _).ne')
  exact hInv.smul hGrad

end
end DiffusionLower.Revision20261203
