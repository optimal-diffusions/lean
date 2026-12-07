import SqrtDiffusion.November.GaussianSpatialStein

open MeasureTheory Real Set
open scoped InnerProductSpace ContDiff Topology
noncomputable section
namespace SqrtDiffusion.November
open SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- On a compact set of observations, derivatives of the actual fixed-signal
flux are bounded uniformly over *all* prior draws. Gaussian damping pays for
the polynomial residual, so no higher prior moment is needed. -/
theorem latentSteinFlux_compact_bound (prior : Measure E) [IsProbabilityMeasure prior]
    (h₂ : MemLp id 2 prior) (u : ℝ) (e : E) (s : Set E) (hs : IsCompact s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ s, ∀ x, ‖latentSteinFlux prior u e x z‖ ≤ M ∧
      ‖fderiv ℝ (latentSteinFlux prior u e x) z e‖ ≤ M := by
  let r := fun z ↦ z-posteriorMean prior u z
  let C := posteriorCovariance prior u
  let H := fun z ↦ operatorTrace (C z)
  have cm : Continuous (posteriorMean prior u) :=
    (contDiff_posteriorMean_joint prior).continuous.comp (continuous_const.prodMk continuous_id)
  have cC := contDiff_spatial_covariance prior h₂ u
  have cH : ContDiff ℝ 1 H := operatorTrace.contDiff.comp (cC.of_le (by simp))
  let size z := 1+‖e‖+‖r z‖+‖C z e‖+‖H z‖+‖fderiv ℝ H z e‖
  have cs : Continuous size := by
    have cr : Continuous r := continuous_id.sub cm
    have cc : Continuous (fun z ↦ C z e) := cC.continuous.clm_apply continuous_const
    have cd := (cH.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := e))
    exact ((((continuous_const.add cr.norm).add cc.norm).add cH.continuous.norm).add cd.norm)
  obtain ⟨B₀,hB₀⟩ := hs.exists_bound_of_continuousOn cs.continuousOn
  let B := max 1 B₀
  have hB : 1 ≤ B := le_max_left ..
  have bp : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨D,hD,hg⟩ := polynomial_gaussian_bound (c := 1/2) (by norm_num) 4
  refine ⟨20*B^5*D,by positivity,?_⟩
  intro z hz x
  let R := z-exp u • x
  let t := 1+‖R‖
  let U := posteriorFluctuation prior u z x
  let ζ := posteriorTimeScore prior u z x
  let k := quadraticWeight (exp u) z x
  have bs := (le_abs_self (size z)).trans ((hB₀ z hz).trans (le_max_right 1 B₀))
  dsimp only [size] at bs
  have he : ‖e‖ ≤ B := by linarith [norm_nonneg (r z),norm_nonneg (C z e),norm_nonneg (H z),norm_nonneg (fderiv ℝ H z e)]
  have hr : ‖r z‖ ≤ B := by linarith [norm_nonneg e,norm_nonneg (C z e),norm_nonneg (H z),norm_nonneg (fderiv ℝ H z e)]
  have hc : ‖C z e‖ ≤ B := by linarith [norm_nonneg e,norm_nonneg (r z),norm_nonneg (H z),norm_nonneg (fderiv ℝ H z e)]
  have hh : ‖H z‖ ≤ B := by linarith [norm_nonneg e,norm_nonneg (r z),norm_nonneg (C z e),norm_nonneg (fderiv ℝ H z e)]
  have hd : ‖fderiv ℝ H z e‖ ≤ B := by linarith [norm_nonneg e,norm_nonneg (r z),norm_nonneg (C z e),norm_nonneg (H z)]
  rw [Real.norm_eq_abs] at hh hd
  have t1 : 1 ≤ t := by dsimp [t]; linarith [norm_nonneg R]
  have tp := zero_le_one.trans t1
  have ueq : U = r z-R := by dsimp [U,posteriorFluctuation,r,R]; abel
  have hU : ‖U‖ ≤ B*t := by
    rw [ueq]; apply (norm_sub_le ..).trans
    dsimp [t]; nlinarith only [hr,mul_le_mul_of_nonneg_right hB (norm_nonneg R)]
  have promote (a b : ℕ) (hab : a ≤ b) : t^a ≤ t^b := pow_le_pow_right₀ t1 hab
  have bpw (a b : ℕ) (hab : a ≤ b) : B^a ≤ B^b := pow_le_pow_right₀ hB hab
  have hzeta : |ζ| ≤ 3*B^2*t^2 := by
    change |⟪r z,U⟫_ℝ-(‖U‖^2-H z)| ≤ _
    apply (abs_sub ..).trans
    have ih := (abs_real_inner_le_norm (r z) U).trans
      (mul_le_mul hr hU (norm_nonneg _) bp)
    have u2 := pow_le_pow_left₀ (norm_nonneg U) hU 2
    have a2 : B^2*t ≤ B^2*t^2 := by gcongr; exact le_self_pow₀ t1 (by norm_num)
    have b2 : B ≤ B^2*t^2 := (le_self_pow₀ hB (by norm_num)).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ t1))
    nlinarith only [ih,abs_sub (‖U‖^2) (H z),abs_of_nonneg (sq_nonneg ‖U‖),hh,u2,a2,b2]
  have eu := (abs_real_inner_le_norm e U).trans (mul_le_mul he hU (norm_nonneg _) bp)
  have cu := (abs_real_inner_le_norm (C z e) U).trans (mul_le_mul hc hU (norm_nonneg _) bp)
  have rc := (abs_real_inner_le_norm (r z) (C z e)).trans (mul_le_mul hr hc (norm_nonneg _) bp)
  have ec := (abs_real_inner_le_norm e (C z e)).trans (mul_le_mul he hc (norm_nonneg _) bp)
  have re : |⟪r z-U,e⟫_ℝ| ≤ t*B := by
    rw [ueq,sub_sub_cancel]
    exact (abs_real_inner_le_norm R e).trans (mul_le_mul (by dsimp [t]; linarith) he (norm_nonneg _) tp)
  have hk : 0 ≤ k := (quadraticWeight_pos ..).le
  have gauss : t^4*k ≤ D := by
    simpa only [t,k,R,quadraticWeight,neg_div,one_div] using (show (1+‖R‖)^4*exp (-‖R‖^2/2) ≤ D from by
      convert hg ‖R‖ (norm_nonneg R) using 3; ring)
  have key (p : ℝ) (hp : |p| ≤ 20*B^5*t^4) : |k*p| ≤ 20*B^5*D := by
    rw [abs_mul,abs_of_nonneg hk]
    nlinarith only [mul_le_mul_of_nonneg_left hp hk,mul_le_mul_of_nonneg_left gauss (by positivity : 0 ≤ 20*B^5)]
  have b4 : B^4*t^2 ≤ B^5*t^4 := mul_le_mul (bpw 4 5 (by decide))
    (promote 2 4 (by decide)) (by positivity) (by positivity)
  have b43 : B^4*t^3 ≤ B^5*t^4 := mul_le_mul (bpw 4 5 (by decide))
    (promote 3 4 (by decide)) (by positivity) (by positivity)
  constructor
  · change |k*⟪e,U⟫_ℝ*ζ| ≤ _
    rw [mul_assoc]; apply key; rw [abs_mul]
    nlinarith only [mul_le_mul eu hzeta (abs_nonneg _) (by positivity),b43,
      mul_nonneg (pow_nonneg bp 5) (pow_nonneg tp 4)]
  · rw [latentSteinFlux_derivative prior h₂ u z e x]
    apply key
    let inside := ⟪e,U⟫_ℝ+⟪C z e,U⟫_ℝ-⟪r z,C z e⟫_ℝ+fderiv ℝ H z e
    have st : B^2 ≤ B^2*t := le_mul_of_one_le_right (sq_nonneg _) t1
    have st' : B ≤ B^2*t := (by simpa using bpw 1 2 (by decide) : B ≤ B^2).trans st
    have hinside : |inside| ≤ 4*B^2*t := by
      dsimp [inside]
      calc
        _ ≤ ((|⟪e,U⟫_ℝ|+|⟪C z e,U⟫_ℝ|)+|⟪r z,C z e⟫_ℝ|)+|fderiv ℝ H z e| := by
          grw [abs_add_le,abs_sub,abs_add_le]
        _ ≤ _ := by nlinarith only [eu,cu,rc,hd,st,st']
    change |(-⟪r z-U,e⟫_ℝ*⟪e,U⟫_ℝ*ζ-⟪e,C z e⟫_ℝ*ζ)+⟪e,U⟫_ℝ*inside| ≤ _
    grw [abs_add_le,abs_sub,abs_mul,abs_mul,abs_neg,abs_mul,abs_mul]
    nlinarith only [mul_le_mul (mul_le_mul re eu (abs_nonneg _) (by positivity))
      hzeta (abs_nonneg _) (by positivity),
      mul_le_mul ec hzeta (abs_nonneg _) (by positivity),
      mul_le_mul eu hinside (abs_nonneg _) (by positivity),b4,
      mul_nonneg (pow_nonneg bp 5) (pow_nonneg tp 4)]

end SqrtDiffusion.November
