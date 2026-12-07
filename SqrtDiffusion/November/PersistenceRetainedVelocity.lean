import SqrtDiffusion.November.PersistenceRetainedPosterior
open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem persistence_amplification_l2 {ℓ p : ℝ} (r : ℓ/p∈Icc 0 (1/256:ℝ)) :
    2*(exp (2*ℓ/p)-1)+4*(ℓ/p)≤12*(ℓ/p) ∧ 12*(ℓ/p)≤1/16 := by
  let a := 2*ℓ/p
  have eq : a=2*(ℓ/p) := by dsimp only [a];ring
  have h0 : 0≤a := by rw [eq];linarith only [r.1]
  have h1 : a≤1 := by rw [eq];linarith only [r.2]
  have cv := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (1:ℝ)) (sub_nonneg.mpr h1) h0 (show 1-a+a=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at cv
  change 2*(exp a-1)+4*(ℓ/p)≤12*(ℓ/p) ∧ _
  constructor
  · linarith only [cv,mul_le_mul_of_nonneg_left exp_one_lt_three.le h0,eq]
  · linarith only [r.2]

/-- Scalar Cauchy–Schwarz in the physical centered posterior direction.
The result uses starting covariance in that direction, independently of
the observation dimension. -/
theorem persistence_centered_direction (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    (s : ℝ) (z v : E) (f : E→ℂ) (hf : MemLp f 2 (posterior π₀ s z)) :
    let U := posteriorFluctuation π₀ s z
    let ν := posterior π₀ s z
    ‖∫ x,f x*(⟪v,U x⟫_ℝ:ℂ) ∂ν‖ ≤ sqrt (∫ x,‖f x‖^2 ∂ν)*sqrt ⟪posteriorCovariance π₀ s z v,v⟫_ℝ := by
  intro U ν
  let X := fun x => ⟪v,U x⟫_ℝ
  have hx : MemLp X 2 ν := (memLp_posteriorFluctuation π₀ s z 2).const_inner v
  have p2 : (2:ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff];norm_num
  have hh := integral_mul_norm_le_Lp_mul_Lq (f:=fun x => ‖f x‖) (g:=X) p2
    (by simpa using hf.norm) (by simpa using hx)
  simp only [Real.norm_of_nonneg (norm_nonneg _),rpow_two,←sqrt_eq_rpow,Real.norm_eq_abs,sq_abs] at hh
  have cov : (∫ x,(X x)^2 ∂ν)=⟪posteriorCovariance π₀ s z v,v⟫_ℝ := by
    rw [posteriorCovariance_inner_eq_integral π₀ s z hπ];simp only [X,U,ν,posteriorFluctuation,pow_two]
  rw [cov] at hh
  apply (norm_integral_le_integral_norm _).trans
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,X] using hh

/-- Exact signed projection of the centered complex Picard velocity on a
real unit covector. The tilt and denominator are the actual posterior
integrals at the retained point. -/
theorem persistence_retained_velocity_projection (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    {s K V p ℓ L : ℝ} {z : E} (p1 : z∈startP1 π₀ s K) (hp : 2≤p)
    (t : ℂ) (d : E×E) (ht : ‖t‖≤1/2) (size : ‖d.1‖+‖d.2‖≤V*‖t‖) (prec : 8*p*‖t‖≤1/32)
    (retained : startPicardPotential π₀ s p z t d≤ℓ) (amp : ℓ/p∈Icc 0 (1/256:ℝ))
    (low : sqrt (covarianceEnergy π₀ s z)≤L) (v : E) (hv : ‖v‖=1) :
    let ν := posterior π₀ s z
    let f := fun x => Complex.exp (startPicardExponent π₀ s z t d x)
    let U := posteriorFluctuation π₀ s z
    ‖Complex.exp t*(∫ x,(f x-1)*(⟪v,U x⟫_ℝ:ℂ) ∂ν)/(∫ x,f x ∂ν)‖≤(8/3)*sqrt (12*(ℓ/p))*sqrt L := by
  intro ν f U
  obtain ⟨hp',hs⟩ := persistence_amplification_l2 amp
  obtain ⟨lp,ef⟩ := persistence_retained_posterior_l2 π₀ p1 hp t d ht size prec retained
  have den := persistence_retained_denominator π₀ p1 hp t d ht size prec retained (hp'.trans hs)
  have dir := persistence_centered_direction π₀ hπ s z v (fun x => f x-1) lp
  have hL : 0≤L := (sqrt_nonneg _).trans low
  have op := transport_opNorm_le (posteriorCovariance π₀ s z) hL (by
    rw [transportHS_covariance];exact (sqrt_le_iff.mp low).2)
  have cv : ⟪posteriorCovariance π₀ s z v,v⟫_ℝ≤L := by
    apply (real_inner_le_norm _ _).trans
    simpa [hv] using ((posteriorCovariance π₀ s z).le_opNorm v).trans (mul_le_mul_of_nonneg_right op (norm_nonneg v))
  have d' := dir.trans (mul_le_mul (sqrt_le_sqrt (ef.trans hp')) (sqrt_le_sqrt cv) (sqrt_nonneg _) (sqrt_nonneg _))
  have et : ‖Complex.exp t‖≤2 := by
    have q := norm_add_le (Complex.exp t-1) 1
    rw [sub_add_cancel,norm_one] at q
    linarith only [q,Complex.norm_exp_sub_one_le (show ‖t‖≤1 by linarith),ht]
  change 3/4≤‖∫ x,f x ∂ν‖ at den
  rw [norm_div,norm_mul,div_le_iff₀ (show 0<‖∫ x,f x ∂ν‖ by linarith only [den])]
  have a := mul_le_mul et d' (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
  nlinarith only [a,mul_le_mul_of_nonneg_left den (show 0≤(8/3:ℝ)*sqrt (12*(ℓ/p))*sqrt L by positivity)]
end SqrtDiffusion.November
