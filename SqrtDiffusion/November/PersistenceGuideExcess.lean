import SqrtDiffusion.November.PersistenceFlowMeasureExcess
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Compare actual posterior means and Frobenius covariances at two
space-time points from positive excess mass and its unscaled second moment. -/
theorem persistence_endpoint_from_excess (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    (s v : ℝ) (z y : E) (ξ : Measure E) [IsFiniteMeasure ξ] {c t L : ℝ} (hc : 1≤c) (ht : 0<t)
    (low : sqrt (covarianceEnergy π₀ s z)≤L) (ex : MemLp (posteriorFluctuation π₀ s z) 2 ξ)
    (dom : posterior π₀ (s+v) y≤ENNReal.ofReal c • posterior π₀ s z+ξ) :
    let U := posteriorFluctuation π₀ s z
    let m2 := ∫ x,‖U x‖^2 ∂ξ
    let B := c*L+2*m2+(c-1+2*ξ.real univ)*t^2
    ‖posteriorMean π₀ (s+v) y-exp v • posteriorMean π₀ s z‖≤exp v*(B/(2*t)) ∧
      sqrt (covarianceEnergy π₀ (s+v) y)≤exp v^2*(c*L+m2) := by
  intro U m2 B
  let μ := posterior π₀ s z
  let ν := posterior π₀ (s+v) y
  let W := posteriorFluctuation π₀ (s+v) y
  let a := posteriorMean π₀ (s+v) y-exp v • posteriorMean π₀ s z
  have cn : 0≤c := zero_le_one.trans hc
  have m0 : 0≤m2 := integral_nonneg fun _ => sq_nonneg _
  have lx : 0≤L := (sqrt_nonneg _).trans low
  have iu : Integrable U ν := (((memLp_posterior π₀ (s+v) y hπ).const_smul (exp s)).integrable (by norm_num)).sub (integrable_const _)
  have mean : a=exp v • (∫ x,U x ∂ν) := by
    dsimp only [a];rw [posteriorMean_eq_integral]
    have iY : Integrable (fun x : E => exp s • x) ν := ((memLp_posterior π₀ (s+v) y hπ).const_smul (exp s)).integrable (by norm_num)
    change (∫ x,exp (s+v) • x ∂ν)-_=exp v • ∫ x,exp s • x-posteriorMean π₀ s z ∂ν
    rw [integral_sub iY (integrable_const _),integral_const,probReal_univ,one_smul,smul_sub,←integral_smul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only [];rw [exp_add,smul_smul,mul_comm])
  constructor
  · change ‖a‖≤_
    rw [mean,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have b0 : 0≤B := by dsimp only [B];exact add_nonneg (add_nonneg (mul_nonneg cn lx) (by positivity)) (mul_nonneg (add_nonneg (sub_nonneg.mpr hc) (by positivity)) (sq_nonneg _))
    apply persistence_real_norm_from_units _ (div_nonneg b0 (by positivity))
    intro e he
    let A := fun x => ⟪e,U x⟫_ℝ
    have am : MemLp A 2 μ := (memLp_posteriorFluctuation π₀ s z 2).const_inner e
    have ax : MemLp A 2 ξ := ex.const_inner e
    have center : ∫ x,A x ∂μ=0 := by
      dsimp only [A];rw [integral_inner (𝕜:=ℝ) ((memLp_posteriorFluctuation π₀ s z 2).integrable (by norm_num)),integral_posteriorFluctuation,inner_zero_right]
    have dd := persistence_mean_from_excess μ ν ξ cn dom A am ax center t ht.le
    have va : (∫ x,(A x)^2 ∂μ)=⟪posteriorCovariance π₀ s z e,e⟫_ℝ := by
      rw [posteriorCovariance_inner_eq_integral π₀ s z hπ];simp only [A,U,μ,posteriorFluctuation,pow_two]
    have op := transport_opNorm_le (posteriorCovariance π₀ s z) lx (by rw [transportHS_covariance];exact (sqrt_le_iff.mp low).2)
    have cov : ⟪posteriorCovariance π₀ s z e,e⟫_ℝ≤L := by
      apply (real_inner_le_norm _ _).trans
      simpa [he] using ((posteriorCovariance π₀ s z).le_opNorm e).trans (mul_le_mul_of_nonneg_right op (norm_nonneg e))
    have err : (∫ x,(A x)^2 ∂ξ)≤m2 := by
      apply integral_mono ax.integrable_sq ex.norm.integrable_sq;intro x
      change (A x)^2≤‖U x‖^2
      rw [←sq_abs];apply pow_le_pow_left₀ (abs_nonneg _)
      simpa only [he,one_mul] using abs_real_inner_le_norm e (U x)
    rw [←integral_inner (𝕜:=ℝ) iu]
    apply (le_div_iff₀ (by positivity : 0<2*t)).mpr
    dsimp only [B];linarith only [dd,mul_le_mul_of_nonneg_left (va.trans_le cov) cn,err]
  · have iξ : Integrable (fun x => persistenceOuter (U x)) ξ :=
      ex.norm.integrable_sq.mono' (persistence_outer_measurable.aemeasurable.comp_aemeasurable ex.aemeasurable |>.aestronglyMeasurable)
        (ae_of_all _ fun x => (persistence_outer_norm (U x)).le)
    obtain ⟨iμ,raw0⟩ := persistence_posterior_outer_norm π₀ hπ s z
    have raw := persistence_tensor_from_excess μ ν ξ cn dom U iμ iξ
    have bound : ‖∫ x,persistenceOuter (U x) ∂ν‖≤c*L+m2 := raw.trans (add_le_add (mul_le_mul_of_nonneg_left (raw0.trans_le low) cn) le_rfl)
    have recenter := persistence_covariance_recenter ν W (memLp_posteriorFluctuation π₀ (s+v) y 2) (integral_posteriorFluctuation π₀ (s+v) y) a
    have atx x : W x+a=exp v • U x := by
      dsimp only [W,U,a,posteriorFluctuation];rw [exp_add,smul_sub,smul_smul,mul_comm];abel
    rw [←(persistence_posterior_outer_norm π₀ hπ (s+v) y).2]
    apply recenter.trans
    simp_rw [atx,persistence_outer_smul];rw [integral_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left bound (sq_nonneg _)
end SqrtDiffusion.November
