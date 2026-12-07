import SqrtDiffusion.November.PersistenceExitCharge
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem bad_theta_sq (t K : ℝ) (ht : 0≤t) :
    t^2≤8192*(exp (K/2)+exp (-(K/2))*exp (t/32)) := by
  have b := Real.pow_div_factorial_le_exp (t/64) (by positivity) 2
  norm_num at b
  have e : exp (t/64)≤exp (K/2)+exp (-(K/2))*exp (t/32) := by
    by_cases h : t/64≤K/2
    · exact (exp_le_exp.mpr h).trans (le_add_of_nonneg_right (by positivity))
    · rw [←exp_add]
      exact (exp_le_exp.mpr (by linarith only [le_of_not_ge h] : t/64≤ -(K/2)+t/32)).trans
        (le_add_of_nonneg_left (exp_pos _).le)
  nlinarith only [b,e]

/-- Instantaneous weighted positive-score charge on the complement of P1;
it requires no covariance restriction and is paid under the actual channel output. -/
theorem persistence_flow_excess_off_p1 (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {s δ K V cut : ℝ} (hδ : 0<δ) (hs : s≤ -log δ/2) (hK : 0≤K) (hc : 0≤cut) :
    let W := fun z x => 1+V^2+‖posteriorFluctuation π₀ s z x‖^2
    let F := persistenceFlowScore π₀ s
    (∫⁻ z in (startP1 π₀ s K)ᶜ,(∫⁻ x,ENNReal.ofReal (W z x*max (F z x-cut) 0) ∂posterior π₀ s z) ∂outputLaw π₀ s)
      ≤ ENNReal.ofReal (((1+V^2)^2+40960)*exp (-(K/2)))*
          ENNReal.ofReal (exp (16*intrinsicDimension (Fintype.card ι) δ π₀.support)) := by
  intro W F
  let q := outputLaw π₀ s
  let M := posteriorThetaExponentialMoment π₀ s
  let b := ((1+V^2)^2+40960)*exp (-(K/2))
  have b0 : 0≤b := by dsimp [b];positivity
  have row z (hz : z∈(startP1 π₀ s K)ᶜ) :
      (∫⁻ x,ENNReal.ofReal (W z x*max (F z x-cut) 0) ∂posterior π₀ s z)≤ENNReal.ofReal b*ENNReal.ofReal (M z) := by
    let ν := posterior π₀ s z
    let Θ := posteriorTheta π₀ s z
    let C := operatorTrace (posteriorCovariance π₀ s z)
    let A := 1+V^2
    let c := exp (-(K/2))
    let Y := fun x => exp ((1/32:ℝ)*Θ x)
    have bad : exp K<M z := lt_of_not_ge hz
    have mp : 0<M z := (exp_pos _).trans bad
    have lm : K≤log (M z) := by rw [←log_exp K];exact log_le_log (exp_pos _) bad.le
    have P : z∈startP1 π₀ s (log (M z)) := by change M z≤_;rw [exp_log mp]
    have cb : C≤32*log (M z) := transport_start_trace π₀ P
    have c0 : 0≤C := trace_posteriorCovariance_nonneg π₀ s z
    have scale : exp (K/2)≤c*M z := by
      calc
        _ = c*exp K := by dsimp only [c];rw [←exp_add];congr 1;ring
        _ ≤ _ := mul_le_mul_of_nonneg_left bad.le (exp_pos _).le
    have one : 1≤c*M z := (one_le_exp (by linarith only [hK] : 0≤K/2)).trans scale
    have csq : C^2≤8192*(c*M z) := by
      have t := Real.pow_div_factorial_le_exp (log (M z)/2) (by linarith only [hK,lm]) 2
      norm_num at t
      have e : exp (log (M z)/2)≤c*M z := by
        conv_rhs => rw [←exp_log mp]
        dsimp only [c];rw [←exp_add];apply exp_le_exp.mpr;linarith only [lm]
      nlinarith only [t,e,pow_le_pow_left₀ c0 cb 2]
    let G := fun x => A^2+C^2+16384*exp (K/2)+(16384*c)*Y x
    have iy : Integrable Y ν := integrable_posterior_theta_exp π₀ s z
    have iG : Integrable G ν := (integrable_const _).add (iy.const_mul _)
    have pos x : 0≤G x := by dsimp [G,Y,c];positivity
    have bd x : W z x*max (F z x-cut) 0≤G x := by
      let U := posteriorFluctuation π₀ s z x
      have th := posteriorTheta_nonneg π₀ s z x
      have un : ‖U‖^2≤Θ x := le_add_of_nonneg_right (abs_nonneg _)
      have sc : F z x≤Θ x+C := by
        have eq : z-exp s • x=(z-posteriorMean π₀ s z)-U := by dsimp [U,posteriorFluctuation];abel
        change ⟪z-exp s • x,U⟫_ℝ+C≤(‖U‖^2+|⟪z-posteriorMean π₀ s z,U⟫_ℝ|)+C
        rw [eq,inner_sub_left,real_inner_self_eq_norm_sq]
        linarith only [le_abs_self ⟪z-posteriorMean π₀ s z,U⟫_ℝ,sq_nonneg ‖U‖]
      have sb : max (F z x-cut) 0≤Θ x+C := max_le (by linarith only [sc,hc]) (add_nonneg th c0)
      have wb : W z x≤A+Θ x := add_le_add le_rfl un
      have point := mul_le_mul wb sb (le_max_right _ _) (add_nonneg (show 0≤A by dsimp [A];positivity) th)
      have tail := bad_theta_sq (Θ x) K th
      dsimp only [G,c,Y];rw [show (1/32:ℝ)*Θ x=Θ x/32 by ring]
      nlinarith only [point,tail,sq_nonneg (A-Θ x),sq_nonneg (Θ x-C),sq_nonneg (A+Θ x-(Θ x+C))]
    apply (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (bd x))).trans
    rw [←ofReal_integral_eq_lintegral_ofReal iG (ae_of_all _ pos),←ENNReal.ofReal_mul b0]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [G]
    rw [integral_add (integrable_const _) (iy.const_mul _),integral_const_mul (16384*c) Y]
    simp only [integral_const,probReal_univ,one_smul]
    change A^2+C^2+16384*exp (K/2)+16384*c*M z≤b*M z
    change A^2+C^2+16384*exp (K/2)+16384*c*M z≤((A^2+40960)*c)*M z
    nlinarith only [csq,scale,mul_le_mul_of_nonneg_left one (sq_nonneg A)]
  have I := integrable_posteriorThetaExponentialMoment π₀ s
  apply (setLIntegral_mono' (measurableSet_startP1 π₀ s K).compl row).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_right
  apply (setLIntegral_le_lintegral _ _).trans
  rw [←ofReal_integral_eq_lintegral_ofReal I (ae_of_all _ (posteriorThetaExponentialMoment_nonneg π₀ s))]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_posteriorThetaExponentialMoment]
  exact joint_theta_exp_le_intrinsic π₀ hδ hs
end SqrtDiffusion.November
