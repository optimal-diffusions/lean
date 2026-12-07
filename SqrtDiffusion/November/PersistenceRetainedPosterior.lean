import SqrtDiffusion.November.PersistenceComplexPhase
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The real and imaginary parts of the actual moving likelihood are
conditionally integrable, and every signed part is centered. -/
theorem persistence_projected_likelihood_center (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (s : ℝ) (z : E) (t : ℂ) (d : E×E) (σ : ℝ) :
    let f := fun x => transportSign σ (startPicardExponent π₀ s z t d x)
    Integrable f (posterior π₀ s z) ∧ (∫ x,f x ∂posterior π₀ s z)=0 := by
  intro f
  let ν := posterior π₀ s z
  let U := posteriorFluctuation π₀ s z
  let b := transportSignedField t σ d
  let a := transportSign σ (Complex.exp t-1)
  let c := -transportSign σ ((Complex.exp t-1)^2)/2
  let G := startCornerSigned π₀ s a c z
  obtain ⟨ig,eg⟩ := transport_frozen_center π₀ s a c z
  have iU : Integrable U ν := (memLp_posteriorFluctuation π₀ s z 2).integrable (by norm_num)
  have it : Integrable (fun x => ⟪b,U x⟫_ℝ) ν := iU.const_inner b
  have eq : f=fun x => G x+⟪b,U x⟫_ℝ := by
    funext x
    rw [real_inner_comm];exact transport_moving_exponent π₀ s z x t σ d
  rw [eq]
  refine ⟨ig.add it,?_⟩
  rw [integral_add (show Integrable G ν from ig) it,integral_inner iU,eg]
  simp [U,ν,integral_posteriorFluctuation]

/-- Quantitative numerator bound at the actual finite-iterate potential.
The only retention premise is the point's own likelihood sublevel;
integrability follows independently from P1 and the displacement size. -/
theorem persistence_retained_posterior_l2 (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {s K V p ℓ : ℝ} {z : E} (p1 : z∈startP1 π₀ s K) (hp : 2≤p)
    (t : ℂ) (d : E×E) (ht : ‖t‖≤1/2) (size : ‖d.1‖+‖d.2‖≤V*‖t‖)
    (prec : 8*p*‖t‖≤1/32) (retained : startPicardPotential π₀ s p z t d≤ℓ) :
    let f := fun x => Complex.exp (startPicardExponent π₀ s z t d x)-1
    MemLp f 2 (posterior π₀ s z) ∧ (∫ x,‖f x‖^2 ∂posterior π₀ s z)≤2*(exp (2*ℓ/p)-1)+4*(ℓ/p) := by
  intro f
  let ν := posterior π₀ s z
  let B := startPicardExponent π₀ s z t d
  let X := fun x => (B x).re
  let Y := fun x => (B x).im
  let F := fun x => exp (p*(X x+|Y x|))
  have p0 : 0≤p := by linarith
  have mU : Measurable (posteriorFluctuation π₀ s z) := by
    convert (measurable_posteriorFluctuation π₀).comp (show Measurable (fun x : E => ((s,z),x)) by fun_prop) using 1
    rfl
  have mB : Measurable B := by
    change Measurable (fun x : E => startPicardExponent π₀ s z t d x)
    dsimp only [startPicardExponent]
    fun_prop (disch := assumption)
  obtain ⟨iX,center⟩ := persistence_projected_likelihood_center π₀ s z t d 0
  simp only [transportSign,zero_mul,add_zero] at iX center
  have ip := (persistence_projected_likelihood_center π₀ s z t d 1).1
  simp only [transportSign,one_mul] at ip
  have iY : Integrable Y ν := (ip.sub iX).congr (ae_of_all _ (fun x => by dsimp only [Pi.sub_apply,Y,B];ring))
  let C := operatorTrace (posteriorCovariance π₀ s z)
  have iF : Integrable F ν := by
    apply (persistence_theta_envelope_integral (c:=C+V^2) π₀ p1 (w:=8*p*‖t‖) ⟨by positivity,prec⟩).1.mono'
      (by dsimp only [F,X,Y];fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le]
    apply exp_le_exp.mpr
    dsimp only [X,Y,B,C]
    nlinarith only [mul_le_mul_of_nonneg_left (transport_complex_envelope π₀ s z x t d ht size) p0]
  have cap : (∫ x,F x ∂ν)≤exp ℓ := by
    by_cases pos : 0<∫ x,F x ∂ν
    · exact (log_le_iff_le_exp pos).mp retained
    · exact (le_of_not_gt pos).trans (exp_pos _).le
  obtain ⟨ii,ei⟩ := persistence_complex_weight_l2 ν B mB iX iY center hp iF cap
  exact ⟨(memLp_two_iff_integrable_sq_norm (show AEStronglyMeasurable f ν by
    change AEStronglyMeasurable (fun x => Complex.exp (B x)-1) ν;fun_prop)).2 ii,ei⟩

/-- At any retained physical point the complex normalizer stays uniformly
away from zero. The conclusion includes the exact conditional law. -/
theorem persistence_retained_denominator (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {s K V p ℓ : ℝ} {z : E} (p1 : z∈startP1 π₀ s K) (hp : 2≤p)
    (t : ℂ) (d : E×E) (ht : ‖t‖≤1/2) (size : ‖d.1‖+‖d.2‖≤V*‖t‖)
    (prec : 8*p*‖t‖≤1/32) (retained : startPicardPotential π₀ s p z t d≤ℓ)
    (amp : 2*(exp (2*ℓ/p)-1)+4*(ℓ/p)≤1/16) :
    3/4≤‖∫ x,Complex.exp (startPicardExponent π₀ s z t d x) ∂posterior π₀ s z‖ := by
  let ν := posterior π₀ s z
  let f := fun x => Complex.exp (startPicardExponent π₀ s z t d x)-1
  obtain ⟨lp,ef⟩ := persistence_retained_posterior_l2 π₀ p1 hp t d ht size prec retained
  have i : Integrable f ν := lp.integrable (by norm_num)
  have i2 : Integrable (fun x => ‖f x‖^2) ν := lp.norm.integrable_sq
  have bd : (∫ x,‖f x‖ ∂ν)≤1/4 := by
    have cmp := integral_mono i.norm (show Integrable (fun x => 2*‖f x‖^2+1/8) ν from (i2.const_mul _).add (integrable_const _))
      (fun x => show ‖f x‖≤2*‖f x‖^2+1/8 by nlinarith only [sq_nonneg (‖f x‖-1/4)])
    rw [integral_add (i2.const_mul 2) (integrable_const (1/8:ℝ)),integral_const_mul,integral_const,
      probReal_univ,one_smul] at cmp
    change (∫ x,‖f x‖^2 ∂ν)≤_ at ef
    linarith only [cmp,ef,amp]
  have m := (norm_integral_le_integral_norm (μ:=ν) f).trans bd
  have eq : (fun x => Complex.exp (startPicardExponent π₀ s z t d x))=fun x => 1+f x := by
    funext x;dsimp only [f];ring
  rw [eq,integral_add (integrable_const (1:ℂ)) i,integral_const,probReal_univ,one_smul]
  have tr := norm_sub_le ((1:ℂ)+∫ x,f x ∂ν) (∫ x,f x ∂ν)
  rw [add_sub_cancel_right,norm_one] at tr
  linarith only [tr,m]
end SqrtDiffusion.November
