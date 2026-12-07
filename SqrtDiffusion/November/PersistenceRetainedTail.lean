import SqrtDiffusion.November.PersistenceRetainedVelocity
open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem persistence_start_fourth (π₀ : Measure E) [IsProbabilityMeasure π₀] {s K : ℝ} {z : E}
    (hK : 1≤K) (good : z∈startP1 π₀ s K) :
    let U := posteriorFluctuation π₀ s z
    (∫ x,‖U x‖^4 ∂posterior π₀ s z)≤(128*K)^2 := by
  intro U
  let w := 1/(32*K)
  let ν := posterior π₀ s z
  have kp : 0<K := by linarith
  have hw : w∈Icc 0 (1/32:ℝ) := ⟨by dsimp [w];positivity,
    (div_le_iff₀ (show 0<32*K by positivity)).mpr (by linarith only [hK])⟩
  have i := (startP1_nominal_moment π₀ good hw.2).1
  have bd := transport_start_exp π₀ good hw
  have we : 32*w*K=1 := by dsimp [w];field_simp
  rw [we] at bd
  have point x : ‖U x‖^4≤(2*(32*K)^2)*exp (w*‖U x‖^2) := by
    have h := Real.pow_div_factorial_le_exp (w*‖U x‖^2) (mul_nonneg hw.1 (sq_nonneg ‖U x‖)) 2
    norm_num at h
    apply le_trans _ (mul_le_mul_of_nonneg_left h (show 0≤2*(32*K)^2 by positivity))
    dsimp only [w];apply le_of_eq;field_simp
  have cmp := integral_mono_of_nonneg (μ:=ν) (ae_of_all _ fun x => by positivity : 0≤ᵐ[ν] (fun x => ‖U x‖^4))
    (i.const_mul (2*(32*K)^2)) (ae_of_all _ point)
  rw [integral_const_mul] at cmp
  have sm : (∫ x,exp (w*‖U x‖^2) ∂ν)≤3 := bd.trans exp_one_lt_three.le
  nlinarith only [cmp,mul_le_mul_of_nonneg_left sm (show 0≤2*(32*K)^2 by positivity),sq_nonneg K]

/-- Absolute posterior tail contribution to the raw second-moment
matrix. This suffices to bound its Frobenius norm by the same constant. -/
theorem persistence_retained_tail_trace (π₀ : Measure E) [IsProbabilityMeasure π₀] {s K V p ℓ : ℝ}
    {z : E} (good : z∈startP1 π₀ s K) (hK : 1≤K) (hp : 2≤p)
    (t : ℂ) (d : E×E) (ht : ‖t‖≤1/2) (size : ‖d.1‖+‖d.2‖≤V*‖t‖) (prec : 8*p*‖t‖≤1/32)
    (retained : startPicardPotential π₀ s p z t d≤ℓ) (tail : (128*K)^2*exp (ℓ+2-p)≤1) :
    let B := startPicardExponent π₀ s z t d
    let weight := {x | 1≤(B x).re}.indicator (fun x => exp (B x).re)
    let U := posteriorFluctuation π₀ s z
    let ν := posterior π₀ s z
    Integrable (fun x => weight x*‖U x‖^2) ν ∧ (∫ x,weight x*‖U x‖^2 ∂ν)≤1 := by
  classical
  intro B weight U ν
  let F := fun x => exp (p*((B x).re+|(B x).im|))
  let M := 128*K
  have kp : 0<K := by linarith
  have mp : 0<M := mul_pos (by norm_num) kp
  have p0 : 0≤p := by linarith
  have mU : Measurable U := by
    convert (measurable_posteriorFluctuation π₀).comp (show Measurable (fun x : E => ((s,z),x)) by fun_prop) using 1
    rfl
  have mB : Measurable B := by
    change Measurable (fun x : E => startPicardExponent π₀ s z t d x)
    dsimp only [startPicardExponent]
    have uf : Measurable (posteriorFluctuation π₀ s z) := mU
    fun_prop (disch := assumption)
  have mW : Measurable weight := (continuous_exp.measurable.comp (Complex.measurable_re.comp mB)).indicator
    (measurableSet_le measurable_const (Complex.measurable_re.comp mB))
  have w0 x : 0≤weight x := indicator_nonneg (fun _ _ => (exp_pos _).le) _
  let C := operatorTrace (posteriorCovariance π₀ s z)
  have iF : Integrable F ν := by
    apply (persistence_theta_envelope_integral (c:=C+V^2) π₀ good (w:=8*p*‖t‖) ⟨by positivity,prec⟩).1.mono' (by dsimp [F];fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le]
    apply exp_le_exp.mpr
    dsimp only [B,C]
    nlinarith only [mul_le_mul_of_nonneg_left (transport_complex_envelope π₀ s z x t d ht size) p0]
  have cap : (∫ x,F x ∂ν)≤exp ℓ := by
    by_cases pos : 0<∫ x,F x ∂ν
    · exact (log_le_iff_le_exp pos).mp retained
    · exact (le_of_not_gt pos).trans (exp_pos _).le
  have w2 x : weight x^2≤exp (2-p)*F x := by
    by_cases hi : 1≤(B x).re
    · rw [show weight x=exp (B x).re from indicator_of_mem hi _]
      dsimp only [F];rw [←exp_add,←exp_nat_mul];apply exp_le_exp.mpr
      push_cast
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hi),mul_nonneg p0 (abs_nonneg (B x).im)]
    · rw [show weight x=0 from indicator_of_notMem hi _];simp only [zero_pow (by decide : 2≠0)];exact mul_nonneg (exp_pos _).le (exp_pos _).le
  have iw : Integrable (fun x => weight x^2) ν := (iF.const_mul (exp (2-p))).mono' (by fun_prop) (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)];exact w2 x)
  have ew : (∫ x,weight x^2 ∂ν)≤exp (ℓ+2-p) := by
    apply (integral_mono iw (iF.const_mul _) w2).trans
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left cap (exp_pos _).le).trans_eq (by rw [←exp_add];congr 1;ring)
  have iq : Integrable (fun x => ‖U x‖^4) ν := by
    have lp := memLp_posteriorFluctuation π₀ s z 4
    exact lp.integrable_norm_pow (by norm_num)
  let G := fun x => (1/2:ℝ)*(M^2*(weight x)^2+(1/M^2)*‖U x‖^4)
  have iG : Integrable G ν := ((iw.const_mul _).add (iq.const_mul _)).const_mul _
  have point x : weight x*‖U x‖^2≤G x := by
    dsimp only [G]
    field_simp [mp.ne']
    nlinarith only [sq_nonneg (M^2*weight x-‖U x‖^2)]
  have ii : Integrable (fun x => weight x*‖U x‖^2) ν := iG.mono' (by fun_prop) (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (w0 x) (sq_nonneg _))];exact point x)
  refine ⟨ii,(integral_mono ii iG point).trans ?_⟩
  dsimp only [G]
  rw [integral_const_mul,integral_add (iw.const_mul _) (iq.const_mul _),integral_const_mul,integral_const_mul]
  have e1 : M^2*(∫ x,weight x^2 ∂ν)≤1 := (mul_le_mul_of_nonneg_left ew (sq_nonneg _)).trans tail
  have e2 := persistence_start_fourth π₀ hK good
  have frac : (1/M^2)*(∫ x,‖U x‖^4 ∂ν)≤1 := by rw [one_div,←div_eq_inv_mul];exact (div_le_one (sq_pos_of_pos mp)).mpr e2
  linarith only [e1,frac]
end SqrtDiffusion.November
