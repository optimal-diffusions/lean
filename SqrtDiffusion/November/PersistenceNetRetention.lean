import SqrtDiffusion.November.PersistencePicardDifference
open MeasureTheory Real Set SqrtDiffusion.Channel
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem persistence_theta_envelope_integral (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {s K w c : ℝ} {z : E} (good : z∈startP1 π₀ s K) (hw : w∈Icc 0 (1/32:ℝ)) :
    let f := fun x => exp (w*(posteriorTheta π₀ s z x+c))
    Integrable f (posterior π₀ s z) ∧ (∫ x,f x ∂posterior π₀ s z)≤exp (w*(32*K+c)) := by
  intro f
  let θ := posteriorTheta π₀ s z
  have m : Measurable θ := by
    convert (measurable_posteriorTheta_fixed π₀ s).comp (show Measurable (fun x : E => (z,x)) by fun_prop) using 1
    rfl
  have i : Integrable (fun x => exp (w*θ x)) (posterior π₀ s z) := by
    apply (integrable_posterior_theta_exp π₀ s z).mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw.2 (add_nonneg (sq_nonneg _) (abs_nonneg _)))
  have eq : f=fun x => exp (w*c)*exp (w*θ x) := by funext x;rw [←exp_add];dsimp only [f,θ];congr 1;ring
  rw [eq,integral_const_mul]
  refine ⟨i.const_mul _,(mul_le_mul_of_nonneg_left (transport_start_theta_exp π₀ good hw) (exp_pos _).le).trans_eq ?_⟩
  rw [←exp_add];congr 1;ring

/-- A single geometric mesh suffices without a separate time-modulus
theorem for the logarithm or derivatives of tilted posteriors. A retained
node is tested at twice the amplification exponent. -/
theorem persistence_picard_net_retention (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {s K p V b : ℝ} {z : E} (good : z∈startP1 π₀ s K) (hp : 0≤p)
    (hV : 0≤V) (hb : 1≤b) {t u : ℂ} (ht : ‖t‖≤1/8) (hu : ‖u‖≤1/8)
    (d f : E×E) (size : ‖f.1‖+‖f.2‖≤V*‖u‖)
    (dif : ‖d.1-f.1‖+‖d.2-f.2‖≤V*‖t-u‖)
    (prec : 16*p*‖u‖≤1/32) (mesh : 24*p*‖t-u‖≤1/32)
    (budget : 24*p*‖t-u‖*(64*K+V^2)≤1)
    (safe : startPicardPotential π₀ s (2*p) z u f≤b) :
    startPicardPotential π₀ s p z t d≤b := by
  let ν := posterior π₀ s z
  let B := fun x => startPicardExponent π₀ s z t d x
  let B' := fun x => startPicardExponent π₀ s z u f x
  let X := fun x => p*((B x).re+|(B x).im|)
  let Y := fun x => p*((B' x).re+|(B' x).im|)
  let θ := posteriorTheta π₀ s z
  let C := operatorTrace (posteriorCovariance π₀ s z)
  let w := 24*p*‖t-u‖
  let R := fun x => exp (w*(θ x+(C+V^2)))
  have wr : w∈Icc 0 (1/32:ℝ) := ⟨by dsimp [w];positivity,mesh⟩
  obtain ⟨iR,eR⟩ := persistence_theta_envelope_integral (c:=C+V^2) π₀ good wr
  have boundR : (∫ x,R x ∂ν)≤exp b := by
    apply eR.trans (exp_le_exp.mpr _)
    have hC : C≤32*K := transport_start_trace π₀ good
    have hw := mul_le_mul_of_nonneg_left hC wr.1
    change w*(64*K+V^2)≤1 at budget
    linarith only [hw,budget,hb]
  have mU : Measurable (posteriorFluctuation π₀ s z) := by
    convert (measurable_posteriorFluctuation π₀).comp (show Measurable (fun x : E => ((s,z),x)) by fun_prop) using 1
    rfl
  have mY : Measurable Y := by dsimp only [Y,B',startPicardExponent];fun_prop (disch := assumption)
  have iY : Integrable (fun x => exp (2*Y x)) ν := by
    apply (persistence_theta_envelope_integral (c:=C+V^2) π₀ good (w:=16*p*‖u‖) ⟨by positivity,prec⟩).1.mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (transport_complex_envelope π₀ s z x u f (by linarith) size) (show 0≤2*p by positivity)
    dsimp only [Y,B',θ,C]
    linarith only [h]
  have safe' : log (∫ x, exp (2*Y x) ∂ν)≤b := by
    simpa only [Y,B',ν,startPicardPotential,mul_assoc] using safe
  have bY : (∫ x,exp (2*Y x) ∂ν)≤exp b := by
    by_cases h : 0<∫ x,exp (2*Y x) ∂ν
    · simpa only [exp_log h] using exp_le_exp.mpr safe'
    · exact (le_of_not_gt h).trans (exp_pos _).le
  have constraint : ‖f.1‖+‖f.2‖≤V/2 := size.trans (by nlinarith only [mul_le_mul_of_nonneg_left hu hV,hV])
  have point x : exp (X x)≤(1/2:ℝ)*(exp (2*Y x)+R x) := by
    have var := mul_le_mul_of_nonneg_left (persistence_picard_exponent_difference π₀ s z x ht hu d f constraint dif) hp
    have h : X x≤(1/2:ℝ)*(2*Y x)+(1/2:ℝ)*(w*(θ x+(C+V^2))) := by
      dsimp only [X,Y,B,B',w,C,θ];linarith only [var]
    have cv := convexOn_exp.2 (mem_univ (2*Y x)) (mem_univ (w*(θ x+(C+V^2)))) (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)+1/2=1)
    apply (exp_le_exp.mpr h).trans
    simpa only [smul_eq_mul,mul_add,R] using cv
  have tx : (∫ x,exp (X x) ∂ν)≤exp b := by
    apply (integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le) ((iY.add iR).const_mul (1/2:ℝ)) (ae_of_all _ point)).trans
    rw [integral_const_mul]
    change (1/2:ℝ)*(∫ x,exp (2*Y x)+R x ∂ν)≤exp b
    rw [integral_add iY (show Integrable R ν from iR)]
    linarith only [bY,boundR]
  change log (∫ x,exp (X x) ∂ν)≤b
  by_cases h : 0<∫ x,exp (X x) ∂ν
  · exact (log_le_iff_le_exp h).mpr tx
  · rw [le_antisymm (le_of_not_gt h) (integral_nonneg fun _ => (exp_pos _).le),log_zero];linarith
end SqrtDiffusion.November
