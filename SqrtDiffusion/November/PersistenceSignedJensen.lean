import SqrtDiffusion.November.PersistenceMovingTransport
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem transport_exp_mean_le (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : Ω→ℝ) (fi : Integrable f ν) :
    ENNReal.ofReal (exp (∫ x,f x ∂ν))≤∫⁻ x,ENNReal.ofReal (exp (f x)) ∂ν := by
  by_cases ie : Integrable (fun x => exp (f x)) ν
  · rw [←ofReal_integral_eq_lintegral_ofReal ie (ae_of_all _ fun _ => (exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) fi ie)
  · suffices h : (∫⁻ x,ENNReal.ofReal (exp (f x)) ∂ν)=⊤ by rw [h];exact le_top
    by_contra h
    apply ie
    refine ⟨continuous_exp.comp_aestronglyMeasurable fi.aestronglyMeasurable,?_⟩
    change (∫⁻ x,‖exp (f x)‖ₑ ∂ν)<⊤
    simpa only [Real.enorm_eq_ofReal_abs,abs_of_pos (exp_pos _)] using lt_top_iff_ne_top.mpr h

/-- Conditional Jensen for the moving signed spatial field. The cost
is a sum of the two doubled exponential moments with no finiteness
assumption on them. -/
theorem transport_shift_jensen (ν : Measure Ω) [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 0≤p) (f g : Ω→ℝ) (fi : Integrable f ν) (mf : Measurable f) :
    (∫⁻ x,ENNReal.ofReal (exp (p*((∫ y,f y ∂ν)+g x))) ∂ν)≤
      (∫⁻ x,ENNReal.ofReal (exp ((2*p)*f x)) ∂ν)+∫⁻ x,ENNReal.ofReal (exp ((2*p)*g x)) ∂ν := by
  let F := fun x => ENNReal.ofReal (exp ((2*p)*f x))
  let G := fun x => ENNReal.ofReal (exp ((2*p)*g x))
  have mF : Measurable F := by dsimp [F];fun_prop
  have pt x : ENNReal.ofReal (exp (p*((∫ y,f y ∂ν)+g x)))≤(∫⁻ y,F y ∂ν)+G x := by
    have j := transport_exp_mean_le ν (fun y => p*(f y+g x)) ((fi.add (integrable_const _)).const_mul p)
    rw [integral_const_mul,integral_add fi (integrable_const _),integral_const,probReal_univ,one_smul] at j
    apply j.trans
    calc
      _ ≤ ∫⁻ y,F y+G x ∂ν := by
        apply lintegral_mono
        intro y
        by_cases le : f y≤g x
        · apply le_trans _ le_add_self
          exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left le hp]))
        · apply le_trans _ le_self_add
          exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge le) hp]))
      _ = _ := by rw [lintegral_add_left mF];simp
  apply (lintegral_mono pt).trans_eq
  rw [lintegral_add_left measurable_const];simp [F,G]

/-- The physical conditional centering of the frozen likelihood at each start. -/
theorem transport_frozen_center (π₀ : Measure E) [IsProbabilityMeasure π₀] (s a c : ℝ) (z : E) :
    Integrable (startCornerSigned π₀ s a c z) (posterior π₀ s z) ∧
      (∫ x,startCornerSigned π₀ s a c z x ∂posterior π₀ s z)=0 := by
  let ν := posterior π₀ s z
  let U := posteriorFluctuation π₀ s z
  let m := posteriorMean π₀ s z
  let C := operatorTrace (posteriorCovariance π₀ s z)
  have lp := memLp_posteriorFluctuation π₀ s z 2
  have iu : Integrable U ν := lp.integrable (by norm_num)
  have iq : Integrable (fun x => ‖U x‖^2) ν := lp.norm.integrable_sq
  have ir := iu.const_inner (𝕜:=ℝ) (z-m)
  have de x : startCornerSigned π₀ s a c z x=
      a*(⟪z-m,U x⟫_ℝ-‖U x‖^2+C)+c*(‖U x‖^2-C) := by
    have row : z-exp s • x=z-m-U x := by dsimp [U,m,posteriorFluctuation];abel
    dsimp only [startCornerSigned]
    rw [row,inner_sub_left,real_inner_self_eq_norm_sq]
  simp_rw [show startCornerSigned π₀ s a c z=fun x => _ from funext de]
  have idiff : Integrable (fun x => ⟪z-m,U x⟫_ℝ-‖U x‖^2) ν := ir.sub iq
  have ia : Integrable (fun x => ⟪z-m,U x⟫_ℝ-‖U x‖^2+C) ν := (ir.sub iq).add (integrable_const C)
  have ic : Integrable (fun x => ‖U x‖^2-C) ν := iq.sub (integrable_const C)
  refine ⟨(ia.const_mul a).add (ic.const_mul c),?_⟩
  have iu0 : ∫ x,U x ∂ν=0 := integral_posteriorFluctuation π₀ s z
  have iq0 : ∫ x,‖U x‖^2 ∂ν=C := integral_posteriorFluctuation_norm_sq π₀ s z
  change (∫ x,a*(⟪z-m,U x⟫_ℝ-‖U x‖^2+C)+c*(‖U x‖^2-C) ∂ν)=0
  rw [integral_add (ia.const_mul a) (ic.const_mul c),integral_const_mul,integral_const_mul,
    integral_add idiff (integrable_const C),integral_sub ir iq,integral_sub iq (integrable_const C),
    integral_inner iu,iu0,iq0]
  simp
end SqrtDiffusion.November
