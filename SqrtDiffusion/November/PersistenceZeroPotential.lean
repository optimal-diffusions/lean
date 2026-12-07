import SqrtDiffusion.November.PersistenceFrozenScoreTransport

open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 1000000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def transportSign (σ : ℝ) (t : ℂ) : ℝ := t.re+σ*t.im

theorem transport_zero_exponent (π₀ : Measure E) [IsProbabilityMeasure π₀] (s : ℝ) (z x : E) (t : ℂ) (σ : ℝ) :
    let α := Complex.exp t-1
    let U := posteriorFluctuation π₀ s z x
    let C := operatorTrace (posteriorCovariance π₀ s z)
    transportSign σ (startPicardExponent π₀ s z t 0 x)=
      transportSign σ α*(⟪z-exp s • x,U⟫_ℝ+C)+(-transportSign σ (α^2)/2)*(‖U‖^2-C) := by
  intro α U C
  have split : ⟪z-posteriorMean π₀ s z,U⟫_ℝ=⟪z-exp s • x,U⟫_ℝ+‖U‖^2 := by
    rw [←real_inner_self_eq_norm_sq,←inner_add_left]
    congr 1
    dsimp only [U,posteriorFluctuation];abel
  have exp2 : Complex.exp (2*t)-1=2*α+α^2 := by
    rw [two_mul,Complex.exp_add];dsimp only [α];ring
  dsimp only [startPicardExponent]
  change transportSign σ ((Complex.exp t-1)*(⟪z-posteriorMean π₀ s z,U⟫_ℝ:ℂ)+
    Complex.exp t*((⟪(0:E),U⟫_ℝ:ℂ)+Complex.I*(⟪(0:E),U⟫_ℝ:ℂ))-(Complex.exp (2*t)-1)/2*((‖U‖^2-C:ℝ):ℂ))=_
  rw [exp2,split]
  change transportSign σ (α*_+_-(2*α+α^2)/2*_)=_
  generalize ‖U‖^2=H
  simp [transportSign,Complex.mul_re,Complex.mul_im]
  ring

omit [Fintype ι] in
/-- Majorization of the actual real log-potential by its two signed
posterior integrals. It also handles a totalized Bochner integral. -/
theorem transport_two_signs (ν : Measure E) [IsProbabilityMeasure ν] (p : ℝ) (B : E→ℂ) (mB : Measurable B) :
    let V := fun x => exp (p*((B x).re+|(B x).im|))
    ENNReal.ofReal (exp (log (∫ x,V x ∂ν)))≤
      1+((∫⁻ x,ENNReal.ofReal (exp (p*transportSign 1 (B x))) ∂ν)+
        ∫⁻ x,ENNReal.ofReal (exp (p*transportSign (-1) (B x))) ∂ν) := by
  intro V
  by_cases fi : Integrable V ν
  · by_cases pos : 0<∫ x,V x ∂ν
    · rw [exp_log pos,ofReal_integral_eq_lintegral_ofReal fi (ae_of_all _ fun _ => (exp_pos _).le)]
      apply le_trans _ (le_add_self)
      apply (lintegral_mono (g:=fun x => ENNReal.ofReal (exp (p*transportSign 1 (B x)))+
        ENNReal.ofReal (exp (p*transportSign (-1) (B x)))) _).trans
      · rw [lintegral_add_left (by dsimp [transportSign];fun_prop : Measurable (fun x => ENNReal.ofReal (exp (p*transportSign 1 (B x)))))]
      · intro x
        by_cases h : 0≤(B x).im
        · simp only [V,transportSign,abs_of_nonneg h,one_mul];exact le_self_add
        · simp only [V,transportSign,abs_of_neg (lt_of_not_ge h),neg_mul,one_mul];exact le_add_self
    · rw [show (∫ x,V x ∂ν)=0 from le_antisymm (le_of_not_gt pos) (integral_nonneg fun _ => (exp_pos _).le)]
      simp
  · simp [integral_undef fi]

/-- At a fixed complex time with nonnegative signed gain, the first
Picard exclusion has an explicit start-measure bound. -/
theorem persistence_zero_potential_charge (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) {s K p L : ℝ} (hp : 0≤p) (hL : 0≤L)
    (S : Set E) (hS : MeasurableSet S) (good : S⊆startP1 π₀ s K)
    (low : ∀ z∈S,sqrt (covarianceEnergy π₀ s z)≤L) (t : ℂ) (M : ℝ)
    (cal : ∀ σ∈({-1,1}:Finset ℝ),
      let a := transportSign σ (Complex.exp t-1)
      let c := -transportSign σ ((Complex.exp t-1)^2)/2
      let k := 2*p
      let w := k*|c|+k^2*a^2/2
      0≤a ∧ k*a*L≤1/2 ∧ w≤1/32 ∧ k*|c| * (32*K)+2*k^2*a^2*L^2+32*w*K≤M) :
    (∫⁻ z in S,ENNReal.ofReal (exp (startPicardPotential π₀ s p z t 0)) ∂outputLaw π₀ s)≤
      1+2*(1+ENNReal.ofReal (exp M)) := by
  classical
  let ν := posterior π₀ s
  let B := fun z x => startPicardExponent π₀ s z t 0 x
  let I := fun (σ : ℝ) z => ∫⁻ x,ENNReal.ofReal (exp (p*transportSign σ (B z x))) ∂ν z
  have mB : Measurable (fun w : E×E => B w.1 w.2) := by
    have mU : Measurable (fun p : E×E => posteriorFluctuation π₀ s p.1 p.2) := by
      convert (measurable_posteriorFluctuation π₀).comp (show Measurable (fun p : E×E => ((s,p.1),p.2)) by fun_prop) using 1
      rfl
    have mm : Measurable (fun p : E×E => posteriorMean π₀ s p.1) := by
      convert (measurable_posteriorMean π₀).comp (show Measurable (fun p : E×E => (s,p.1)) by fun_prop) using 1
      rfl
    have mt : Measurable (fun p : E×E => operatorTrace (posteriorCovariance π₀ s p.1)) := by
      convert (measurable_trace_posteriorCovariance π₀).comp (show Measurable (fun p : E×E => (s,p.1)) by fun_prop) using 1
      rfl
    dsimp only [B,startPicardExponent];fun_prop (disch := assumption)
  have mI σ : Measurable (I σ) := by
    have mf : Measurable (fun w : E×E => ENNReal.ofReal (exp (p*transportSign σ (B w.1 w.2)))) := by
      dsimp only [transportSign];fun_prop (disch := assumption)
    convert mf.lintegral_kernel_prod_right' (κ:=posterior π₀ s) using 1
  have signed σ (hσ : σ∈({-1,1}:Finset ℝ)) : (∫⁻ z in S,I σ z ∂outputLaw π₀ s)≤1+ENNReal.ofReal (exp M) := by
    obtain ⟨ha,sm,pr,rem⟩ := cal σ hσ
    have b := persistence_frozen_score_transport π₀ hπ (by linarith : 0≤2*p) ha hL S hS good low sm pr
    dsimp only [I,B,ν]
    simp_rw [transport_zero_exponent]
    apply le_trans _ (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr rem)))
    simpa only [show ∀ y : ℝ, 2*p*y/2=p*y by intro y;ring] using b
  have slice z : Measurable (B z) := by
    convert mB.comp (show Measurable (fun x : E => (z,x)) by fun_prop) using 1
    rfl
  have dom z : ENNReal.ofReal (exp (startPicardPotential π₀ s p z t 0))≤1+(I 1 z+I (-1) z) :=
    transport_two_signs (ν z) p (B z) (slice z)
  apply (lintegral_mono (μ:=(outputLaw π₀ s).restrict S) dom).trans
  change (∫⁻ z in S,1+(I 1 z+I (-1) z) ∂outputLaw π₀ s)≤_
  rw [lintegral_add_left (by fun_prop : Measurable (fun _ : E => (1:ℝ≥0∞))),lintegral_add_left (mI 1)]
  rw [two_mul]
  apply add_le_add
  · simpa using (setLIntegral_le_lintegral S (fun _ : E => (1:ℝ≥0∞)) (μ:=outputLaw π₀ s))
  · exact add_le_add (signed 1 (by simp)) (signed (-1) (by simp))
end SqrtDiffusion.November
