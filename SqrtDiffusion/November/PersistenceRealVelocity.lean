import SqrtDiffusion.November.PersistenceRealCovariance
open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 700000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem persistence_real_norm_from_units (x : E) {C : ℝ} (c0 : 0≤C)
    (directions : ∀ v : E,‖v‖=1 → |⟪v,x⟫_ℝ|≤C) : ‖x‖≤C := by
  by_cases h : x=0
  · simpa only [h,norm_zero] using c0
  let v := ‖x‖⁻¹ • x
  have p : 0<‖x‖ := norm_pos_iff.mpr h
  have hv : ‖v‖=1 := by dsimp only [v];rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_cancel₀ p.ne']
  have b := directions v hv
  have ve : ⟪v,x⟫_ℝ=‖x‖ := by dsimp only [v];rw [real_inner_smul_left,real_inner_self_eq_norm_sq];field_simp
  rwa [ve,abs_of_pos p] at b

/-- Zeroth material-jet bound at the actual later posterior. -/
theorem persistence_real_endpoint_velocity (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    {s K V p ℓ L : ℝ} {z : E} (good : z∈startP1 π₀ s K) (hp : 2≤p) (τ : ℝ) (d : E)
    (ht : |τ|≤1/2) (size : ‖d‖≤V*|τ|) (prec : 8*p*|τ|≤1/32)
    (retained : startPicardPotential π₀ s p z (τ:ℂ) (d,0)≤ℓ) (amp : ℓ/p∈Icc 0 (1/256:ℝ))
    (low : sqrt (covarianceEnergy π₀ s z)≤L) :
    let b := exp τ
    let m := posteriorMean π₀ s z
    let y := z+(b-1) • m+d
    ‖posteriorMean π₀ (s+τ) y-b • m‖≤(8/3)*sqrt (12*(ℓ/p))*sqrt L := by
  intro b m y
  let ν := posterior π₀ s z
  let η' := posterior π₀ (s+τ) y
  let U := posteriorFluctuation π₀ s z
  let B := fun x => startPicardExponent π₀ s z (τ:ℂ) (d,0) x
  let h := fun x => exp (B x).re
  let Z := ∫ x,h x ∂ν
  obtain ⟨real',tilt⟩ := persistence_real_flow_tilt π₀ s τ z d
  have ef x : Complex.exp (B x)=(h x:ℂ) := by
    conv_lhs => rw [show B x=((B x).re:ℂ) from real' x]
    exact (Complex.ofReal_exp _).symm
  have pp : ‖(τ:ℂ)‖≤1/2 := by simpa only [Complex.norm_real,Real.norm_eq_abs]
  have sz : ‖(d, (0:E)).1‖+‖(d, (0:E)).2‖≤V*‖(τ:ℂ)‖ := by simpa only [Complex.norm_real,Real.norm_eq_abs,norm_zero,add_zero]
  have pr : 8*p*‖(τ:ℂ)‖≤1/32 := by simpa only [Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨lp,_⟩ := persistence_retained_posterior_l2 π₀ good hp (τ:ℂ) (d,0) pp sz pr retained
  have mU : Measurable (posteriorFluctuation π₀ s z) := by
    convert (measurable_posteriorFluctuation π₀).comp (show Measurable (fun x : E => ((s,z),x)) by fun_prop) using 1
    rfl
  have mB : Measurable B := by
    change Measurable (fun x : E => startPicardExponent π₀ s z (τ:ℂ) (d,0) x)
    dsimp only [startPicardExponent];fun_prop (disch := assumption)
  have hlp : MemLp (fun x => h x-1) 2 ν := lp.norm.mono' (by dsimp only [h];fun_prop) (ae_of_all _ fun x => by
    change ‖h x-1‖≤‖Complex.exp (B x)-1‖
    rw [ef,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real])
  have iY : Integrable (fun x : E => exp s • x) η' := ((memLp_posterior π₀ (s+τ) y hπ).const_smul (exp s)).integrable (by norm_num)
  have iU : Integrable U η' := iY.sub (integrable_const m)
  have mean : posteriorMean π₀ (s+τ) y-b • m=b • (∫ x,U x ∂η') := by
    rw [posteriorMean_eq_integral]
    change (∫ x,exp (s+τ) • x ∂η')-b • m=b • ∫ x,exp s • x-m ∂η'
    rw [integral_sub iY (integrable_const m),integral_const,probReal_univ,one_smul,smul_sub,←integral_smul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only [b];rw [exp_add,smul_smul,mul_comm])
  apply persistence_real_norm_from_units _ (by positivity)
  intro v hv
  let X := fun x => ⟪v,U x⟫_ℝ
  have ix : MemLp X 2 ν := (memLp_posteriorFluctuation π₀ s z 2).const_inner (𝕜:=ℝ) v
  have c0 : (∫ x,X x ∂ν)=0 := by
    change (∫ x,⟪v,U x⟫_ℝ ∂ν)=0
    rw [integral_inner (𝕜:=ℝ) (show Integrable U ν from (memLp_posteriorFluctuation π₀ s z 2).integrable (by norm_num)),integral_posteriorFluctuation,inner_zero_right]
  have ihx : Integrable (fun x => (h x-1)*X x) ν := hlp.integrable_mul ix
  let N := ∫ x,(h x-1)*X x ∂ν
  have numerator : (∫ x,h x*X x ∂ν)=N := by
    have eq (x : E) : h x*X x=(h x-1)*X x+X x := by ring
    simp_rw [eq];rw [integral_add ihx (ix.integrable (by norm_num)),c0,add_zero]
  have physical : ⟪v,posteriorMean π₀ (s+τ) y-b • m⟫_ℝ=b*N/Z := by
    rw [mean,real_inner_smul_right,←integral_inner iU]
    change b*(∫ x,X x ∂η')=_
    change η'=ν.tilted (fun x => (B x).re) at tilt
    rw [tilt,integral_tilted]
    change b*(∫ x,(h x/Z)*X x ∂ν)=_
    simp_rw [show ∀ x,(h x/Z)*X x=Z⁻¹*(h x*X x) by intro x;ring]
    rw [integral_const_mul,numerator];ring
  have given := persistence_retained_velocity_projection π₀ hπ good hp (τ:ℂ) (d,0) pp sz pr retained amp low v hv
  change ‖Complex.exp (τ:ℂ)*(∫ x,(Complex.exp (B x)-1)*(X x:ℂ) ∂ν)/(∫ x,Complex.exp (B x) ∂ν)‖≤_ at given
  simp_rw [ef] at given
  have coe x : ((h x:ℂ)-1)*(X x:ℂ)=(((h x-1)*X x:ℝ):ℂ) := by push_cast;ring
  simp_rw [coe] at given
  rw [integral_complex_ofReal,integral_complex_ofReal,←Complex.ofReal_exp,←Complex.ofReal_mul,←Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs] at given
  rwa [physical]
end SqrtDiffusion.November
