import SqrtDiffusion.November.PersistencePrefixExcess
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem test_mass {Ω : Type*} [MeasurableSpace Ω] (ξ : Measure Ω) (U : Ω→E) (mU : Measurable U) {b : ℝ} (hb : 0≤b)
    (bd : (∫⁻ x,ENNReal.ofReal (1+‖U x‖^2) ∂ξ)≤ENNReal.ofReal b) :
    IsFiniteMeasure ξ ∧ MemLp U 2 ξ ∧ ξ.real univ≤b ∧ (∫ x,‖U x‖^2 ∂ξ)≤b := by
  have mass : ξ univ≤ENNReal.ofReal b := by
    calc
      _ = ∫⁻ _ : Ω,(1:ℝ≥0∞) ∂ξ := by simp
      _ ≤ _ := (lintegral_mono (fun x => by
        change 1≤ENNReal.ofReal (1+‖U x‖^2);rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _)))).trans bd
  have sq : (∫⁻ x,ENNReal.ofReal (‖U x‖^2) ∂ξ)≤ENNReal.ofReal b := (lintegral_mono (fun x =>
    ENNReal.ofReal_le_ofReal (show ‖U x‖^2≤1+‖U x‖^2 by linarith))).trans bd
  have int : Integrable (fun x => ‖U x‖^2) ξ := by
    refine ⟨(mU.norm.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_eq_ofReal (sq_nonneg ‖U _‖)]
    exact sq.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨mass.trans_lt ENNReal.ofReal_lt_top⟩,(memLp_two_iff_integrable_sq_norm mU.aestronglyMeasurable).mpr int,?_,?_⟩
  · simpa only [measureReal_def,ENNReal.toReal_ofReal hb] using ENNReal.toReal_mono ENNReal.ofReal_ne_top mass
  · rw [←ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ fun x => sq_nonneg ‖U x‖)] at sq
    exact (ENNReal.ofReal_le_ofReal_iff hb).mp sq

/-- Given a quantitative source budget on a prefix with centered velocity
below V, both endpoint observables improve from the exact flow equation. -/
theorem persistence_real_prefix_improvement (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H v cut V t b L : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (hv : v∈Icc 0 H) (hc : 0≤cut) (hb : 0≤b) (ht : 0<t) (z : E)
    (low : sqrt (covarianceEnergy π₀ s z)≤L) :
    let Z := startFlow π₀ hD hm s H hH z
    let c := exp (cut*v)
    (∀ u∈Ioc 0 v,‖posteriorMean π₀ (s+u) (Z u)-exp u • posteriorMean π₀ s z‖≤V) →
    ENNReal.ofReal c*(2*∫⁻ u in Ioc 0 v,persistenceExcessSource π₀ (s+u) V cut (Z u))≤ENNReal.ofReal b →
    ‖posteriorMean π₀ (s+v) (Z v)-exp v • posteriorMean π₀ s z‖ ≤
      exp v*((c*L+2*b+(c-1+2*b)*t^2)/(2*t)) ∧
    sqrt (covarianceEnergy π₀ (s+v) (Z v))≤exp v^2*(c*L+b) := by
  intro Z c vel small
  let U := posteriorFluctuation π₀ s z
  let ρ := fun u x => exp (posteriorLogDensity π₀ (s+u) (Z u) x)
  let R := fun u x => max (persistenceFlowScore π₀ (s+u) (Z u) x-cut) 0
  let ξ := π₀.withDensity (fun x => ENNReal.ofReal (c*(∫ u in 0..v,ρ u x*R u x)))
  have mZ : Measurable Z := by
    let hab : s≤s+H := le_add_of_nonneg_right hH
    let path := reverseSolutionPath π₀ hD hm (eta:=0) le_rfl hab (z,0)
    exact ((forcingExtension hab path).continuous.comp (continuous_const.add continuous_id)).measurable
  have mU : Measurable U := by
    convert (measurable_posteriorFluctuation π₀).comp (show Measurable (fun x : E => ((s,z),x)) by fun_prop) using 1
    rfl
  have exb := persistence_prefix_excess_budget π₀ s v cut V hv.1 Z mZ z vel
  obtain ⟨fin,lp,mass,m2⟩ := test_mass ξ U mU hb (exb.trans small)
  let _ := fin
  have dom := persistence_real_posterior_measure_excess π₀ (s:=s) hD hm hH hv hc z
  have out := persistence_endpoint_from_excess π₀ (memLp_prior_of_nn_moment π₀ hm) s v z (Z v) ξ (one_le_exp (mul_nonneg hc hv.1)) ht low lp dom
  refine ⟨out.1.trans ?_,out.2.trans ?_⟩
  · apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply div_le_div_of_nonneg_right _ (by positivity)
    change c*L+2*(∫ x,‖U x‖^2 ∂ξ)+(c-1+2*ξ.real univ)*t^2≤_
    nlinarith only [m2,mul_le_mul_of_nonneg_right mass (sq_nonneg t)]
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl m2) (sq_nonneg _)

/-- Continuous first-hit argument. The improving estimate may depend on
both observables on the entire prefix including the first hit. -/
theorem persistence_continue_two_real_bounds {f g : ℝ→ℝ} (mf : Continuous f) (mg : Continuous g)
    {h V C : ℝ} (f0 : f 0<V) (g0 : g 0<C)
    (improve : ∀ u∈Icc 0 h,(∀ t∈Icc 0 u,f t≤V ∧ g t≤C) → f u<V ∧ g u<C) :
    ∀ u∈Icc 0 h,f u<V ∧ g u<C := by
  let B := Icc 0 h ∩ ({t | V≤f t} ∪ {t | C≤g t})
  have compact : IsCompact B := isCompact_Icc.inter_right ((isClosed_le continuous_const mf).union (isClosed_le continuous_const mg))
  intro u hu
  by_contra! hn
  have hit : B.Nonempty := ⟨u,hu,by by_cases k : V≤f u;exact Or.inl k;exact Or.inr (hn (lt_of_not_ge k))⟩
  obtain ⟨v,hv,first⟩ := compact.exists_isLeast hit
  have pv : 0<v := lt_of_le_of_ne hv.1.1 (by
    rintro rfl;rcases hv.2 with a|a;exact (not_le_of_gt f0) a;exact (not_le_of_gt g0) a)
  let A := {t | f t≤V}∩{t | g t≤C}
  have closed : IsClosed A := (isClosed_le mf continuous_const).inter (isClosed_le mg continuous_const)
  have inside : Ico 0 v⊆A := by
    intro w hw
    have out : w∉B := fun hwB => (not_le_of_gt hw.2) (first hwB)
    have wh : w∈Icc 0 h := ⟨hw.1,hw.2.le.trans hv.1.2⟩
    change f w≤V ∧ g w≤C
    exact ⟨(lt_of_not_ge (fun k : V≤f w => out ⟨wh,Or.inl k⟩)).le,(lt_of_not_ge (fun k : C≤g w => out ⟨wh,Or.inr k⟩)).le⟩
  have all : Icc 0 v⊆A := (closure_Ico pv.ne).symm ▸ closure_minimal inside closed
  obtain ⟨f',g'⟩ := improve v hv.1 (fun w hw => all hw)
  rcases hv.2 with a|a
  · exact (not_le_of_gt f') a
  · exact (not_le_of_gt g') a
end SqrtDiffusion.November
