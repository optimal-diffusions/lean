import SqrtDiffusion.CurrentUpper.ParametrixVariation

/-! Sharp TV for the actual physical sampler and an independently identified
forward-equation target. Source weak-solution hypotheses are discharged in the
subsequent source bridge. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin
open scoped ENNReal RealInnerProductSpace

theorem physicalTarget_to_output_tv_sharp (d n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) {beta eta alpha H : ℝ}
    (hb : 0≤beta) (hfb : ∀ u z,‖f u z‖≤beta) (heta : 0<eta) (halpha : 0≤alpha) (hH : 0<H)
    (gamma : ℝ → E d) (hg : Measurable gamma)
    (hsmall : momentFactor eta H beta (2*((n:ℝ)+1))≤1/5) (hs : 2*beta^2*H/eta≤1/128)
    (r : ℝ → E d → ℝ) (hr : Measurable (Function.uncurry r))
    (hri : ∀ t∈Ioc (0:ℝ) H,Integrable (r t) volume)
    (hrb : ∀ t∈Ioc (0:ℝ) H,(∫ z,|r t z|)≤1)
    (heq : ∀ t∈Ioc (0:ℝ) H,∀ᵐ y ∂volume,r t y=referenceDensity d eta alpha gamma 0 t (gamma 0) y+
      physicalForwardOperator d eta alpha gamma f r 0 t y)
    (P : Measure (E d)) [IsProbabilityMeasure P]
    (hpositive : ∀ᵐ y ∂(volume : Measure (E d)),0≤r H y)
    (hTarget : P=volume.withDensity (fun y => ENNReal.ofReal (r H y))) :
    let : IsProbabilityMeasure (outputLaw d n f eta alpha H gamma) :=
      isProbabilityMeasure_outputLaw d n f hf eta alpha H gamma hg
    totalVariationDistance P (outputLaw d n f eta alpha H gamma)≤(1/2:ℝ)^(n+1) := by
  intro _
  let q := referenceDensity d eta alpha gamma 0 H (gamma 0)
  let F := fun y => r H y/q y
  let G := referenceLaw d eta alpha gamma 0 H (gamma 0)
  let K := realOutputDensity d n f eta alpha H gamma
  let Q := outputLaw d n f eta alpha H gamma
  let : IsProbabilityMeasure Q := isProbabilityMeasure_outputLaw d n f hf eta alpha H gamma hg
  have hρm : Measurable (r H) := hr.comp (measurable_const.prodMk measurable_id)
  have hqm : Measurable q :=
    (continuous_referenceDensity_terminal d eta alpha gamma 0 H (gamma 0)).measurable
  have hqp (y : E d) : 0<q y := referenceDensity_pos d heta halpha hH gamma (gamma 0) y
  have hFm : Measurable F := hρm.div hqm
  have hKm : Measurable K :=
    ((measurable_conditionalSeedAcceptance d n f hf eta alpha H gamma hg).ennreal_toReal.add_const 1).sub_const _
  have hp : 2≤2*((n:ℝ)+1) := by have hn : 0≤(n:ℝ) := Nat.cast_nonneg n; linarith only [hn]
  have hKlow : ∀ y,1/4≤K y := realOutputDensity_ge_quarter d n f hf beta (2*((n:ℝ)+1)) hb hp hfb
    heta halpha H ⟨hH.le,le_rfl⟩ gamma hg hsmall
  have hGdensity := referenceLaw_eq_withDensity d heta halpha hH gamma (gamma 0)
  have hac : G≪volume := by
    rw [show G=referenceLaw d eta alpha gamma 0 H (gamma 0) from rfl,hGdensity]
    exact withDensity_absolutelyContinuous _ _
  have hFn : ∀ᵐ y ∂G,0≤F y := by
    filter_upwards [hac.ae_le hpositive] with y hy
    exact div_nonneg hy (hqp y).le
  have hcancel (y : E d) : F y*q y=r H y := div_mul_cancel₀ _ (hqp y).ne'
  have hPG : P=G.withDensity (fun y => ENNReal.ofReal (F y)) := by
    rw [hTarget,show G=referenceLaw d eta alpha gamma 0 H (gamma 0) from rfl,hGdensity,
      ← withDensity_mul volume hqm.ennreal_ofReal hFm.ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards [hpositive] with y hy
    change ENNReal.ofReal (r H y)=ENNReal.ofReal (q y)*ENNReal.ofReal (F y)
    rw [← ENNReal.ofReal_mul (hqp y).le]
    congr 1
    exact ((mul_comm (q y) (F y)).trans (hcancel y)).symm
  have hQG : Q=G.withDensity (fun y => ENNReal.ofReal (K y)) :=
    outputLaw_real_density d n f hf eta alpha H heta halpha hH gamma hg
  have he := parametrix_density_error_sharp d n f hf hb hfb heta halpha hH gamma hg
    hsmall hs r hr hri hrb heq
  have htv := totalVariation_of_square_error G P Q F K hFm hKm hFn
    (Eventually.of_forall fun y => (by norm_num : (0:ℝ)≤1/4).trans (hKlow y)) hPG hQG he.1
  have hsqrt : Real.sqrt (∫ y,(F y-K y)^2 ∂G)≤(1/2:ℝ)^n := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,he.2.trans ?_⟩
    have hpow : ((1/2:ℝ)^n)^2=(1/4:ℝ)^n := by
      rw [← pow_mul,Nat.mul_comm n 2,pow_mul]
      norm_num
    rw [hpow]
    nlinarith only [pow_nonneg (by norm_num : (0:ℝ)≤1/4) n]
  calc
    _≤Real.sqrt (∫ y,(F y-K y)^2 ∂G)/2 := htv
    _≤((1/2:ℝ)^n)/2 := div_le_div_of_nonneg_right hsqrt (by norm_num)
    _=(1/2:ℝ)^(n+1) := by rw [pow_succ]; ring

end SqrtDiffusion.CurrentUpper
