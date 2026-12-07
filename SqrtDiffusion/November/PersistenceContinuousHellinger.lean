import SqrtDiffusion.November.PersistenceHellingerRisk

open MeasureTheory ProbabilityTheory Real Set Filter Function
open SqrtDiffusion.Probability SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" T => VectorPath 0 T ι

private theorem square_unit {x : ℝ} (h : x∈Icc 0 1) : x^2∈Icc 0 1 :=
  ⟨sq_nonneg _,by nlinarith only [mul_nonneg h.1 (sub_nonneg.mpr h.2),h.2]⟩

private theorem one_sub_unit {x : ℝ} (h : x∈Icc 0 1) : 1-x∈Icc 0 1 := ⟨sub_nonneg.mpr h.2,by linarith only [h.1]⟩

private theorem risk_extension {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [(P+Q).WeaklyRegular] {K : ℝ}
    (test : ∀ h : Ω → ℝ,Continuous h → (∀ x,h x∈Icc 0 1) →
      2-4*((∫ x,(1-h x)^2 ∂P)+(∫ x,h x^2 ∂Q))≤K)
    (f : Ω → ℝ) (mf : Measurable f) (uf : ∀ x,f x∈Icc 0 1) :
    2-4*((∫ x,(1-f x)^2 ∂P)+(∫ x,f x^2 ∂Q))≤K := by
  by_contra! bad
  let val := 2-4*((∫ x,(1-f x)^2 ∂P)+(∫ x,f x^2 ∂Q))
  let ε := (val-K)/32
  have pos : 0<ε := by dsimp [ε,val];linarith
  let μ := P+Q
  have i := persistence_unit_integrable μ f mf uf
  obtain ⟨g,close,ig⟩ := i.exists_boundedContinuous_integral_sub_le pos
  let h := fun x => max 0 (min 1 (g x))
  have ch : Continuous h := continuous_const.max (continuous_const.min g.continuous)
  have uh x : h x∈Icc 0 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have near x : |h x-f x|≤|f x-g x| := by
    dsimp [h];rw [abs_sub_comm (max _ _)]
    rcases le_total (g x) 0 with lo|lo
    · rw [min_eq_right (lo.trans zero_le_one),max_eq_left lo,sub_zero,abs_of_nonneg (uf x).1,
        abs_of_nonneg (by linarith [(uf x).1] : 0≤f x-g x)];linarith
    · rcases le_total (g x) 1 with hi|hi
      · rw [min_eq_right hi,max_eq_right lo]
      · rw [min_eq_left hi,max_eq_right zero_le_one,abs_of_nonpos (sub_nonpos.mpr (uf x).2),
          abs_of_nonpos (by linarith [(uf x).2] : f x-g x≤0)];linarith
  have err (ν : Measure Ω) [IsProbabilityMeasure ν] (le : ν≤μ) (a b : Ω → ℝ) (ma : Measurable a) (mb : Measurable b)
      (ua : ∀ x,a x∈Icc 0 1) (ub : ∀ x,b x∈Icc 0 1) (d : ∀ x,|a x-b x|≤|f x-g x|) :
      (∫ x,a x^2 ∂ν)≤(∫ x,b x^2 ∂ν)+2*ε := by
    have ia := persistence_unit_integrable ν _ (ma.pow_const 2) (fun x => square_unit (ua x))
    have ib := persistence_unit_integrable ν _ (mb.pow_const 2) (fun x => square_unit (ub x))
    have ie := (i.sub ig).norm
    have ee := (integral_mono_measure le (ae_of_all _ (fun _ => norm_nonneg _)) ie).trans close
    have e := integral_mono (ia.sub ib) ((ie.mono_measure le).const_mul 2) (fun x => by
      change a x^2-b x^2≤2*|f x-g x|
      have m := mul_le_mul_of_nonneg_right (le_trans (le_abs_self (a x-b x)) (d x)) (add_nonneg (ua x).1 (ub x).1)
      nlinarith only [m,mul_le_mul_of_nonneg_right (add_le_add (ua x).2 (ub x).2) (abs_nonneg (f x-g x))])
    change (∫ x,a x^2-b x^2 ∂ν)≤∫ x,2*‖f x-g x‖ ∂ν at e
    rw [integral_sub ia ib,integral_const_mul] at e
    change (∫ x,‖f x-g x‖ ∂ν)≤ε at ee
    linarith
  have p := err P (Measure.le_add_right le_rfl) _ _ (measurable_const.sub ch.measurable) (measurable_const.sub mf)
    (fun x => one_sub_unit (uh x)) (fun x => one_sub_unit (uf x)) (fun x => by simpa [abs_sub_comm] using near x)
  have q := err Q (Measure.le_add_left le_rfl) h f ch.measurable mf uh uf near
  have H := test h ch uh
  change (∫ x,(1-h x)^2 ∂P)≤(∫ x,(1-f x)^2 ∂P)+2*ε at p
  dsimp only [ε,val] at p q
  linarith

/-- Recover unhalved squared Hellinger from bounded continuous quadratic
tests on path space, allowing singular probability laws. -/
theorem persistence_hellinger_of_risk {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [(P+Q).WeaklyRegular] {K : ℝ}
    (test : ∀ h : Ω → ℝ,Continuous h → (∀ x,h x∈Icc 0 1) →
      2-4*((∫ x,(1-h x)^2 ∂P)+(∫ x,h x^2 ∂Q))≤K) :
    squaredHellinger P Q≤K := by
  let μ := P+Q
  let p := fun x => (P.rnDeriv μ x).toReal
  let q := fun x => (Q.rnDeriv μ x).toReal
  let h := fun x => min 1 (p x)
  have mp : Measurable p := (Measure.measurable_rnDeriv P μ).ennreal_toReal
  have mh : Measurable h := measurable_const.min mp
  have uh x : h x∈Icc 0 1 := ⟨le_min zero_le_one ENNReal.toReal_nonneg,min_le_left _ _⟩
  have a := risk_extension P Q test h mh uh
  have acP : P ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have acQ : Q ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have sum : ∀ᵐ x ∂μ,p x+q x=1 := by
    filter_upwards [P.rnDeriv_add' Q μ,Measure.rnDeriv_self μ,Measure.rnDeriv_lt_top P μ,Measure.rnDeriv_lt_top Q μ] with x add self hp hq
    change (P+Q).rnDeriv μ x=P.rnDeriv μ x+Q.rnDeriv μ x at add
    have same : μ.rnDeriv μ x=1 := self
    have e := congrArg ENNReal.toReal (add.symm.trans same)
    simpa only [ENNReal.toReal_add hp.ne hq.ne,ENNReal.toReal_one] using e
  let L := fun x => (1-h x)^2
  let R := fun x => h x^2
  have iL := persistence_unit_integrable P L ((measurable_const.sub mh).pow_const 2) (fun x => square_unit (one_sub_unit (uh x)))
  have iR := persistence_unit_integrable Q R (mh.pow_const 2) (fun x => square_unit (uh x))
  have ip : Integrable (fun x => p x*L x) μ := (integrable_toReal_rnDeriv_mul_iff acP).mpr iL
  have iq : Integrable (fun x => q x*R x) μ := (integrable_toReal_rnDeriv_mul_iff acQ).mpr iR
  let loss := fun x => p x*L x+q x*R x
  have il : Integrable loss μ := ip.add iq
  let e := fun x => (sqrtDensity P μ x-sqrtDensity Q μ x)^2
  have ie : Integrable e μ := integrable_sq_sub_sqrtDensity P Q μ
  have b : (∫ x,e x+4*loss x ∂μ)≤∫ _ : Ω,(1:ℝ) ∂μ := by
    apply integral_mono_ae (ie.add (il.const_mul 4)) (integrable_const _)
    filter_upwards [sum] with x sx
    have pp : 0≤p x := ENNReal.toReal_nonneg
    have qq : 0≤q x := ENNReal.toReal_nonneg
    have hx : h x=p x := min_eq_right (by linarith)
    change (sqrt (p x)-sqrt (q x))^2+4*(p x*(1-h x)^2+q x*(h x)^2)≤1
    rw [hx,show 1-p x=q x by linarith]
    have mix : p x*q x^2+q x*(p x)^2=p x*q x := by nlinarith only [congrArg (fun y => p x*q x*y) sx]
    rw [mix]
    have u := sq_sqrt pp
    have v := sq_sqrt qq
    have nn := mul_nonneg (sqrt_nonneg (p x)) (sqrt_nonneg (q x))
    have bound : 2*sqrt (p x)*sqrt (q x)≤1 := by nlinarith only [sq_nonneg (sqrt (p x)-sqrt (q x)),sx,u,v]
    have sq : (2*sqrt (p x)*sqrt (q x))^2=4*(p x*q x) := by rw [mul_pow,mul_pow,u,v];ring
    nlinarith only [sq,bound,mul_le_mul_of_nonneg_right bound (show 0≤2*sqrt (p x)*sqrt (q x) by linarith),sx,u,v]
  have mass : (∫ _ : Ω,(1:ℝ) ∂μ)=2 := by
    dsimp only [μ];rw [integral_add_measure (integrable_const _) (integrable_const _)];simp;norm_num
  rw [integral_add ie (il.const_mul 4),integral_const_mul,mass] at b
  have lossEq : (∫ x,loss x ∂μ)=(∫ x,L x ∂P)+(∫ x,R x ∂Q) := by
    dsimp only [loss];rw [integral_add ip iq];exact congrArg₂ (·+·) (integral_toReal_rnDeriv_mul acP) (integral_toReal_rnDeriv_mul acQ)
  rw [lossEq] at b
  change 2-4*((∫ x,L x ∂P)+(∫ x,R x ∂Q))≤K at a
  change (∫ x,e x ∂μ)≤K
  linarith

/-- Unhalved H² for the actual continuous path laws, with capped energy
under the second law and no Novikov or energy integrability premise. -/
theorem persistence_path_hellinger {T : ℝ} (ht : 0<T) {a b : ℝ → E → E} (ha : PersistenceField a T)
    (hb : PersistenceField b T) (z : E) {σ : ℝ} (sp : 0<σ) :
    squaredHellinger (persistenceWeakLaw ht.le ha z σ) (persistenceWeakLaw ht.le hb z σ)≤
      4*(∫ w,min 1 (persistencePathEnergy ht.le a b σ w) ∂persistenceWeakLaw ht.le hb z σ) := by
  apply persistence_hellinger_of_risk
  intro h ch unit
  let L := fun w => (1-h w)^2
  let R := fun w => h w^2
  have l := persistenceMeshPath_loss_limit ht ha z σ L ((continuous_const.sub ch).pow 2) (fun x => square_unit (one_sub_unit (unit x)))
  have r := persistenceMeshPath_loss_limit ht hb z σ R (ch.pow 2) (fun x => square_unit (unit x))
  have cost := persistenceMeshBudget_mean_limit ht ha hb z sp
  apply le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub ((l.add r).const_mul 4)) (cost.const_mul 4)
  intro n
  let f := fun w => h (persistenceMeshPath ht b z σ n w)
  have H := persistence_capped_risk (persistenceMeshShift T a b z σ n) (measurable_persistenceMeshShift ha hb z σ n) (2^n)
    f (ch.measurable.comp (measurable_persistenceMeshPath ht hb z σ n)) (fun _ => unit _)
  dsimp only [f] at H
  simpa only [persistenceMeshPath_recenter ht a b z sp] using H

end SqrtDiffusion.November
