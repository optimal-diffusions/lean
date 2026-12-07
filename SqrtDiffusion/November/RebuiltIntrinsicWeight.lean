import SqrtDiffusion.November.RebuiltIntrinsicMark

open MeasureTheory ProbabilityTheory Real
open SqrtDiffusion.Channel
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A bounded history weight may depend on the state and all prior noise.
The rare large marks are paid for by the original, unweighted exponential moment. -/
theorem rebuilt_mark_envelope {W B M D d q : ℝ} (w1 : 1≤W) (w2 : W≤exp (2*q))
    (b0 : 0≤B) (bd : B≤256*log M) (mp : 0<M) (d1 : 4096≤D) (scale : 256*(16*d+2*q)≤D) :
    W*(B+B^2/D) ≤ 6*D*W + 1024*(exp (-(16*d))*M) := by
  have dp : 0<D := by linarith
  have wp : 0≤W := by linarith
  by_cases h : B≤2*D
  · have pol : B^2/D≤4*D := (div_le_iff₀ dp).mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg b0 (mul_nonneg (by norm_num : (0:ℝ)≤2) dp.le))])
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h pol) wp,mul_nonneg (exp_pos (-(16*d))).le mp.le]
  · let x := B/512
    have xp : 0≤x := div_nonneg b0 (by norm_num)
    have e1 := Real.add_one_le_exp x
    have e2 := Real.pow_div_factorial_le_exp x xp 2
    norm_num [Nat.factorial] at e2
    have quad : B^2/D≤512*exp x := (div_le_iff₀ dp).mpr (by
      dsimp only [x] at e2 ⊢
      nlinarith only [e2,mul_le_mul_of_nonneg_left d1 (mul_nonneg (by norm_num : (0:ℝ)≤512) (exp_pos (B/512)).le)])
    have lin : B≤512*exp x := by dsimp only [x] at e1 ⊢;linarith only [e1]
    have tail : exp (2*q)*exp x ≤ exp (-(16*d))*M := by
      rw [←exp_add,←exp_log mp,←exp_add]
      apply exp_le_exp.mpr
      dsimp only [x]
      linarith only [bd,scale,lt_of_not_ge h]
    have wt := (mul_le_mul_of_nonneg_right w2 (exp_pos x).le).trans tail
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add lin quad) wp,wt,mul_nonneg dp.le wp]

/-- Concrete bound for any measurable nonnegative observable dominated by the
physical trace, absolute potential, and tilted mark. Applies on the same history
space for every bounded weight; no independence is needed. -/
theorem rebuilt_history_envelope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (π₀ : Measure E) [IsProbabilityMeasure π₀] {s u δ d q : ℝ} (hs : 0<s)
    (prec : s^2=1-(1/64:ℝ)) (hδ : 0<δ) (hu : u≤-log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d) (hq : 0≤q)
    (Z : Ω → E) (mz : Measurable Z) (law : P.map Z=outputLaw π₀ u)
    (W B : Ω → ℝ) (mw : Measurable W) (mb : Measurable B)
    (w1 : ∀ ω,1≤W ω) (w2 : ∀ ω,W ω≤exp (2*q)) (bp : ∀ ω,0≤B ω)
    (mark : ∀ ω,B ω≤256*log (posteriorThetaExponentialMoment π₀ u (Z ω))) :
    let D := 4096*(d+q)
    let X := fun ω ↦ W ω*(B ω+(B ω)^2/D)
    Integrable X P ∧ (∫ ω,X ω ∂P)≤7*D*(∫ ω,W ω ∂P) := by
  intro D X
  let M := posteriorThetaExponentialMoment π₀ u
  have mM := (measurable_posteriorThetaExponentialMoment π₀).comp
    (show Measurable (fun z : E ↦ (u,z)) from measurable_const.prodMk measurable_id)
  have iM : Integrable M (P.map Z) := law ▸ integrable_posteriorThetaExponentialMoment π₀ u
  have iZ : Integrable (fun ω ↦ M (Z ω)) P := iM.comp_measurable mz
  have mass : (∫ ω,M (Z ω) ∂P) ≤ exp (16*d) := by
    rw [←integral_map mz.aemeasurable (show AEStronglyMeasurable M (P.map Z) from mM.aestronglyMeasurable),law,
      integral_posteriorThetaExponentialMoment]
    exact (joint_theta_exp_le_intrinsic π₀ hδ hu).trans (exp_le_exp.mpr (by linarith only [hd]))
  have d0 := (one_le_intrinsicDimension (Fintype.card ι) δ π₀.support).trans hd
  have d1 : 4096≤D := by dsimp only [D];linarith only [d0,hq]
  have scale : 256*(16*d+2*q)≤D := by dsimp only [D];linarith only [hq]
  have wp ω := zero_le_one.trans (w1 ω)
  have iW : Integrable W P := (integrable_const (exp (2*q))).mono' mw.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (wp ω)).le.trans (w2 ω))
  have EW : 1≤∫ ω,W ω ∂P := by simpa using integral_mono (integrable_const (1:ℝ)) iW w1
  let k := exp (-(16*d))
  have bd ω : X ω ≤ 6*D*W ω+1024*(k*M (Z ω)) := by
    have h := rebuilt_intrinsic_mark π₀ hs prec u (Z ω)
    exact rebuilt_mark_envelope (w1 ω) (w2 ω) (bp ω) (mark ω)
      (lt_of_lt_of_le zero_lt_one h.1) d1 scale
  have iR := (iW.const_mul (6*D)).add ((iZ.const_mul k).const_mul 1024)
  have xp ω : 0≤X ω := mul_nonneg (wp ω) (add_nonneg (bp ω) (div_nonneg (sq_nonneg _) (by linarith only [d1])))
  have iX : Integrable X P := iR.mono' (mw.mul (mb.add ((mb.pow_const 2).div_const D))).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (xp ω)).le.trans (bd ω))
  refine ⟨iX,(integral_mono iX iR bd).trans ?_⟩
  change (∫ ω,6*D*W ω+1024*(k*M (Z ω)) ∂P)≤_
  rw [integral_add (iW.const_mul (6*D)) ((iZ.const_mul k).const_mul 1024),integral_const_mul,integral_const_mul,integral_const_mul]
  have unit : k*exp (16*d)=1 := by dsimp only [k];rw [←exp_add,neg_add_cancel,exp_zero]
  have sm := (mul_le_mul_of_nonneg_left mass (exp_pos _).le).trans_eq unit
  have big : 1024≤D*(∫ ω,W ω ∂P) := (show 1024≤D by linarith only [d1]).trans
    (le_mul_of_one_le_right (by linarith only [d1]) EW)
  linarith only [sm,big]

/-- Concrete bound for any measurable nonnegative observable dominated by the
physical trace, absolute potential, and tilted mark. Applies on the same history
space for every bounded weight; no independence is needed. -/
theorem rebuilt_history_mark {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (π₀ : Measure E) [IsProbabilityMeasure π₀] {s u δ d q : ℝ} (hs : 0<s)
    (prec : s^2=1-(1/64:ℝ)) (hδ : 0<δ) (hu : u≤-log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d) (hq : 0≤q)
    (Z : Ω → E) (mz : Measurable Z) (law : P.map Z=outputLaw π₀ u)
    (W B : Ω → ℝ) (mw : Measurable W) (mb : Measurable B)
    (w1 : ∀ ω,1≤W ω) (w2 : ∀ ω,W ω≤exp (2*q)) (bp : ∀ ω,0≤B ω)
    (mark : ∀ ω,B ω≤operatorTrace (posteriorCovariance π₀ u (Z ω))+
      |occupationPotential π₀ (1/64) s u (Z ω)|+rebuiltTiltTheta π₀ s u (Z ω)) :
    let D := 4096*(d+q)
    let X := fun ω ↦ W ω*(B ω+(B ω)^2/D)
    Integrable X P ∧ (∫ ω,X ω ∂P)≤7*D*(∫ ω,W ω ∂P) := by
  apply rebuilt_history_envelope P π₀ hs prec hδ hu hd hq Z mz law W B mw mb w1 w2 bp
  intro ω
  exact (mark ω).trans (rebuilt_intrinsic_mark π₀ hs prec u (Z ω)).2

end SqrtDiffusion.November
