import SqrtDiffusion.November.RebuiltPrefixEnergy
import SqrtDiffusion.November.RebuiltIntrinsicGamma
import SqrtDiffusion.November.FrozenOccupationGamma
import SqrtDiffusion.Diffusion.ReverseSolutionPath

open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Fields evaluated at elapsed time. The physical constructor below fixes
every field to the original reverse SDE, including the potential and generator. -/
structure RebuiltOccupationFields (Ω : Type*) where
  speed : ℝ → Ω → ℝ
  trace : ℝ → Ω → ℝ
  potential : ℝ → Ω → ℝ
  tilted : ℝ → Ω → ℝ
  fisher : ℝ → Ω → ℝ
  generator : ℝ → Ω → ℝ
  envelope : ℝ → Ω → ℝ

def rebuiltPhysicalFields (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b) (s : ℝ) : RebuiltOccupationFields (E × VectorPath a b ι) :=
  let z := fun r p ↦ forcingExtension hab (reverseSolutionPath π₀ hD hm hη hab p) (a+r)
  { speed := fun r p ↦ sqrt (covarianceEnergy π₀ (a+r) (z r p))
    trace := fun r p ↦ operatorTrace (posteriorCovariance π₀ (a+r) (z r p))
    potential := fun r p ↦ occupationPotential π₀ (1/64) s (a+r) (z r p)
    tilted := fun r p ↦ rebuiltTiltTheta π₀ s (a+r) (z r p)
    fisher := fun r p ↦ posteriorFisherInformation π₀ (a+r) (z r p)
    generator := fun r p ↦ occupationGenerator π₀ η (1/64) s (a+r,z r p)
    envelope := fun r p ↦ 256*log (posteriorThetaExponentialMoment π₀ (a+r) (z r p)) }

namespace RebuiltOccupationFields
variable {Ω : Type*} (f : RebuiltOccupationFields Ω)

def weight (rate q t : ℝ) (p : Ω) := occupationWeight (fun r ↦ f.speed r p) rate q t
def slope (rate q t : ℝ) (p : Ω) :=
  if rate*(∫ r in 0..t,f.speed r p)<2*q then rate*f.weight rate q t p else 0
def drift (rate q t : ℝ) (p : Ω) :=
  f.weight rate q t p*f.generator t p + f.potential t p*f.slope rate q t p*f.speed t p

/-- The two physical suppliers, stated before any energy or terminal
estimate. The Fisher term is multiplied by (1−η)² as in the appendix. -/
structure PrefixDynamics [MeasurableSpace Ω] (P : Measure Ω) (η rate q D t : ℝ) : Prop where
  fisher_integrable : Integrable (fun y : ℝ × Ω ↦ f.weight rate q y.1 y.2*f.fisher y.1 y.2)
    ((volume.restrict (Ioc 0 t)).prod P)
  drift_integrable : Integrable (Function.uncurry (f.drift rate q)) ((volume.restrict (Ioc 0 t)).prod P)
  ito : (∫ y,Function.uncurry (f.drift rate q) y ∂(volume.restrict (Ioc 0 t)).prod P) =
    (∫ p,f.weight rate q t p*f.potential t p ∂P) - ∫ p,f.weight rate q 0 p*f.potential 0 p ∂P
  stein : (1-η)^2*(∫ y,f.weight rate q y.1 y.2*(f.speed y.1 y.2)^2 ∂(volume.restrict (Ioc 0 t)).prod P)/2-
    3*rate*q*D*(∫ p,f.weight rate q t p ∂P)/8 ≤
    (1-η)^2*(∫ y,f.weight rate q y.1 y.2*f.fisher y.1 y.2 ∂(volume.restrict (Ioc 0 t)).prod P)

end RebuiltOccupationFields

/-- A prefix applied to already constructed paths. All positive generator
terms and endpoint potential differences are derived from the same history
mark. No terminal moment or weighted covariance-energy estimate is supplied. -/
theorem rebuilt_prefix_from_dynamics {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : RebuiltOccupationFields Ω) {η rate q D t : ℝ}
    (hr : 0<rate) (hq : 0≤q) (hD : 1≤D) (ht : 0≤t) (small : rate*q≤1)
    (mf : Measurable (Function.uncurry f.speed)) (cf : ∀ p,Continuous (fun u ↦ f.speed u p))
    (mb : Measurable (Function.uncurry f.envelope))
    (rows : ∀ r ∈ Icc 0 t, ∀ p,
      0≤f.speed r p ∧ f.speed r p≤f.trace r p ∧ 0≤f.tilted r p ∧
      f.trace r p+|f.potential r p|+f.tilted r p≤f.envelope r p ∧
      f.potential r p≤f.trace r p/2 ∧
      f.generator r p≤ -(1-η)^2*f.fisher r p-η*(f.speed r p)^2+63*f.tilted r p)
    (mark : ∀ r ∈ Icc 0 t,
      let W := f.weight rate q r
      let B := f.envelope r
      let X := fun p ↦ W p*(B p+(B p)^2/D)
      Integrable X P ∧ (∫ p,X p ∂P)≤7*D*(∫ p,W p ∂P))
    (dyn : f.PrefixDynamics P η rate q D t) :
    let W := f.weight rate q
    let G := fun r ↦ ∫ p,W r p ∂P
    let energy := fun p ↦ ∫ r in 0..t,W r p*(f.speed r p)^2
    Integrable energy P ∧ (∫ p,energy p ∂P)≤200000000*D*(G t+(1+rate^2*D)*(∫ r in 0..t,G r)) := by
  intro W G energy
  let μ := (volume.restrict (Ioc 0 t)).prod P
  let B := f.envelope
  let X := fun r p ↦ W r p*(B r p+(B r p)^2/D)
  let e := fun y : ℝ × Ω ↦ W y.1 y.2*(f.speed y.1 y.2)^2
  let j := fun y : ℝ × Ω ↦ W y.1 y.2*f.fisher y.1 y.2
  let g := Function.uncurry (f.drift rate q)
  have dp : 0<D := lt_of_lt_of_le zero_lt_one hD
  have cw p : Continuous (fun r ↦ W r p) := continuous_occupationWeight _ (cf p) _ _
  have mw r : Measurable (W r) := ((measurable_const.mul (measurable_covariance_occupation f.speed mf r)).min measurable_const).exp
  have mw₂ : Measurable (Function.uncurry W) := measurable_uncurry_of_continuous_of_measurable cw mw
  have wp r p : 0≤W r p := (exp_pos _).le
  have wmax r p : W r p≤exp (2*q) := exp_le_exp.mpr (min_le_right _ _)
  have wmin r (h : r∈Icc 0 t) p : 1≤W r p := one_le_exp_iff.mpr <| le_min
    (mul_nonneg hr.le (intervalIntegral.integral_nonneg h.1 (fun u hu ↦
      (rows u ⟨hu.1,hu.2.trans h.2⟩ p).1))) (by positivity)
  have cg : Continuous G := continuous_of_dominated (fun r ↦ (mw r).aestronglyMeasurable)
    (fun r ↦ ae_of_all _ fun p ↦ (Real.norm_of_nonneg (wp r p)).le.trans (wmax r p))
    (integrable_const _) (ae_of_all _ cw)
  have gp r : 0≤G r := integral_nonneg (wp r)
  have iw r : Integrable (W r) P := (integrable_const (exp (2*q))).mono' (mw r).aestronglyMeasurable
    (ae_of_all _ fun p ↦ (Real.norm_of_nonneg (wp r p)).le.trans (wmax r p))
  have Tmem : ∀ᵐ r ∂volume.restrict (Ioc 0 t),r∈Icc 0 t :=
    (ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono fun _ h ↦ ⟨h.1.le,h.2⟩
  have PM : ∀ᵐ y ∂μ,y.1∈Icc 0 t := Measure.quasiMeasurePreserving_fst.ae Tmem
  have bx r (h : r∈Icc 0 t) p : 0≤B r p := by
    obtain ⟨hf,fh,ha,hm,-,-⟩ := rows r h p
    exact (add_nonneg (add_nonneg (hf.trans fh) (abs_nonneg _)) ha).trans hm
  have xp r (h : r∈Icc 0 t) p : 0≤X r p :=
    mul_nonneg (wp r p) (add_nonneg (bx r h p) (div_nonneg (sq_nonneg _) dp.le))
  have mX : Measurable (Function.uncurry X) := mw₂.mul (mb.add ((mb.pow_const 2).div_const D))
  obtain ⟨iX,xsum⟩ := rebuilt_spacetime_budget P t ht X mX (fun r ↦ 7*D*G r)
    ((cg.intervalIntegrable 0 t).const_mul _) xp mark
  rw [intervalIntegral.integral_const_mul] at xsum
  have eb y (mem : y.1∈Icc 0 t) : e y≤D*X y.1 y.2 := by
    obtain ⟨hf,fh,ha,hm,-,-⟩ := rows y.1 mem y.2
    have hh : f.speed y.1 y.2 ≤ B y.1 y.2 := by dsimp only [B];linarith only [fh,ha,hm,abs_nonneg (f.potential y.1 y.2)]
    have eq : (B y.1 y.2)^2/D*D=(B y.1 y.2)^2 := by field_simp
    dsimp only [e,X]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf hh 2) (wp y.1 y.2),
      congrArg (fun v : ℝ ↦ W y.1 y.2*v) eq,mul_nonneg (mul_nonneg dp.le (wp y.1 y.2)) (bx y.1 mem y.2)]
  have ep y : 0≤e y := mul_nonneg (wp _ _) (sq_nonneg _)
  have ie : Integrable e μ := (iX.const_mul D).mono' (mw₂.mul (mf.pow_const 2)).aestronglyMeasurable
    (PM.mono fun y h ↦ (Real.norm_of_nonneg (ep y)).le.trans (eb y h))
  have ij : Integrable j μ := dyn.fisher_integrable
  have ig : Integrable g μ := dyn.drift_integrable
  let k := 64*(1+rate^2*D)
  have drift : (∫ y,g y ∂μ)≤ -(1-η)^2*(∫ y,j y ∂μ)+(1/8-η)*(∫ y,e y ∂μ)+k*(∫ y,Function.uncurry X y ∂μ) := by
    rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,←integral_add (ij.const_mul _) (ie.const_mul _),
      ←integral_add (f := fun y ↦ -(1-η)^2*j y+(1/8-η)*e y) (g := fun y ↦ k*Function.uncurry X y) ((ij.const_mul _).add (ie.const_mul _)) (iX.const_mul _)]
    apply integral_mono_ae ig (((ij.const_mul _).add (ie.const_mul _)).add (iX.const_mul _))
    filter_upwards [PM] with y mem
    obtain ⟨hf,fh,ha,hB,vhalf,gen⟩ := rows y.1 mem y.2
    have β : 0≤f.slope rate q y.1 y.2 ∧ f.slope rate q y.1 y.2≤rate*W y.1 y.2 := by
      unfold RebuiltOccupationFields.slope
      split
      · exact ⟨mul_nonneg hr.le (wp _ _),le_rfl⟩
      · exact ⟨le_rfl,mul_nonneg hr.le (wp _ _)⟩
    exact rebuilt_generator_row (wp _ _) β.1 β.2 (hf.trans fh) hf ha hB vhalf dp gen
  have t0 : (0:ℝ)∈Icc 0 t := ⟨le_rfl,ht⟩
  have tt : t∈Icc 0 t := ⟨ht,le_rfl⟩
  have bound r (mem : r∈Icc 0 t) : |∫ p,W r p*f.potential r p ∂P|≤7*D*G r := by
    have row p : |W r p*f.potential r p|≤X r p := by
      obtain ⟨hf,fh,ha,b,-,-⟩ := rows r mem p
      rw [abs_mul,abs_of_nonneg (wp r p)]
      exact mul_le_mul_of_nonneg_left (show |f.potential r p|≤B r p+(B r p)^2/D by
        linarith only [hf,fh,ha,b,div_nonneg (sq_nonneg (B r p)) dp.le]) (wp r p)
    exact (abs_integral_le_integral_abs (μ := P)).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (mark r mem).1 (ae_of_all _ row)).trans (mark r mem).2)
  have g0 : G 0≤G t := integral_mono (iw 0) (iw t) (fun p ↦ by
    have h := wmin t tt p
    simpa only [W,RebuiltOccupationFields.weight,occupationWeight,intervalIntegral.integral_same,mul_zero,
      min_eq_left (show 0≤2*q by positivity),exp_zero] using h)
  have boundary : (∫ p,W 0 p*f.potential 0 p ∂P)-(∫ p,W t p*f.potential t p ∂P)≤14*D*G t := by
    linarith only [le_abs_self (∫ p,W 0 p*f.potential 0 p ∂P),neg_le_abs (∫ p,W t p*f.potential t p ∂P),
      bound 0 t0,bound t tt,mul_le_mul_of_nonneg_left g0 (show 0≤7*D by positivity)]
  have total := rebuilt_prefix_algebra (integral_nonneg ep) dp.le (gp t)
    (intervalIntegral.integral_nonneg ht (fun _ _ ↦ gp _)) small drift dyn.ito dyn.stein xsum boundary
  have intE : Integrable energy P := by
    simpa only [energy,intervalIntegral.integral_of_le ht] using ie.integral_prod_right
  refine ⟨intE,?_⟩
  have eq : (∫ p,energy p ∂P)=∫ y,e y ∂μ := by
    rw [integral_prod_symm e ie]
    simp only [energy,intervalIntegral.integral_of_le ht,e]
  exact eq.le.trans total

end SqrtDiffusion.November
