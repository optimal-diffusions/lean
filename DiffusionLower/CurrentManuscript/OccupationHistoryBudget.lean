import SqrtDiffusion.November.RebuiltPrefixEnergy

/-! Time integration of G45 derives every nonnegative energy and moment input of G47. -/
noncomputable section
open MeasureTheory Real Set
open SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
set_option maxHeartbeats 800000

theorem occupation_history_budget {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F H V Tilt : ℝ → Ω → ℝ)
    {t rate q D L : ℝ} (ht : 0≤t) (hr : 0≤rate) (hq : 0≤q) (hD : 0<D) (hL : 0≤L)
    (mF : Measurable (Function.uncurry F)) (mH : Measurable (Function.uncurry H))
    (mV : Measurable (Function.uncurry V)) (mTilt : Measurable (Function.uncurry Tilt))
    (cF : ∀ω,Continuous (fun u => F u ω))
    (hRows : ∀u∈Icc 0 t,∀ω,0≤F u ω ∧ F u ω≤H u ω ∧ 0≤Tilt u ω)
    (moments : ∀u∈Icc 0 t,
      let W := fun ω => occupationWeight (fun v => F v ω) rate (3*q/2) u
      let Y := fun ω => W ω*(|V u ω|+Tilt u ω+(H u ω)^2/D)
      Integrable Y P ∧ (∫ω,Y ω ∂P)≤L*D*(∫ω,W ω ∂P)) :
    let W := fun u ω => occupationWeight (fun v => F v ω) rate (3*q/2) u
    let g := fun u => ∫ω,W u ω ∂P
    let N := (volume.restrict (Ioc 0 t)).prod P
    Integrable (Function.uncurry (fun u ω => W u ω*(F u ω)^2)) N ∧
    Integrable (Function.uncurry (fun u ω => W u ω*Tilt u ω)) N ∧
    Integrable (Function.uncurry (fun u ω => W u ω*(H u ω)^2)) N ∧
    (∫p,W p.1 p.2*Tilt p.1 p.2 ∂N)+(∫p,W p.1 p.2*(H p.1 p.2)^2 ∂N)/D≤
      L*D*(∫u in (0:ℝ)..t,g u) ∧
    (∫ω,W 0 ω*V 0 ω ∂P)-(∫ω,W t ω*V t ω ∂P)≤2*L*D*g t := by
  intro W g N
  let Y := fun u ω => W u ω*(|V u ω|+Tilt u ω+(H u ω)^2/D)
  have ms u : Measurable (fun ω => ∫v in (0:ℝ)..u,F v ω) := measurable_covariance_occupation F mF u
  have mw u : Measurable (W u) := ((ms u).const_mul rate |>.min measurable_const).exp
  have cw ω : Continuous (fun u => W u ω) := continuous_occupationWeight _ (cF ω) _ _
  have mW : Measurable (Function.uncurry W) := measurable_uncurry_of_continuous_of_measurable cw mw
  have wp u ω : 0≤W u ω := (exp_pos _).le
  have wb u ω : W u ω≤exp (3*q) := by
    change exp (min _ (2*(3*q/2)))≤_
    rw [show 2*(3*q/2)=3*q by ring]
    exact exp_le_exp.2 (min_le_right _ _)
  have cg : Continuous g := continuous_of_dominated (fun u => (mw u).aestronglyMeasurable)
    (fun u => ae_of_all _ fun ω => (Real.norm_of_nonneg (wp u ω)).le.trans (wb u ω))
    (integrable_const _) (ae_of_all _ cw)
  have mAbs : Measurable (fun p : ℝ × Ω => |V p.1 p.2|) := by
    change Measurable (fun p => |Function.uncurry V p|)
    simpa only [Real.norm_eq_abs] using mV.norm
  have mY : Measurable (Function.uncurry Y) := mW.mul (mAbs.add mTilt |>.add ((mH.pow_const 2).div_const D))
  have yp u (hu : u∈Icc 0 t) ω : 0≤Y u ω := mul_nonneg (wp u ω)
    (add_nonneg (add_nonneg (abs_nonneg _) (hRows u hu ω).2.2) (div_nonneg (sq_nonneg _) hD.le))
  obtain ⟨iY,bY⟩ := rebuilt_spacetime_budget P t ht Y mY (fun u => L*D*g u)
    ((cg.intervalIntegrable 0 t).const_mul _) yp moments
  rw [intervalIntegral.integral_const_mul] at bY
  have timeMem : ∀ᵐp∂N,p.1∈Icc 0 t := Measure.quasiMeasurePreserving_fst.ae
    ((ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=t))).mono (fun _ h => ⟨h.1.le,h.2⟩))
  have hDomTilt u (hu : u∈Icc 0 t) ω : W u ω*Tilt u ω≤Y u ω := by
    apply mul_le_mul_of_nonneg_left _ (wp u ω)
    have hh := div_nonneg (sq_nonneg (H u ω)) hD.le
    linarith [abs_nonneg (V u ω)]
  have iTilt : Integrable (Function.uncurry (fun u ω => W u ω*Tilt u ω)) N :=
    iY.mono' (mW.mul mTilt).aestronglyMeasurable (timeMem.mono fun p hp =>
      (Real.norm_of_nonneg (mul_nonneg (wp _ _) (hRows _ hp _).2.2)).le.trans (hDomTilt _ hp _))
  have iHsq : Integrable (Function.uncurry (fun u ω => W u ω*(H u ω)^2)) N := by
    apply (iY.const_mul D).mono' (mW.mul (mH.pow_const 2)).aestronglyMeasurable
    filter_upwards [timeMem] with p hp
    change ‖W p.1 p.2*(H p.1 p.2)^2‖≤D*Y p.1 p.2
    rw [Real.norm_of_nonneg (mul_nonneg (wp _ _) (sq_nonneg _))]
    change W p.1 p.2*(H p.1 p.2)^2≤D*(W p.1 p.2*(|V p.1 p.2|+Tilt p.1 p.2+(H p.1 p.2)^2/D))
    have hh := mul_nonneg (wp p.1 p.2) (add_nonneg (abs_nonneg (V p.1 p.2)) (hRows p.1 hp p.2).2.2)
    have hEq : (H p.1 p.2)^2/D*D=(H p.1 p.2)^2 := by field_simp
    nlinarith only [mul_nonneg hD.le hh,congrArg (fun x => W p.1 p.2*x) hEq]
  have iEnergy : Integrable (Function.uncurry (fun u ω => W u ω*(F u ω)^2)) N := by
    apply iHsq.mono' (mW.mul (mF.pow_const 2)).aestronglyMeasurable
    filter_upwards [timeMem] with p hp
    change ‖W p.1 p.2*(F p.1 p.2)^2‖≤W p.1 p.2*(H p.1 p.2)^2
    rw [Real.norm_of_nonneg (mul_nonneg (wp _ _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hRows _ hp _).1 (hRows _ hp _).2.1 2) (wp _ _)
  have hMoment : (∫p,W p.1 p.2*Tilt p.1 p.2 ∂N)+(∫p,W p.1 p.2*(H p.1 p.2)^2 ∂N)/D≤L*D*(∫u in (0:ℝ)..t,g u) := by
    have hi := iTilt.add (iHsq.div_const D)
    have hh := integral_mono_ae hi iY (timeMem.mono fun p _ => by
      change W p.1 p.2*Tilt p.1 p.2+(W p.1 p.2*(H p.1 p.2)^2)/D≤Y p.1 p.2
      rw [show W p.1 p.2*Tilt p.1 p.2+(W p.1 p.2*(H p.1 p.2)^2)/D=
        W p.1 p.2*(Tilt p.1 p.2+(H p.1 p.2)^2/D) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg (V p.1 p.2)]) (wp _ _))
    change (∫p,(Function.uncurry (fun u ω => W u ω*Tilt u ω) p+
      Function.uncurry (fun u ω => W u ω*(H u ω)^2) p/D) ∂N)≤_ at hh
    rw [integral_add (f:=Function.uncurry (fun u ω => W u ω*Tilt u ω))
      (g:=fun p => Function.uncurry (fun u ω => W u ω*(H u ω)^2) p/D)
      iTilt (iHsq.div_const D),integral_div] at hh
    exact hh.trans bY
  have bound u (hu : u∈Icc 0 t) : |∫ω,W u ω*V u ω ∂P|≤L*D*g u := by
    apply (abs_integral_le_integral_abs (μ:=P)).trans
    apply (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (moments u hu).1
      (ae_of_all _ fun ω => ?_)).trans (moments u hu).2
    change |W u ω*V u ω|≤W u ω*(|V u ω|+Tilt u ω+(H u ω)^2/D)
    rw [abs_mul,abs_of_nonneg (wp u ω)]
    apply mul_le_mul_of_nonneg_left _ (wp u ω)
    have hh := div_nonneg (sq_nonneg (H u ω)) hD.le
    linarith only [hh,(hRows u hu ω).2.2]
  have iw u : Integrable (W u) P := .of_bound (mw u).aestronglyMeasurable (exp (3*q))
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (wp u ω)).le.trans (wb u ω))
  have hMono : g 0≤g t := integral_mono (iw 0) (iw t) (fun ω => by
    have hPos : 1≤W t ω := one_le_exp_iff.2 (le_min
      (mul_nonneg hr (intervalIntegral.integral_nonneg ht (fun u hu => (hRows u hu ω).1))) (by positivity))
    simpa only [W,occupationWeight,intervalIntegral.integral_same,mul_zero,
      min_eq_left (by positivity : 0≤2*(3*q/2)),exp_zero] using hPos)
  refine ⟨iEnergy,iTilt,iHsq,hMoment,?_⟩
  have hScale := mul_le_mul_of_nonneg_left hMono (mul_nonneg hL hD.le)
  nlinarith only [bound 0 ⟨le_rfl,ht⟩,bound t ⟨ht,le_rfl⟩,hScale,
    le_abs_self (∫ω,W 0 ω*V 0 ω ∂P),neg_le_abs (∫ω,W t ω*V t ω ∂P)]

end DiffusionLower.CurrentManuscript
