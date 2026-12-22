import DiffusionLower.CurrentManuscript.OccupationStoppedMass
import SqrtDiffusion.November.StoppedEnergyExpectation

/-! The first G46 inequality, retaining 4, lambda squared, and the stopped occupation. -/
noncomputable section
open MeasureTheory Real Set
open SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
set_option maxHeartbeats 800000

theorem occupation_stopped_first_inequality {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F Q G : ℝ → Ω → ℝ)
    {t rate q D : ℝ} (ht : 0≤t) (hr : 0<rate) (hq : 0≤q)
    (mF : Measurable (Function.uncurry F)) (cF : ∀ω,Continuous (fun u => F u ω))
    (hF : ∀u∈Icc 0 t,∀ω,0≤F u ω)
    (mQ : Measurable (Function.uncurry Q)) (cQ : ∀ω,Continuous (fun u => Q u ω))
    (hQ : ∀u∈Icc 0 t,∀ω,0≤Q u ω)
    (hPrefix : ∀ω r,r∈Icc 0 t → (∫u in (0:ℝ)..r,Q u ω)≤4*(∫u in (0:ℝ)..r,G u ω))
    (iF : Integrable (Function.uncurry F) ((volume.restrict (uIoc 0 t)).prod P))
    (iG : Integrable (Function.uncurry G) ((volume.restrict (uIoc 0 t)).prod P))
    (hTest : ∀u∈Icc 0 t,∀V : Ω → ℝ,Measurable V → (∀ω,0≤V ω) →
      (∀ω,V ω≤exp (3*q)) → (∫ω,V ω*G u ω ∂P)≤D*(∫ω,V ω*F u ω ∂P)+1) :
    let S := fun u ω => ∫v in (0:ℝ)..u,F v ω
    let W := fun u ω => occupationWeight (fun v => F v ω) rate (3*q/2) u
    let slope := fun u ω => if rate*S u ω<3*q then rate^2*W u ω else 0
    Integrable (Function.uncurry (fun u ω => slope u ω*Q u ω))
      ((volume.restrict (uIoc 0 t)).prod P) ∧
      (∫ω,(∫u in (0:ℝ)..t,slope u ω*Q u ω) ∂P)≤
        4*rate^2*(D*(∫ω,W t ω*min (S t ω) (3*q/rate) ∂P)+t) := by
  intro S W slope
  let T := volume.restrict (uIoc 0 t)
  let M := T.prod P
  let A := fun u ω => rate*S u ω
  let mark := fun u ω => if A u ω≤3*q then W t ω else 0
  have Am : Measurable (Function.uncurry A) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro ω
      exact continuous_const.mul
        (intervalIntegral.differentiable_integral_of_continuous (a:=(0:ℝ)) (cF ω)).continuous
    · intro u
      exact measurable_const.mul (measurable_covariance_occupation F mF u)
  have Wm : Measurable (Function.uncurry W) := (Am.min measurable_const).exp
  have markM : Measurable (Function.uncurry mark) := Measurable.ite
    (measurableSet_le Am measurable_const) ((Wm.comp measurable_prodMk_left).comp measurable_snd) measurable_const
  have slopeM : Measurable (Function.uncurry slope) := Measurable.ite
    (measurableSet_lt Am measurable_const) (measurable_const.mul Wm) measurable_const
  have wp u ω : 0≤W u ω := (exp_pos _).le
  have wb u ω : W u ω≤exp (3*q) := by
    change exp (min _ (2*(3*q/2)))≤_
    rw [show 2*(3*q/2)=3*q by ring]
    exact exp_le_exp.2 (min_le_right _ _)
  have mp u ω : 0≤mark u ω := by dsimp [mark]; split <;> first | exact wp .. | exact le_rfl
  have mb u ω : mark u ω≤exp (3*q) := by dsimp [mark]; split <;> first | exact wb .. | positivity
  have iQ := integrated_domination_integrable P Q (fun u ω => 4*G u ω) ht mQ cQ hQ
    (fun ω => by simpa only [intervalIntegral.integral_const_mul] using hPrefix ω t ⟨ht,le_rfl⟩)
    (iG.const_mul 4)
  have iSlope : Integrable (Function.uncurry (fun u ω => slope u ω*Q u ω)) M :=
    iQ.bdd_mul (c:=rate^2*exp (3*q)) slopeM.aestronglyMeasurable (ae_of_all _ fun p => by
      dsimp [slope]; split
      · rw [abs_of_nonneg (mul_nonneg (sq_nonneg rate) (wp ..))]
        exact mul_le_mul_of_nonneg_left (wb ..) (sq_nonneg rate)
      · simp; positivity)
  have iMG : Integrable (Function.uncurry (fun u ω => mark u ω*G u ω)) M :=
    iG.bdd_mul markM.aestronglyMeasurable (ae_of_all _ fun p =>
      (Real.norm_of_nonneg (mp ..)).le.trans (mb ..))
  have iMF : Integrable (Function.uncurry (fun u ω => mark u ω*F u ω)) M :=
    iF.bdd_mul markM.aestronglyMeasurable (ae_of_all _ fun p =>
      (Real.norm_of_nonneg (mp ..)).le.trans (mb ..))
  have iInner {Y : ℝ → Ω → ℝ} (hi : Integrable (Function.uncurry Y) M) :
      Integrable (fun ω => ∫u in (0:ℝ)..t,Y u ω) P := by
    simpa only [M,T,Function.uncurry,uIoc_of_le ht,intervalIntegral.integral_of_le ht] using hi.integral_prod_right
  have hPath ω : (∫u in (0:ℝ)..t,slope u ω*Q u ω)≤
      4*rate^2*(∫u in (0:ℝ)..t,mark u ω*G u ω) := by
    have hh := (stopped_energy_path (fun u => F u ω) (fun u => Q u ω) (fun u => 4*G u ω)
      ht hr (by positivity : 0≤3*q/2) (cF ω) (fun u hu => hF u hu ω)
      (cQ ω) (fun u hu => hQ u hu ω) (fun r hr' => by
        simpa only [intervalIntegral.integral_const_mul] using hPrefix ω r hr')).1
    simp only [show 2*(3*q/2)=3*q by ring] at hh
    have hEq : (fun u => mark u ω*(4*G u ω))=(fun u => 4*(mark u ω*G u ω)) := by funext u; ring
    change _≤rate^2*(∫u in (0:ℝ)..t,mark u ω*(4*G u ω)) at hh
    rw [hEq,intervalIntegral.integral_const_mul] at hh
    exact hh.trans_eq (by ring)
  have hMass ω : (∫u in (0:ℝ)..t,mark u ω*F u ω)=W t ω*min (S t ω) (3*q/rate) := by
    obtain ⟨r,_,hMass,hPrefix'⟩ := occupation_stopped_prefix_mass (fun u => F u ω) (cF ω) ht hr hq
      (fun u hu => hF u hu ω)
    calc
      _ = ∫u in (0:ℝ)..t,if rate*S u ω≤3*q then W t ω*F u ω else 0 := by
        apply intervalIntegral.integral_congr
        intro u _
        dsimp [mark,A]
        split <;> simp
      _ = ∫u in (0:ℝ)..r,W t ω*F u ω := hPrefix' _
      _ = _ := by rw [intervalIntegral.integral_const_mul,hMass]
  have hLeft := integral_mono (iInner iSlope) ((iInner iMG).const_mul (4*rate^2)) hPath
  rw [integral_const_mul] at hLeft
  have hRows := intervalIntegral.integral_mono_on ht
    (intervalIntegrable_iff.2 iMG.integral_prod_left)
    (((intervalIntegrable_iff.2 iMF.integral_prod_left).const_mul D).add intervalIntegrable_const)
    (fun u hu => hTest u hu (mark u) (markM.comp measurable_prodMk_left) (mp u) (mb u))
  rw [intervalIntegral.integral_add ((intervalIntegrable_iff.2 iMF.integral_prod_left).const_mul D)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hRows
  simp only [Function.uncurry] at hRows
  rw [intervalIntegral_integral_swap iMG,intervalIntegral_integral_swap iMF] at hRows
  simp only [sub_zero,smul_eq_mul,mul_one] at hRows
  simp_rw [hMass] at hRows
  exact ⟨iSlope,hLeft.trans (mul_le_mul_of_nonneg_left hRows (by positivity))⟩

end DiffusionLower.CurrentManuscript
