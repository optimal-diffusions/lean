import SqrtDiffusion.November.PersistencePhysicalPathLaw

open MeasureTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Ordinary physical-clock variation of constants for additive continuous
noise. The finite-variation part carries the whole derivative. -/
theorem physical_weighted_endpoint {T η σ : ℝ} (hT : 0≤T) (z : E) (X w F g : ℝ → E)
    (cX : Continuous X) (cw : Continuous w) (cF : Continuous F) (cg : Continuous g) (w0 : w 0=0)
    (eq : ∀ t∈Icc 0 T,X t=z+σ • w t+∫ r in (0:ℝ)..t,F r-η • X r+g r) :
    X T=(exp (η*T))⁻¹ • (z+(∫ r in (0:ℝ)..T,exp (η*r) • F r)+
      (σ • (exp (η*T) • w T-w 0-η • ∫ r in (0:ℝ)..T,exp (η*r) • w r)+
        ∫ r in (0:ℝ)..T,exp (η*r) • g r)) := by
  let b := fun r => F r-η • X r+g r
  have cb : Continuous b := (cF.sub (cX.const_smul η)).add cg
  let y t := z+∫ r in (0:ℝ)..t,b r
  let e t := exp (η*t)
  have ce : Continuous e := by dsimp [e];fun_prop
  have hx t (ht : t∈Icc 0 T) : X t=y t+σ • w t := by rw [eq t ht];dsimp only [y,b];abel
  let v := fun t => e t • F t+e t • g t-(σ*η) • (e t • w t)
  have cv : Continuous v := ((ce.smul cF).add (ce.smul cg)).sub ((ce.smul cw).const_smul (σ*η))
  have der t (ht : t∈uIcc 0 T) : HasDerivAt (fun r => e r • y r) (v t) t := by
    have dy : HasDerivAt y (b t) t := (intervalIntegral.integral_hasDerivAt_right (cb.intervalIntegrable 0 t)
      cb.aestronglyMeasurable.stronglyMeasurableAtFilter cb.continuousAt).const_add z
    have de : HasDerivAt e (e t*η) t := by simpa [e] using ((hasDerivAt_id t).const_mul η).exp
    convert de.smul dy using 1
    dsimp only [v,b]
    rw [hx t (uIcc_of_le hT ▸ ht)]
    module
  have J := intervalIntegral.integral_eq_sub_of_hasDerivAt der (cv.intervalIntegrable 0 T)
  have fI : IntervalIntegrable (fun r => e r • F r) volume 0 T := (ce.smul cF).intervalIntegrable (μ:=volume) 0 T
  have gI : IntervalIntegrable (fun r => e r • g r) volume 0 T := (ce.smul cg).intervalIntegrable (μ:=volume) 0 T
  have wI : IntervalIntegrable (fun r => (σ*η) • (e r • w r)) volume 0 T := ((ce.smul cw).const_smul (σ*η)).intervalIntegrable 0 T
  change (∫ r in (0:ℝ)..T,(e r • F r+e r • g r)-(σ*η) • (e r • w r))=_ at J
  rw [intervalIntegral.integral_sub (fI.add gI) wI,intervalIntegral.integral_add fI gI,
    intervalIntegral.integral_smul,show y 0=z by simp [y],show e 0=1 by simp [e],one_smul] at J
  apply (smul_right_injective E (exp_ne_zero (η*T)))
  dsimp only
  rw [smul_inv_smul₀ (exp_ne_zero _),hx T ⟨hT,le_rfl⟩,smul_add,w0,sub_zero]
  change e T • y T+e T • σ • w T=_
  rw [eq_add_of_sub_eq J.symm]
  change _=z+(∫ r in (0:ℝ)..T,e r • F r)+(σ • (e T • w T-η • (∫ r in (0:ℝ)..T,e r • w r))+(∫ r in (0:ℝ)..T,e r • g r))
  module

theorem physical_force_primitive (π₀ : Measure E) [IsProbabilityMeasure π₀] {D H T η : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (s : ℝ) (z : E) (hT : 0≤T) (hH : T≤H) (he : η∈Icc 0 1) :
    let nn := hT.trans hH
    let v := (1-η)*T
    z+(∫ r in (0:ℝ)..T,exp (η*r) • persistenceForce π₀ hD hm s H η nn z r)=
      startFlow π₀ hD hm s H nn z v+guideClock η T • (exp v • posteriorMean π₀ s z) := by
  intro nn v
  let b := 1-η
  let c := startFlow π₀ hD hm s H nn z
  let m := posteriorMean π₀ s z
  let A := fun t => c (b*t)+(exp ((1+η)*t)-exp (b*t)) • m
  have cC : Continuous c := (forcingExtension (le_add_of_nonneg_right nn)
    (reverseSolutionPath π₀ hD hm (eta:=0) le_rfl (le_add_of_nonneg_right nn) (z,0))).continuous.comp
      (continuous_const.add continuous_id)
  have cA : Continuous A := by unfold A;fun_prop
  have F := continuous_persistenceForce π₀ hD hm s H η nn z
  have cv : Continuous (fun r => exp (η*r) • persistenceForce π₀ hD hm s H η nn z r) := by fun_prop
  have into : MapsTo (fun t => b*t) (Icc 0 T) (Icc 0 H) := fun t ht =>
    ⟨mul_nonneg (sub_nonneg.mpr he.2) ht.1,(mul_le_of_le_one_left ht.1 (sub_le_self _ he.1)).trans (ht.2.trans hH)⟩
  have der t (ht : t∈Icc 0 T) : HasDerivWithinAt A (exp (η*t) • persistenceForce π₀ hD hm s H η nn z t) (Icc 0 T) t := by
    have dc := (startFlow_deriv π₀ hD hm s H nn z (into ht)).scomp t
      (show HasDerivWithinAt (fun r : ℝ => b*r) b (Icc 0 T) t by simpa using ((hasDerivAt_id t).const_mul b).hasDerivWithinAt) into
    have da : ∀ k : ℝ,HasDerivAt (fun r => exp (k*r)) (exp (k*t)*k) t := fun k => by simpa using ((hasDerivAt_id t).const_mul k).exp
    have deriv := dc.add (((da (1+η)).sub (da b)).hasDerivWithinAt.smul_const m)
    convert deriv using 1
    all_goals try rfl
    dsimp only [persistenceForce]
    rw [show (1+η)*t=η*t+t by ring,exp_add]
    simp only [b,m,exp_neg,smul_add,smul_sub,smul_smul]
    field_simp
    module
  have J := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT cA.continuousOn
    (fun t ht => (hasDerivWithinAt_Ici_of_Icc ⟨ht.1.le,ht.2⟩ (der t ⟨ht.1.le,ht.2.le⟩)).mono Ioi_subset_Ici_self)
    (cv.intervalIntegrable 0 T)
  have init : c 0=z := by
    dsimp only [c,startFlow];rw [add_zero,forcingExtension_of_mem _ _ (show s∈Icc s (s+H) from ⟨le_rfl,by linarith⟩)]
    exact reverseSolutionPath_initial π₀ hD hm le_rfl _ (z,0)
  have az : A 0=z := by simp [A,init]
  rw [az] at J
  rw [J,add_sub_cancel]
  dsimp only [A,guideClock,v]
  rw [smul_smul]
  congr 2
  dsimp [b]
  rw [sub_one_mul,←exp_add]
  rw [show (1+η)*T=2*(η*T)+(1-η)*T by ring]

end SqrtDiffusion.November
