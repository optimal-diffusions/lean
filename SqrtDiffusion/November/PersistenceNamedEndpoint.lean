import SqrtDiffusion.November.PersistencePhysicalFactor
import SqrtDiffusion.November.PersistencePhysicalControl

open MeasureTheory ProbabilityTheory Real Set Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
set_option maxHeartbeats 1400000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The covariance event under the named physical exact-score clipped law,
with no assumed coupling, SDE, existence or likelihood premise. -/
theorem persistencePR_endpoint_high (π₀ : Measure E) [IsProbabilityMeasure π₀] {D s H T η R p K : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (hT : 0<T)
    (hH : T≤H) (he : 0<η) (he1 : η≤1) (hR : 0≤R) (hp : 0≤p) (z : E)
    (budget : (1+2*p)*(T*R^2/(2*η))≤1) :
    let nn := hT.le.trans hH
    let high := {x | K<sqrt (covarianceEnergy π₀ (s+T) x)}
    (persistencePR π₀ hD hm s H η R T nn hR hT.le z).map (fun x => x ⟨T,hT.le,le_rfl⟩) high ≤
      windowExp 1*(regularStartAffineEndpoint π₀ hD hm s H nn η T z) high+windowExp (-p) := by
  intro nn high
  let label := Measure.dirac ()
  let P := label.prod (vectorPathLaw hT.le ι)
  let dat := physicalClipFieldData π₀ hD hm s H η R T nn hR z
  let σ := sqrt (2*η)
  let S := (persistenceSolve hT.le dat) ∘ persistenceNoisePath hT.le z σ
  let x := fun t (w : Unit × VectorPath 0 T ι) => forcingExtension hT.le (S w.2) t
  let B := fun (w : Unit × VectorPath 0 T ι) => forcingIncrement hT.le w.2
  let F := persistenceForce π₀ hD hm s H η nn z
  let g := fun t (w : Unit × VectorPath 0 T ι) => persistenceClipField π₀ hD hm s H η R nn z t (x t w)
  let dec := persistenceDecode π₀ hD hm s H η nn z T
  have ms : Measurable S := (persistenceSolve hT.le dat).measurable.comp (measurable_persistenceNoisePath hT.le z σ)
  have mX (t : Icc 0 T) : Measurable[brownianHistoryFiltration hT.le t] (x t) := by
    simpa only [x,forcingExtension_of_mem _ _ t.2,S,Function.comp_apply] using
      persistenceSolve_brownian_adapted (U:=Unit) hT.le dat z σ t
  have joint := (contDiff_posteriorMean_joint π₀).continuous
  have mf (t : Icc 0 T) : Measurable[brownianHistoryFiltration hT.le t] (g t) := by
    have c : Continuous (persistenceClipField π₀ hD hm s H η R nn z t) :=
      (continuous_windowClip hR).comp (((joint.comp (continuous_const.prodMk continuous_id)).const_smul (1+η)).sub continuous_const)
    exact c.measurable.comp (mX t)
  have cx w : Continuous (fun t => x t w) := (forcingExtension hT.le (S w.2)).continuous
  have cF := continuous_persistenceForce π₀ hD hm s H η nn z
  have cg w : Continuous (fun t => g t w) :=
    (continuous_windowClip hR).comp (((joint.comp ((continuous_const.add continuous_id).prodMk (cx w))).const_smul (1+η)).sub cF)
  have cap t (_ : t∈Icc 0 T) w : ‖g t w‖≤R := (windowClip_norm hR _).trans_le (min_le_left _ _)
  let Y w := σ • physicalNoiseFunctional η T (B w)+∫ r in (0:ℝ)..T,exp (η*r) • g r w
  have state w : x T w=dec (Y w) := by
    have eq (t : ℝ) (ht : t∈Icc 0 T) : x t w=z+σ • B w t+∫ r in (0:ℝ)..t,F r-η • x r w+g r w := by
      have h := persistenceSolve_equation hT.le dat (persistenceNoisePath hT.le z σ w.2) ⟨t,ht⟩
      change forcingExtension hT.le (S w.2) t=_
      rw [forcingExtension_of_mem _ _ ht]
      simpa [S,x,F,g,persistencePhysicalDrift,persistenceNoisePath,B,forcingIncrement_apply,forcingExtension_of_mem _ _ ht,
        forcingExtension_of_mem _ _ (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,hT.le⟩)] using h
    have fact := physical_weighted_endpoint hT.le z (fun t => x t w) (B w) F (fun t => g t w)
      (cx w) (B w).continuous cF (cg w) (forcingIncrement_left _ _) eq
    have det := physical_force_primitive π₀ hD hm s z hT.le hH ⟨he.le,he1⟩
    dsimp only at det
    change z+(∫ r in (0:ℝ)..T,exp (η*r) • F r)=_ at det
    rw [det] at fact
    exact fact
  let φ := high.indicator (fun _ => (1:ℝ≥0∞))
  have op : IsOpen high := isOpen_persistence_high π₀ (memLp_prior_of_nn_moment π₀ hm) _ _
  have mφ : Measurable φ := measurable_const.indicator op.measurableSet
  have cdec : Continuous dec := by unfold dec persistenceDecode;fun_prop
  let A := dec ⁻¹' high
  have oA : IsOpen A := op.preimage cdec
  have bd := physical_gaussian_control_open he hT hp hR label g mf cap cg budget A oA
  have idφ y : A.indicator (fun _ => (1:ℝ≥0∞)) y=φ (dec y) := by
    classical
    by_cases h : dec y∈high <;> simp [A,φ,h]
  dsimp only at bd
  simp_rw [idφ] at bd
  change (∫⁻ w,φ (dec (Y w)) ∂P)≤_ at bd
  simp_rw [←state] at bd
  have deq n : dec (sqrt (guideClock η T) • n)=(exp (η*T))⁻¹ •
      (startFlow π₀ hD hm s H nn z ((1-η)*T)+((exp (η*T))^2-1) • (exp ((1-η)*T) • posteriorMean π₀ s z)+sqrt ((exp (η*T))^2-1) • n) := by
    simp [dec,persistenceDecode,guideClock,two_mul,exp_add,pow_two]
  have ref : (∫⁻ y,φ y ∂regularStartAffineEndpoint π₀ hD hm s H nn η T z)=∫⁻ n,φ (dec (sqrt (guideClock η T) • n)) ∂stdGaussian E := by
    rw [regularStartAffineEndpoint,lintegral_map mφ (by fun_prop)]
    simp_rw [deq]
  rw [←ref] at bd
  let last : Icc 0 T := ⟨T,hT.le,le_rfl⟩
  have law : P.map (x T)=(persistencePR π₀ hD hm s H η R T nn hR hT.le z).map (fun w => w last) := by
    have Xid : x T=(fun w : VectorPath 0 T ι => w last) ∘ S ∘ Prod.snd := funext fun w =>
      forcingExtension_of_mem hT.le (S w.2) last.2
    rw [Xid,←Measure.map_map (ContinuousMap.measurable_eval _) (ms.comp measurable_snd),
      ←Measure.map_map ms measurable_snd]
    simp only [P,Measure.map_snd_prod,measure_univ,one_smul]
    rfl
  have mxt : Measurable (x T) := (mX last).mono ((brownianHistoryFiltration hT.le).le _) le_rfl
  have l := lintegral_map (μ:=P) mφ mxt
  rw [law] at l
  have result := l.le.trans bd
  simpa only [φ,lintegral_indicator op.measurableSet,lintegral_const,one_mul,Measure.restrict_apply_univ] using result

/-- Exact scheduled energy calculation for the persistence lag
h=4σ_h/L, σ_h=c_h/(4p), ε_h=2√(ησ_h/h), R_h=Cclip ε_h. -/
theorem persistence_schedule_energy {p ch L η C T : ℝ} (hp : 1≤p) (hc : 0<ch) (hL : 0<L)
    (he : 0<η) (hC : 0≤C) :
    let sh := ch/(4*p)
    let h := 4*sh/L
    let R := C*(2*sqrt (η*sh/h))
    T≤h → 3*ch*C^2≤2 → 0≤R ∧ (1+2*p)*(T*R^2/(2*η))≤1 := by
  intro sh h R lag small
  have pp : 0<p := lt_of_lt_of_le zero_lt_one hp
  have sp : 0<sh := by dsimp [sh];positivity
  have hh : 0<h := by dsimp [h];positivity
  have energy : R^2=4*C^2*(η*sh/h) := by
    dsimp [R];rw [mul_pow,mul_pow,sq_sqrt (by positivity)];ring
  have exactH : h*R^2/(2*η)=ch*C^2/(2*p) := by rw [energy];dsimp [sh];field_simp
  have nn : 0≤R := by dsimp [R];positivity
  refine ⟨nn,?_⟩
  have bound : (1+2*p)*(T*R^2/(2*η))≤(1+2*p)*(h*R^2/(2*η)) := by gcongr
  apply bound.trans
  rw [exactH]
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0<2*p)).mpr
  have hp' : 1+2*p≤3*p := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right hp' (mul_nonneg hc.le (sq_nonneg C)),mul_le_mul_of_nonneg_right small pp.le]

end SqrtDiffusion.November
