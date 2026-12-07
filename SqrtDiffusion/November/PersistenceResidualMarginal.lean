import SqrtDiffusion.November.PersistenceResidualGaussian

open MeasureTheory ProbabilityTheory Real Set Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Every fixed positive lag of the named physical zero-feedback guide has
the exact affine Gaussian marginal of the posterior perturbation formula. -/
theorem persistence_zero_affine_marginal (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H η T : ℝ} (hD : 0≤D) (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hT : 0<T) (lag : T≤H) (he : 0<η) (he1 : η≤1) (z : E) :
    let nn := hT.le.trans lag
    (persistencePR π₀ hD hm s H η 0 H nn le_rfl nn z).map (fun w => forcingExtension nn w T)=
      regularStartAffineEndpoint π₀ hD hm s H nn η T z := by
  intro nn
  let label := Measure.dirac ()
  let P := label.prod (vectorPathLaw hT.le ι)
  let dat := physicalClipFieldData π₀ hD hm s H η 0 T nn le_rfl z
  let σ := sqrt (2*η)
  let S := (persistenceSolve hT.le dat) ∘ persistenceNoisePath hT.le z σ
  let x := fun t (w : Unit × VectorPath 0 T ι) => forcingExtension hT.le (S w.2) t
  let B := fun (w : Unit × VectorPath 0 T ι) => forcingIncrement hT.le w.2
  let F := persistenceForce π₀ hD hm s H η nn z
  let g := fun t (w : Unit × VectorPath 0 T ι) => persistenceClipField π₀ hD hm s H η 0 nn z t (x t w)
  let dec := persistenceDecode π₀ hD hm s H η nn z T
  have ms : Measurable S := (persistenceSolve hT.le dat).measurable.comp (measurable_persistenceNoisePath hT.le z σ)
  have cx w : Continuous (fun t => x t w) := (forcingExtension hT.le (S w.2)).continuous
  have cF := continuous_persistenceForce π₀ hD hm s H η nn z
  have g0 t w : g t w=0 := by simp [g,persistenceClipField,windowClip]
  let Y (w : Unit × VectorPath 0 T ι) := σ • physicalNoiseFunctional η T (B w)
  have state w : x T w=dec (Y w) := by
    have eq (t : ℝ) (ht : t∈Icc 0 T) : x t w=z+σ • B w t+∫ r in (0:ℝ)..t,F r-η • x r w+g r w := by
      have h := persistenceSolve_equation hT.le dat (persistenceNoisePath hT.le z σ w.2) ⟨t,ht⟩
      change forcingExtension hT.le (S w.2) t=_
      rw [forcingExtension_of_mem _ _ ht]
      simpa [S,x,F,g,persistencePhysicalDrift,persistenceNoisePath,B,forcingIncrement_apply,forcingExtension_of_mem _ _ ht,
        forcingExtension_of_mem _ _ (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,hT.le⟩)] using h
    have fact := physical_weighted_endpoint hT.le z (fun t => x t w) (B w) F (fun t => g t w)
      (cx w) (B w).continuous cF (by simpa only [g0] using (continuous_const : Continuous (fun _ : ℝ => (0:E)))) (forcingIncrement_left _ _) eq
    have det := physical_force_primitive π₀ hD hm s z hT.le lag ⟨he.le,he1⟩
    dsimp only at det
    change z+(∫ r in (0:ℝ)..T,exp (η*r) • F r)=_ at det
    rw [det] at fact
    simpa only [dec,Y,persistenceDecode,physicalNoiseFunctional,g0,smul_zero,intervalIntegral.integral_zero,add_zero,add_assoc] using fact
  let last : Icc 0 T := ⟨T,hT.le,le_rfl⟩
  have law : P.map (x T)=(persistencePR π₀ hD hm s H η 0 T nn le_rfl hT.le z).map (fun w => w last) := by
    have Xid : x T=(fun w : VectorPath 0 T ι => w last) ∘ S ∘ Prod.snd := funext fun w =>
      forcingExtension_of_mem hT.le (S w.2) last.2
    rw [Xid,←Measure.map_map (ContinuousMap.measurable_eval _) (ms.comp measurable_snd),
      ←Measure.map_map ms measurable_snd]
    simp only [P,Measure.map_snd_prod,measure_univ,one_smul]
    rfl
  have ylaw : P.map Y=(stdGaussian E).map (fun g => sqrt (guideClock η T) • g) :=
    (persistence_weighted_noise_law hT he label).2
  have my : Measurable Y := (persistence_weighted_noise_law hT he label).1
  have cd : Measurable dec := by unfold dec persistenceDecode;fun_prop
  have e : x T=dec ∘ Y := funext state
  have trunc := persistenceWeakLaw_past hT.le lag (physicalClipFieldData π₀ hD hm s H η 0 H nn le_rfl z) z σ
  let ev := fun w : VectorPath 0 T ι => w last
  have e0 : (fun w : VectorPath 0 H ι => forcingExtension nn w T)=ev ∘ vectorPast lag :=
    funext fun w => forcingExtension_of_mem _ _ ⟨hT.le,lag⟩
  rw [e0,←Measure.map_map (ContinuousMap.measurable_eval _) (measurable_vectorPast lag)]
  change ((persistenceWeakLaw _ _ _ _).map (vectorPast lag)).map ev=_
  rw [trunc]
  change (persistencePR π₀ hD hm s H η 0 T nn le_rfl hT.le z).map (fun w => w last)=_
  rw [←law,e,←Measure.map_map cd my,ylaw,
    Measure.map_map cd (by fun_prop : Measurable (fun g : E => sqrt (guideClock η T) • g))]
  unfold regularStartAffineEndpoint
  congr 1
  funext g
  simp [dec,persistenceDecode,guideClock,two_mul,exp_add,pow_two]

end SqrtDiffusion.November
