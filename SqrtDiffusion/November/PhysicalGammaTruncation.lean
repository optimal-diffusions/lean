import SqrtDiffusion.November.PhysicalOccupationGamma
open MeasureTheory ProbabilityTheory Set Real Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal NNReal InnerProductSpace Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Conditional fourth moment in the manuscript's truncation test. -/
def physicalGammaTail (π₀ : Measure E) [IsProbabilityMeasure π₀] (D u : ℝ) (z : E) : ℝ :=
  ∫ x, if D<‖posteriorFluctuation π₀ u z x‖^2 then ‖posteriorFluctuation π₀ u z x‖^4 else 0 ∂posterior π₀ u z

set_option maxHeartbeats 700000 in
theorem physical_gamma_deterministic_test {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (u D q : ℝ) (hD : 0≤D) (Z : Ω → E) (mz : Measurable Z) (law : P.map Z=outputLaw π₀ u)
    (W : Ω → ℝ) (mw : Measurable W) (hp : ∀ p,0≤W p) (hb : ∀ p,W p≤exp (2*q)) :
    let F := fun p ↦ sqrt (covarianceEnergy π₀ u (Z p))
    let G := fun p ↦ physicalOccupationGamma π₀ u (Z p)
    (∫ p,W p*G p ∂P)≤D*(∫ p,W p*F p ∂P)+exp (2*q)*(∫ z,physicalGammaTail π₀ D u z ∂outputLaw π₀ u) := by
  intro F G
  let Q := outputLaw π₀ u
  let R := physicalGammaTail π₀ D u
  have mU := (measurable_posteriorFluctuation π₀).norm
  have mRj := measurable_posterior_integral π₀
    (f := fun p : (ℝ × E) × E ↦ if D<‖posteriorFluctuation π₀ p.1.1 p.1.2 p.2‖^2 then ‖posteriorFluctuation π₀ p.1.1 p.1.2 p.2‖^4 else 0)
    (Measurable.ite (measurableSet_lt measurable_const (mU.pow_const 2)) (mU.pow_const 4) measurable_const)
  have pr : Measurable (fun z : E ↦ (u,z)) := measurable_const.prodMk measurable_id
  have mR := mRj.comp pr
  have rp z : 0≤R z := integral_nonneg fun x ↦ by split <;> positivity
  have iR : Integrable R Q := by
    apply (integrable_posterior_fluctuation_moment π₀ u 4).mono' mR.aestronglyMeasurable
    refine ae_of_all _ fun z ↦ (Real.norm_of_nonneg (rp z)).le.trans ?_
    let U := posteriorFluctuation π₀ u z
    have m : Measurable U := by unfold U posteriorFluctuation;fun_prop
    have it := (memLp_posteriorFluctuation π₀ u z 4).integrable_norm_pow'
    apply integral_mono (it.indicator (measurableSet_lt measurable_const (m.norm.pow_const 2))) it
    intro x
    change (if D<‖U x‖^2 then ‖U x‖^4 else 0)≤‖U x‖^4
    split <;> first | exact le_rfl | positivity
  have iFQ : Integrable (fun z ↦ sqrt (covarianceEnergy π₀ u z)) Q := by
    apply ((integrable_const 1).add (integrable_covarianceEnergy π₀ u)).mono'
      ((occupation_continuous_F π₀ h₂).measurable.comp pr).aestronglyMeasurable
    exact ae_of_all _ fun z ↦ (Real.norm_of_nonneg (sqrt_nonneg _)).le.trans (by
      change sqrt (covarianceEnergy π₀ u z)≤1+covarianceEnergy π₀ u z
      have s := sq_sqrt (covarianceEnergy_nonneg π₀ u z);nlinarith [sq_nonneg (sqrt (covarianceEnergy π₀ u z)-1)])
  have ga := physical_gamma_moments π₀ h₂
  have iGQ : Integrable (physicalOccupationGamma π₀ u) Q := ((integrable_posterior_noise_moment π₀ u 4).const_mul 32).mono'
    (ga.1.comp pr).aestronglyMeasurable (ae_of_all _ fun z ↦ (Real.norm_of_nonneg (ga.2.1 u z).1).le.trans (ga.2.1 u z).2)
  change P.map Z=Q at law
  rw [←law] at iR iFQ iGQ
  have bw : ∀ᵐ p ∂P,‖W p‖≤exp (2*q) := ae_of_all _ fun p ↦ (Real.norm_of_nonneg (hp p)).le.trans (hb p)
  have wf := (iFQ.comp_measurable mz).bdd_mul mw.aestronglyMeasurable bw
  have wg := (iGQ.comp_measurable mz).bdd_mul mw.aestronglyMeasurable bw
  have rt := (iR.comp_measurable mz).const_mul (exp (2*q))
  have e : (∫ p,R (Z p) ∂P)=∫ z,R z ∂Q := by rw [←law];exact (integral_map (f := R) mz.aemeasurable (show Measurable R from mR).aestronglyMeasurable).symm
  change Integrable (fun p ↦ W p*F p) P at wf
  change Integrable (fun p ↦ exp (2*q)*R (Z p)) P at rt
  rw [←e,←integral_const_mul,←integral_const_mul,←integral_add (wf.const_mul D) rt]
  apply integral_mono wg ((wf.const_mul D).add rt)
  intro p
  have h := mul_le_mul_of_nonneg_left (occupation_gamma_truncation π₀ u D (Z p) hD) (hp p)
  change W p*G p≤W p*(D*F p+R (Z p)) at h
  apply h.trans
  change W p*(D*F p+R (Z p))≤D*(W p*F p)+exp (2*q)*R (Z p)
  nlinarith only [mul_le_mul_of_nonneg_right (hb p) (rp (Z p))]

end SqrtDiffusion.November