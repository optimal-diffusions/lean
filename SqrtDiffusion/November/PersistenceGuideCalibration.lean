import SqrtDiffusion.November.PersistenceGuideResidual
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
theorem persistence_guide_calibrated_residual (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s η p ch L Cclip Cn Cd cA Cf γ K D2 B d1 : ℝ} (hD : 0≤D)
    (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (hc : ch∈Ioc 0 1) (hL : 1≤L) (he : η∈Ioc 0 1) (hγ : 0<γ)
    (hK : 1≤K) (hB : 0≤B) (coarse : η*d1≤L)
    (upper : D2≤B*d1) (lower : 8*K≤γ*D2) (tune : 72*ch*B≤1)
    (offset : (Cd*(cA*sqrt L))^2≤D2) (hN : 0≤Cn) (hV : 0≤Cd*cA)
    (cal : 16*(162*Cn*sqrt ch+6*(Cd*cA))≤Cclip)
    (sharp : PersistenceNumeratorBound π₀ (4*p) γ K D2 Cf Cn L) (z : E) :
    let sh := ch/(4*p)
    let h := 4*sh/L
    let R := Cclip*(2*sqrt (η*sh/h))
    ∀ hh : 0<h,
    let G := persistencePR π₀ hD hm s h η 0 h hh.le le_rfl hh.le z
    let Y := persistenceResidualNorm π₀ hD hm s η hh.le hh.le z
    PersistenceRealGuide π₀ hD hm s h η (Cd*(cA*sqrt L)) (Cf*L) hh.le z →
    (∀ v∈Icc 0 ((1-η)*h), let x := startFlow π₀ hD hm s h hh.le z v
      let U := posteriorFluctuation π₀ (s+v) x
      let ν := posterior π₀ (s+v) x
      Integrable (fun t => exp (γ*‖U t‖^2)) ν ∧ (∫ t,exp (γ*‖U t‖^2) ∂ν)≤exp K) →
    ∀ r∈Ioc 0 h, Integrable (fun w => Y r w^(4*p)) G ∧ (∫ w,Y r w^(4*p) ∂G)≤(R/16)^(4*p) := by
  intro sh h R hh G Y guide flow r hr
  let v := (1-η)*r
  let a := (exp (η*r))^2-1
  let x := startFlow π₀ hD hm s h hh.le z v
  let c := exp v • posteriorMean π₀ s z
  have hv := persistence_guide_lag (show η∈Icc 0 1 from ⟨he.1.le,he.2⟩) ⟨hr.1.le,hr.2⟩
  obtain ⟨ie,em⟩ := flow v hv
  have ha := (persistence_residual_mesh he hp hc hL hr).2.1
  obtain ⟨cut,den,fin⟩ := persistence_mesh_radius he hp hc hL hB coarse upper lower hK hγ tune hr
  have hguide := guide v (persistence_guide_lag ⟨he.1.le,he.2⟩ ⟨hr.1.le,hr.2⟩)
  have hlo := hguide.1
  have off : ‖c-posteriorMean π₀ (s+v) x‖^2≤D2 := by
    rw [norm_sub_rev]
    exact (pow_le_pow_left₀ (norm_nonneg _) hlo 2).trans offset
  have bd := sharp (s+v) a x c ha cut off hguide.2 em ie
  apply persistence_guide_residual π₀ hD hm hp hc hL he hγ hN hV cal z hr guide den ie em _ bd
  exact persistence_numerator_memLp π₀ x c ha hγ (by linarith) fin ie
end SqrtDiffusion.November
