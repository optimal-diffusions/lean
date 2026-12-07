import SqrtDiffusion.November.PersistenceGuideWindow
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
theorem persistence_guide_reverse_high_of_replicas (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s η p ch L Cclip Cn Cd cA Cf K₀ D2 B d1 T A : ℝ} (hD : 0≤D)
    (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (hc : ch∈Ioc 0 (1/128:ℝ)) (hL : 1≤L) (he : η∈Ioc 0 1)
    (hK₀ : 1≤K₀) (hB : 0≤B) (coarse : η*d1≤L) (upper : D2≤B*d1)
    (tune : 72*ch*B≤1) (offset : (Cd*(cA*sqrt L))^2≤D2)
    (hN : 0≤Cn) (hV : 0≤Cd*cA) (hC : 0<Cclip) (hA : 0≤A)
    (clip : 16*(162*Cn*sqrt ch+6*(Cd*cA))≤Cclip) (energy : 3*ch*Cclip^2≤2)
    (z : E) (p1 : z∈startP1 π₀ s K₀) (hT : 0<T) :
    let γ : ℝ := 1/4096
    let sh := ch/(4*p)
    let h := 4*sh/L
    let K := 4*K₀+128*(h*(Cd*(cA*sqrt L)))^2
    16*K≤γ*D2 → 3*sqrt (2*(exp 1*Cf^2+16/γ^2))≤Cn → 8*exp 3*(exp 1*Cf^2+16/γ^2)≤(A/16)^2 →

    ∀ lag : T≤h,
    let hh := hT.trans_le lag
    let st : s≤s+h := by linarith
    PersistenceRealGuide π₀ hD hm s h η (Cd*(cA*sqrt L)) (Cf*L) hh.le z →
    (reversePathKernel π₀ hD hm he.1.le st z).real
      {w | A*L/16<sqrt (covarianceEnergy π₀ (s+T) (w ⟨s+T,by linarith,by linarith⟩))}≤6*(exp 1+1)*exp (-p) := by
  intro γ sh h K lower cn cal lag hh st guide
  have pk : 1≤K := by dsimp only [K];nlinarith only [hK₀,sq_nonneg (h*(Cd*(cA*sqrt L)))]
  have gp : 0<γ := by norm_num [γ]
  have sharp := persistence_numerator_of_replicas π₀ (memLp_prior_of_nn_moment π₀ hm) (by linarith : 2≤4*p) gp pk hL lower cn
  exact persistence_guide_reverse_high π₀ hD hm hp hc hL he hK₀ hB coarse upper tune offset hN hV hC hA
    clip energy z p1 hT (show 8*K≤γ*D2 by linarith only [pk,lower]) cal sharp lag guide
end SqrtDiffusion.November
