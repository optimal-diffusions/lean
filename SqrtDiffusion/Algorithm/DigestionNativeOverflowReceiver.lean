import SqrtDiffusion.Algorithm.DigestionActualVisitTV
import SqrtDiffusion.Corrector.NovemberComputedOverflow
import SqrtDiffusion.Corrector.NovemberWeightedResidualMoment

/-! The original Borel weighted clipping-moment estimates apply to the
actual new ready row, in precisely the affine Gaussian path read by its
local Hellinger comparison. No alternate simulator or synthetic scores. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion

set_option maxHeartbeats 420000 in
theorem ReadyVisit.exact_overflow_of_weighted_native_tube
    {d r : ℕ} {Label : Type} [MeasurableSpace Label]
    (x : ReadyVisit d r Label) (label : Label)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {η h p c K R L A B D Cclip : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (hzero : x.mesh.time 0 = 0) (hstep : ∀ i,x.mesh.time i < x.mesh.time (i+1))
    (hN : 0 < x.cells) (hhN : h ≤ x.mesh.time x.cells)
    (hp : 2 ≤ p) (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B) (hClip0 : 0 < Cclip)
    (hpar : p*h*L ≤ 1) (hcut : 8*K/c ≤ R^2)
    (hsmall : (2*Real.exp 2)*η*h*p*R^2 ≤ 1/4)
    (hClip : 16*((2*Real.exp 1)*(32*(1+1/c))*((A+1)*Real.sqrt (2*Real.exp 2))+
      4*Real.exp 1*B+D) ≤ Cclip) :
    let z := x.z label
    let cache := x.cache label
    let O := x.node score label
    let s := x.s label
    let point := glue x.mesh.time (causalPoint x.mesh x.weights z cache O) z x.cells
    let vel := glue x.mesh.time (causalVelocity x.mesh x.weights z cache O) 0 x.cells
    (∀ᵐ t ∂volume.restrict (Icc 0 h),
      0 < t ∧ t ≤ h ∧
      let v := lag η t
      let u := s+v
      let q := point v
      ‖Real.exp v • cache - Channel.posteriorMean prior u q‖ ≤ R ∧
      Integrable (fun y => Real.exp (c*‖Channel.posteriorFluctuation prior u q y‖^2))
        (Channel.posterior prior u q) ∧
      (∫ y, Real.exp (c*‖Channel.posteriorFluctuation prior u q y‖^2)
        ∂Channel.posterior prior u q) ≤ Real.exp K ∧
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u q)) ≤ A*L ∧
      ‖Channel.posteriorMean prior u q - Real.exp v • cache‖ ≤ B*Real.sqrt L ∧
      (1-η)*‖Channel.posteriorMean prior u q - vel v‖ ≤ D*Real.sqrt (η*L)) →
    let force := x.force score η label
    let post := fun t q => Channel.posteriorMean prior (s+t) q
    let path := computedGuidePath x.mesh x.weights z cache O
      hzero hstep x.mweight hN hη.le hη1 hh.le hhN
    let G := ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map
      (affineReference hh.le hη.le path)
    let clip := Cclip*Real.sqrt (η*L)
    let overflow := exactClippingOverflow η clip (fun u y => force u-η • y)
      (scoreResidual η force post)
    Integrable overflow G ∧
      (∫ v,overflow v ∂G) ≤ (1/η)*h*(clip^2*(16:ℝ)^(-p)) := by
  intro z cache O s point vel hreg force post path G clip overflow
  have hRadius : 0 < clip := mul_pos hClip0 (Real.sqrt_pos.2 (mul_pos hη (by linarith)))
  have hMom := computedResidual_section_moment_weighted prior s η h p c K R L A B D Cclip
    hη hη1 hh1 hp hc hK hR hL hA hB hpar hcut hsmall hClip point vel cache hreg
  exact computedReference_overflow_of_lpNorm prior hprior s x.mesh x.weights z cache O
    hzero hstep x.mweight hN hη hη1 hh.le hhN hRadius hp hMom

end SqrtDiffusion.Algorithm.Digestion
