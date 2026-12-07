import SqrtDiffusion.Corrector.NovemberComputedMomentBudget

/-! The Gaussian section depends only on the physical velocity defect multiplied by
`1-η`. At unit dissipation it needs start-posterior bounds alone. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem remainingDriftBudget_le_clipping_weighted
    (prior : Measure E) [IsProbabilityMeasure prior]
    (s η τ h p c R L A B D Cclip : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hτ0 : 0 ≤ τ) (hτh : τ ≤ h) (hh : h ≤ 1)
    (hp : 0 ≤ p) (hc : 0 < c) (hL : 1 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpar : p*h*L ≤ 1) (x cache vel : E)
    (hcov : Real.sqrt (Posterior.frobeniusSq
      (Posterior.channelCovarianceMatrix prior (s+lag η τ) x)) ≤ A*L)
    (hctr : ‖Channel.posteriorMean prior (s+lag η τ) x - Real.exp (lag η τ) • cache‖ ≤
      B*Real.sqrt L)
    (hdef : (1-η)*‖Channel.posteriorMean prior (s+lag η τ) x - vel‖ ≤ D*Real.sqrt (η*L))
    (hClip : 16*((2*Real.exp 1)*(32*(1+1/c))*((A+1)*Real.sqrt (2*Real.exp 2))+
      4*Real.exp 1*B+D) ≤ Cclip) :
    remainingDriftBudget prior s η τ p c R x cache vel ≤ (Cclip*Real.sqrt (η*L))/16 := by
  let m := Channel.posteriorMean prior (s+lag η τ) x
  have hClip₀ : 16*((2*Real.exp 1)*(32*(1+1/c))*((A+1)*Real.sqrt (2*Real.exp 2))+
      4*Real.exp 1*B+0) ≤ Cclip-16*D := by linarith only [hClip]
  have hz := remainingDriftBudget_le_clipping prior s η τ h p c R L A B 0 (Cclip-16*D)
    hη0 hη1 hτ0 hτh hh hp hc hL hA hB le_rfl hpar x cache m hcov hctr
    (by simp [m]) hClip₀
  have he : remainingDriftBudget prior s η τ p c R x cache vel =
      remainingDriftBudget prior s η τ p c R x cache m + (1-η)*‖m-vel‖ := by
    simp only [remainingDriftBudget,m,sub_self,norm_zero,mul_zero,add_zero]
    ring
  calc
    _ = _ := he
    _ ≤ ((Cclip-16*D)*Real.sqrt (η*L))/16 + D*Real.sqrt (η*L) := add_le_add hz hdef
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem computedResidual_section_moment_weighted
    (prior : Measure E) [IsProbabilityMeasure prior]
    (s η h p c K R L A B D Cclip : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hh : h ≤ 1) (hp : 2 ≤ p) (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpar : p*h*L ≤ 1) (hcut : 8*K/c ≤ R^2)
    (hsmall : (2*Real.exp 2)*η*h*p*R^2 ≤ 1/4)
    (hClip : 16*((2*Real.exp 1)*(32*(1+1/c))*((A+1)*Real.sqrt (2*Real.exp 2))+
      4*Real.exp 1*B+D) ≤ Cclip)
    (point vel : ℝ → E) (cache : E)
    (hreg : ∀ᵐ t ∂volume.restrict (Icc 0 h),
      0 < t ∧ t ≤ h ∧
      let v := lag η t
      let x := point v
      let u := s+v
      ‖Real.exp v • cache - Channel.posteriorMean prior u x‖ ≤ R ∧
      Integrable (fun y => Real.exp (c*‖Channel.posteriorFluctuation prior u x y‖^2))
        (Channel.posterior prior u x) ∧
      (∫ y, Real.exp (c*‖Channel.posteriorFluctuation prior u x y‖^2)
        ∂Channel.posterior prior u x) ≤ Real.exp K ∧
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) ≤ A*L ∧
      ‖Channel.posteriorMean prior u x - Real.exp v • cache‖ ≤ B*Real.sqrt L ∧
      (1-η)*‖Channel.posteriorMean prior u x - vel v‖ ≤ D*Real.sqrt (η*L)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 h),
      let v := lag η t
      MemLp (referenceResidual prior s η t (point v) cache (vel v)) (ENNReal.ofReal p) (stdGaussian E) ∧
      lpNorm (referenceResidual prior s η t (point v) cache (vel v)) (ENNReal.ofReal p)
        (stdGaussian E) ≤ (Cclip*Real.sqrt (η*L))/16 := by
  have hp0 : 0 ≤ p := by linarith
  filter_upwards [hreg] with t ht
  rcases ht with ⟨ht0,hth,hanchor,hExp,hExpBd,hCov,hCtr,hDef⟩
  have hs : referenceTilt η t*p*R^2 ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (referenceTilt_le hη.le hη1 ht0.le hth hh) hp0) (sq_nonneg _)).trans hsmall
  have hm := referenceResidual_memLp prior s η t p c K R hη hη1 ht0 (hth.trans hh)
    hp hc hK hR hs hcut (point (lag η t)) cache (vel (lag η t)) hanchor hExp hExpBd
  have hBdg := remainingDriftBudget_le_clipping_weighted prior s η t h p c R L A B D Cclip
    hη.le hη1 ht0.le hth hh hp0 hc hL hA hB hpar (point (lag η t))
    cache (vel (lag η t)) hCov hCtr hDef hClip
  exact ⟨hm.1,hm.2.trans hBdg⟩

end SqrtDiffusion.Corrector.November
