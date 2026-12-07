import SqrtDiffusion.Algorithm.NovemberGridExecutedPanel
import SqrtDiffusion.Corrector.NovemberUnitDissipationMoment
import SqrtDiffusion.Predictor.NovemberCausalPosteriorMargins
import SqrtDiffusion.Predictor.NovemberRetainedGeometricCaps

/-! Unit-dissipation readiness of the literal global executed row from the
paper's initial P1, Frobenius gate and one cached mean error. There is no
intermediate history, predictor-velocity or learned-nodal magnitude premise. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior
open SqrtDiffusion.Corrector.November SqrtDiffusion.Predictor.NovemberCausal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.ExecutedRowPlan
variable {N J d : ℕ} {T : Type}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem ready_eta_one_of_source_start
    (F : ExecutedRowPlan d N J T) (prior : Measure V) [IsProbabilityMeasure prior]
    (a b ε p c K R L A B Cclip : ℝ) (k : Addr N J) (x : V × T)
    (hh : gridPhysicalStep (N := N) a b k.2 ≤ 1)
    (hp : 2 ≤ p) (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpar : p*gridPhysicalStep (N := N) a b k.2*L ≤ 1) (hcut : 8*K/c ≤ R^2)
    (hsmall : (2*Real.exp 2)*gridPhysicalStep (N := N) a b k.2*p*R^2 ≤ 1/4)
    (hClip : 16*((2*Real.exp 1)*(32*(1+1/c))*((A+1)*Real.sqrt (2*Real.exp 2))+
      4*Real.exp 1*B) ≤ Cclip) (hrow : Cclip*Real.sqrt L ≤ F.radius k)
    (hrpos : 0 < F.radius k) (hcover : gridPhysicalStep (N := N) a b k.2 ≤ (F.mesh k).time (F.cells k))
    (henergy : gridPhysicalStep (N := N) a b k.2*(F.radius k)^2/2 ≤
      Corrector.November.boundedLossEnergyThreshold (ε/1000))
    (hInt : Integrable (fun y => Real.exp (c*channelComplexTiltStatistic prior (uniformClock a b k.1) x.1 y))
      (Channel.posterior prior (uniformClock a b k.1) x.1))
    (hP1 : (∫ y, Real.exp (c*channelComplexTiltStatistic prior (uniformClock a b k.1) x.1 y)
      ∂Channel.posterior prior (uniformClock a b k.1) x.1) ≤ Real.exp K)
    (hFrob : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (uniformClock a b k.1) x.1)) ≤ A*L)
    (hcache : ‖Channel.posteriorMean prior (uniformClock a b k.1) x.1 - F.cache k x‖ ≤
      min R (B*Real.sqrt L)) :
    F.Ready prior a b 1 ε p k x := by
  obtain ⟨hint,hmom⟩ := radial_exp_moment_of_source prior (uniformClock a b k.1) c K hc.le x.1 hInt hP1
  refine ⟨hrpos,hcover,by simpa only [mul_one] using henergy,?_⟩
  have hang := hcache.trans (min_le_left _ _)
  rw [norm_sub_rev] at hang
  exact computedRow_moment_eta_one prior (uniformClock a b k.1) (gridPhysicalStep (N := N) a b k.2)
    p c K R L A B Cclip (F.radius k) hh hp hc hK hR hL hA hB hpar hcut hsmall hClip hrow
    (F.mesh k) (F.weights k) x.1 (F.cache k x) (F.node k x) (F.zero k) (F.step k) (F.cells k)
    hang hint hmom hFrob (hcache.trans (min_le_right _ _))

/-- Direct adapter for the scheduled algorithm's already-certified retained
start. In particular no fixed-point velocity theorem is needed in this case. -/
theorem ready_eta_one_of_picard_start
    (F : ExecutedRowPlan d N J T) (prior : Measure V) [IsProbabilityMeasure prior]
    (a b ε p c K R L A B Cclip W : ℝ) (k : Addr N J) (x : V × T)
    (hh : gridPhysicalStep (N := N) a b k.2 ≤ 1)
    (hp : 2 ≤ p) (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpar : p*gridPhysicalStep (N := N) a b k.2*L ≤ 1) (hcut : 8*K/c ≤ R^2)
    (hsmall : (2*Real.exp 2)*gridPhysicalStep (N := N) a b k.2*p*R^2 ≤ 1/4)
    (hClip : 16*((2*Real.exp 1)*(32*(1+1/c))*((A+1)*Real.sqrt (2*Real.exp 2))+
      4*Real.exp 1*B) ≤ Cclip) (hrow : Cclip*Real.sqrt L ≤ F.radius k)
    (hrpos : 0 < F.radius k) (hcover : gridPhysicalStep (N := N) a b k.2 ≤ (F.mesh k).time (F.cells k))
    (henergy : gridPhysicalStep (N := N) a b k.2*(F.radius k)^2/2 ≤
      Corrector.November.boundedLossEnergyThreshold (ε/1000))
    (hstart : PicardStartingCaps prior (uniformClock a b k.1) x.1 c K (A*L) W)
    (hcache : ‖Channel.posteriorMean prior (uniformClock a b k.1) x.1 - F.cache k x‖ ≤
      min R (B*Real.sqrt L)) :
    F.Ready prior a b 1 ε p k x :=
  ready_eta_one_of_source_start F prior a b ε p c K R L A B Cclip k x hh hp hc hK hR hL hA hB
    hpar hcut hsmall hClip hrow hrpos hcover henergy hstart.eulerInt hstart.eulerExp hstart.frob hcache

end SqrtDiffusion.NovemberGridPadding.SinglePath.ExecutedRowPlan
