import SqrtDiffusion.Algorithm.Execution.CoarsePanelResidual
import SqrtDiffusion.Predictor.PicardResidual
import SqrtDiffusion.Posterior.ChannelComplexTiltMean

/-! # Genuine Euler startup residual for the actual canonical coarse rows

The radius is an explicit quantitative input here. The source constants-only
calibration discharges it later; no startup accuracy is assumed.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def coarseStartupMeanConstant : ℝ := 3456/((1/32:ℝ)*Real.sqrt (1/32:ℝ))

theorem coarseStartupMeanConstant_pos : 0<coarseStartupMeanConstant := by
  unfold coarseStartupMeanConstant
  positivity

/-- Actual posterior mean along Euler, derived from the original exponential moment. -/
theorem norm_posteriorMean_euler_sub_scaled (s : ℝ) (x : EuclideanSpace ℝ ι)
    {D τ : ℝ} (hD : 1≤D) (ht0 : 0≤τ) (ht : τ≤eulerTiltCommonRadius (1/32)/D)
    (hmom : PosteriorExpMoment prior s x (1/32) D) :
    ‖Channel.posteriorMean prior (s+τ) (eulerMap prior s τ x)-
      Real.exp τ • Channel.posteriorMean prior s x‖≤coarseStartupMeanConstant*τ*D*Real.sqrt D := by
  have hDpos : 0<D := by linarith
  have hr := eulerTiltCommonRadius_pos (by norm_num : (0:ℝ)<1/32)
  have hb := norm_channelComplexTiltMean_sub_scaled_le prior s x hD (by norm_num : (0:ℝ)<1/32)
    (p := channelComplexRealParameter τ 0)
    (by simpa [channelComplexRealParameter,Complex.norm_real,abs_of_nonneg ht0] using ht)
    (by simp only [channelComplexRealParameter,map_zero,norm_zero]; positivity)
    hmom.1 hmom.2
  rw [channelComplexTiltMean_real,channelEulerPoint_eq_eulerMap_add,add_zero] at hb
  simp only [channelComplexRealParameter,map_zero,norm_zero,mul_zero,zero_mul,add_zero] at hb
  rw [←Complex.ofReal_exp,Complex.coe_smul,←map_smul,←map_sub,LinearIsometry.norm_map] at hb
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht0,coarseStartupMeanConstant] using hb

variable {J : ℕ} (hJ : 2≤J) (s h : ℝ) (x : EuclideanSpace ℝ ι)

/-- Every actual row has the Euler derivative throughout the closed startup interval. -/
theorem hasDerivWithinAt_canonicalCoarsePicard_startup (hh : 0<h) (K : ℕ) {u : ℝ}
    (hu : u∈directCoarseStartupInterval J s h) :
    HasDerivWithinAt (fun t => canonicalCoarsePicard prior hJ s h K t x)
      (Real.exp (u-s) • Channel.posteriorMean prior s x) (directCoarseStartupInterval J s h) u := by
  apply (hasDerivAt_directEulerCurve s x (Channel.posteriorMean prior s x) u).hasDerivWithinAt.congr_of_mem
    (s := directCoarseStartupInterval J s h)
  · intro t ht
    exact directCoarsePicard_on_startup hJ s hh x (Channel.posteriorMean prior s x)
      (Channel.posteriorMean prior) K ht
  · exact hu

/-- The startup's positive-length interval is controlled, not discarded as a null set. -/
theorem canonicalCoarsePicard_startup_residual (hh : 0<h) {D : ℝ} (hD : 1≤D)
    (hmom : PosteriorExpMoment prior s x (1/32) D)
    (hradius : directCoarseStartup J h≤eulerTiltCommonRadius (1/32)/D)
    (K : ℕ) {u : ℝ} (hu : u∈directCoarseStartupInterval J s h) :
    ‖Real.exp (u-s) • Channel.posteriorMean prior s x-
      Channel.posteriorMean prior u (canonicalCoarsePicard prior hJ s h K u x)‖≤
      coarseStartupMeanConstant*directCoarseStartup J h*D*Real.sqrt D := by
  have ht0 : 0≤u-s := by linarith [hu.1]
  have ht : u-s≤directCoarseStartup J h := by linarith [hu.2]
  have hb := norm_posteriorMean_euler_sub_scaled prior s x hD ht0 (ht.trans hradius) hmom
  have he : canonicalCoarsePicard prior hJ s h K u x=eulerMap prior s (u-s) x := by
    rw [canonicalCoarsePicard,directCoarsePicard_on_startup hJ s hh x _ _ K hu]
    rfl
  rw [show s+(u-s)=u by ring,←he,norm_sub_rev] at hb
  exact hb.trans (by
    have hd : 0≤D := by linarith
    have hc := coarseStartupMeanConstant_pos
    nlinarith [mul_le_mul_of_nonneg_right ht
      (show 0≤coarseStartupMeanConstant*D*Real.sqrt D by positivity)])

/-- At startup's join the right derivative is the current true mean, so its residual is zero. -/
theorem canonicalCoarsePicard_startup_join (hh : 0<h) (K : ℕ) :
    let t := s+directCoarseStartup J h
    HasDerivWithinAt (fun u => canonicalCoarsePicard prior hJ s h (K+1) u x)
      (Real.exp (t-s) • Channel.posteriorMean prior s x) (Iic t) t ∧
    HasDerivWithinAt (fun u => canonicalCoarsePicard prior hJ s h (K+1) u x)
      (Channel.posteriorMean prior t (canonicalCoarsePicard prior hJ s h (K+1) t x)) (Ici t) t := by
  have hb := directCoarsePicard_startup_join_residual hJ s hh x (Channel.posteriorMean prior s x)
    (Channel.posteriorMean prior) K
  dsimp only at hb ⊢
  refine ⟨hb.1,?_⟩
  have he := sub_eq_zero.mp hb.2.2.1
  rw [he] at hb
  exact hb.2.1

end SqrtDiffusion.Algorithm.Execution
