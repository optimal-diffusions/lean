import SqrtDiffusion.Algorithm.DigestionNativeOverflowReceiver
import SqrtDiffusion.Predictor.NovemberCausalPrefixGaussianGeometry
import SqrtDiffusion.Predictor.NovemberCausalPhysicalPrefix

/-! Deterministic conversion of the true stationary exact-flow tube and
the actual predictor error to the weighted Gaussian clipping hypothesis.
The time-zero seam is excluded only in the outer physical-time integration,
not by postulating a velocity value at a positive-age query. -/
noncomputable section
open MeasureTheory Set
open SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Corrector.RemainingDrift
namespace SqrtDiffusion.Algorithm.Digestion

set_option maxHeartbeats 420000 in
theorem weighted_native_clipping_tube_of_exact_flow
    {ι : Type} [Fintype ι] (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior]
    (s : ℝ) {η h c K R₀ F radius R Kloc L A B D center err : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hc : 0 < c) (hK : 1 ≤ K) (hR₀ : 0 ≤ R₀) (hKR : K ≤ R₀^2) (hF : 1 ≤ F)
    (hsmall : radius*R₀ ≤ min (Real.log 2) (eulerTiltCommonRadius c))
    (hquad : radius^2/c ≤ 1)
    (htail : K+1+Real.log (4/c) ≤ c*R₀^2/2)
    (hKF : (17+c)*K ≤ Kloc) (hCov : 3*F ≤ A*L)
    (hAnchor : center+3*F*radius ≤ R)
    (hCenter : center+3*F*radius ≤ B*Real.sqrt L)
    (hErr : 3*F*radius+err ≤ D*Real.sqrt (η*L))
    (hRadius : 0 ≤ radius) (hErr0 : 0 ≤ err)
    (cache : EuclideanSpace ℝ ι) (y x v : ℝ → EuclideanSpace ℝ ι)
    (hExact : ∀ u ∈ Icc 0 h,
      Integrable (fun z => Real.exp (c*channelComplexTiltStatistic prior (s+u) (y u) z))
        (Channel.posterior prior (s+u) (y u)) ∧
      (∫ z,Real.exp (c*channelComplexTiltStatistic prior (s+u) (y u) z)
        ∂Channel.posterior prior (s+u) (y u)) ≤ Real.exp K ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+u) (y u))) ≤ F ∧
      ‖Channel.posteriorMean prior (s+u) (y u)-Real.exp u • cache‖ ≤ center)
    (hPos : ∀ u ∈ Icc 0 h, ‖x u-y u‖ ≤ radius)
    (hVel : ∀ u ∈ Ioc 0 h, ‖v u-Channel.posteriorMean prior (s+u) (y u)‖ ≤ err) :
    ∀ᵐ t ∂volume.restrict (Icc 0 h),
      0 < t ∧ t ≤ h ∧
      let w := lag η t
      let u := s+w
      let q := x w
      ‖Real.exp w • cache - Channel.posteriorMean prior u q‖ ≤ R ∧
      Integrable (fun z => Real.exp ((c/6)*‖Channel.posteriorFluctuation prior u q z‖^2))
        (Channel.posterior prior u q) ∧
      (∫ z, Real.exp ((c/6)*‖Channel.posteriorFluctuation prior u q z‖^2)
        ∂Channel.posterior prior u q) ≤ Real.exp Kloc ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u q)) ≤ A*L ∧
      ‖Channel.posteriorMean prior u q - Real.exp w • cache‖ ≤ B*Real.sqrt L ∧
      (1-η)*‖Channel.posteriorMean prior u q - v w‖ ≤ D*Real.sqrt (η*L) := by
  rw [← restrict_Ioc_eq_restrict_Icc]
  refine (ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=h))).mono ?_
  intro t ht
  let w := lag η t
  have hw0 : 0 ≤ w := mul_nonneg (sub_nonneg.mpr hη1) ht.1.le
  have hw1 : w ≤ h := (mul_le_of_le_one_left ht.1.le (by linarith only [hη])).trans ht.2
  have hw : w ∈ Icc 0 h := ⟨hw0,hw1⟩
  obtain ⟨hInt,hExp,hFrob,hC⟩ := hExact w hw
  obtain ⟨hI,hExp',hF',hShift⟩ := posterior_neighborhood_from_exact prior (s+w)
    c K R₀ F radius hc hK hR₀ hKR hF hsmall hquad htail (y w) hInt hExp hFrob (x w) (hPos w hw)
  obtain ⟨hrInt,hrExp⟩ := radial_exp_moment_of_source prior (s+w) (c/6) ((17+c)*K)
    (by positivity) (x w) hI hExp'
  let P := Channel.posteriorMean prior (s+w) (x w)
  let P₀ := Channel.posteriorMean prior (s+w) (y w)
  have hSh : ‖P-P₀‖ ≤ 3*F*radius :=
    hShift.trans (mul_le_mul_of_nonneg_left (hPos w hw) (by positivity))
  have hC' : ‖P-Real.exp w • cache‖ ≤ center+3*F*radius := by
    have he : P-Real.exp w • cache = (P-P₀)+(P₀-Real.exp w • cache) := by abel
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add hSh hC).trans_eq (add_comm _ _))
  have hV' : (1-η)*‖P-v w‖ ≤ D*Real.sqrt (η*L) := by
    rcases lt_or_eq_of_le hη1 with hlt | he
    · have hwpos : 0 < w := mul_pos (sub_pos.mpr hlt) ht.1
      have hV := hVel w ⟨hwpos,hw1⟩
      rw [norm_sub_rev] at hV
      have eq : P-v w = (P-P₀)+(P₀-v w) := by abel
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hη])).trans
        (by rw [eq]; exact (norm_add_le _ _).trans ((add_le_add hSh hV).trans hErr))
    · rw [he,sub_self,zero_mul]
      exact (add_nonneg (by positivity : 0 ≤ 3*F*radius) hErr0).trans (he ▸ hErr)
  refine ⟨ht.1,ht.2,?_,hrInt,hrExp.trans (Real.exp_le_exp.mpr hKF),hF'.trans hCov,
    hC'.trans hCenter,hV'⟩
  rw [norm_sub_rev]
  exact hC'.trans hAnchor

end SqrtDiffusion.Algorithm.Digestion
