import SqrtDiffusion.Predictor.NovemberRetainedSlices
import SqrtDiffusion.Predictor.NovemberPicardJointSpatial
import SqrtDiffusion.Predictor.NovemberPicardTwoStart

/-! Source starting moments and finite Picard retention supply the size,
local spatial derivative, and two-endpoint geometric caps. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

structure PicardStartingCaps (s : ℝ) (z : E) (c K F W : ℝ) : Prop where
  trace : |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ K
  frob : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F
  fourth : Real.sqrt (∫ x, ‖Channel.posteriorFluctuation prior s z x‖^4
    ∂Channel.posterior prior s z) ≤ W
  eulerInt : Integrable (fun x => Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x)))
      (Channel.posterior prior s z)
  eulerExp : (∫ x, Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x))
      ∂Channel.posterior prior s z) ≤ Real.exp K

theorem PicardStartingCaps.radius (s : ℝ) (z : E) {c K F W : ℝ}
    (hc : 0 ≤ c) (h : PicardStartingCaps prior s z c K F W) :
    Integrable (fun x => Real.exp (c*‖Channel.posteriorFluctuation prior s z x‖^2))
      (Channel.posterior prior s z) ∧
    (∫ x, Real.exp (c*‖Channel.posteriorFluctuation prior s z x‖^2)
      ∂Channel.posterior prior s z) ≤ Real.exp K := by
  let U := Channel.posteriorFluctuation prior s z
  let r := z-Channel.posteriorMean prior s z
  have hpt (x : E) : Real.exp (c*‖U x‖^2) ≤ Real.exp (c*eulerTiltStatistic r (U x)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hc
  have hmeas : Measurable (fun x => Real.exp (c*‖U x‖^2)) :=
    Real.continuous_exp.measurable.comp
      (((measurable_channelComplexTilt_signal prior s z).norm.pow_const 2).const_mul _)
  have hi : Integrable (fun x => Real.exp (c*‖U x‖^2)) (Channel.posterior prior s z) :=
    h.eulerInt.mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt x)
  exact ⟨hi,(integral_mono hi h.eulerInt hpt).trans h.eulerExp⟩

/-- Under the matched posterior constants, actual retained starts provide
all finite-input radii and complex moment caps, and the next iterate
inherits its size bound. -/
theorem retainedPicard_geometry_inputs (initial : Set E) (s : ℝ) (z : E)
    {H γ τ p ℓ c K F W A B L : ℝ}
    (hH : 0 ≤ H) (hγ : 0 < γ) (hτ : 0 < τ) (hp : 4 ≤ p) (hℓ : 0 ≤ ℓ)
    (hc : 0 < c) (hK : 0 ≤ K) (hA : 0 ≤ A) (hAr : A ≤ Real.sqrt K)
    (h : PicardStartingCaps prior s z c K F W)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16)
    (N : ℕ) (hz : z ∈ picardRetainedStart prior initial s H γ τ p ℓ N) :
    let T := centeredPicardTimeDomain H γ τ
    let H' := H+2*γ*(H+τ)
    let R := H'*Real.sqrt K
    let J := 4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2))
    let Tail := Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ))
    H' ≤ 1/4 →
    2*p*(Real.exp 1+(Real.exp 1)^2)*H' ≤ c/4 →
    Real.sqrt ((Real.exp 1)^2*(F*J)) ≤ A →
    (Real.exp 1)^2*((Real.exp 1+J)*F+W*Tail) ≤ B →
    Real.exp 1*F+W*Tail ≤ L →
    (∀ j ≤ N, ∀ t ∈ T, ‖centeredPicardIterate prior s z j t‖ ≤ A*‖t‖) ∧
    (∀ j < N, ∀ t ∈ T,
      let Δ := centeredPicardIterate prior s z j t
      Δ ∈ centeredPicardSlice prior s z t p ℓ R ∧
      StartTiltBounds prior s z (t,Δ) 2 L ∧
      complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (t,Δ)) ≤ B) := by
  dsimp only
  intro hShort hMoment hVel hJac hAbs
  let T := centeredPicardTimeDomain H γ τ
  let H' := H+2*γ*(H+τ)
  let R := H'*Real.sqrt K
  have hTime (t : ℂ) (ht : t ∈ T) : 0 < ((Complex.exp t)^2).re :=
    centeredPicardTimeDomain_posDamping hγ.le hShort ht
  have hN (t : ℂ) (ht : t ∈ T) : ‖t‖ ≤ 1 :=
    (norm_le_of_mem_centeredPicardTimeDomain hγ.le ht).trans (hShort.trans (by norm_num))
  have hCaps (t : ℂ) (ht : t ∈ T) (Δ : CF) (hΔ : Δ ∈ centeredPicardSlice prior s z t p ℓ R) :=
    centeredPicardSlice_velocity_jacobian_caps prior s z hp hℓ h.frob h.fourth hSmall
      (hN t ht) (hTime t ht) hΔ
  obtain ⟨hSizes,hSlices⟩ := retainedPicardSlices_and_size prior initial s z
    hH hγ hτ (by linarith) hc hK hA hAr h.trace h.eulerInt h.eulerExp N hz
    (hShort.trans (by norm_num)) hMoment (fun t ht Δ hΔ => (hCaps t ht Δ hΔ).2.1.trans hVel)
  refine ⟨hSizes,?_⟩
  intro j hj t ht
  let Δ := centeredPicardIterate prior s z j t
  have hS := hSlices j hj t ht
  have hFrob : Real.exp 1*Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))+
      Real.sqrt (∫ x, ‖Channel.posteriorFluctuation prior s z x‖^4
        ∂Channel.posterior prior s z) *
        Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ)) ≤ L :=
    (add_le_add (mul_le_mul_of_nonneg_left h.frob (Real.exp_nonneg _))
      (mul_le_mul_of_nonneg_right h.fourth (Real.sqrt_nonneg _))).trans hAbs
  exact ⟨hS,startTiltBounds_of_retainedSlice prior s z t Δ hp hS hSmall hFrob,
    (hCaps t ht Δ hS).2.2.trans hJac⟩

end SqrtDiffusion.Predictor.NovemberCausal
