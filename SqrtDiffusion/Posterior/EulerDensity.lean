import SqrtDiffusion.Posterior.LogDetBounds
import SqrtDiffusion.Posterior.ChannelEulerCovariance
import SqrtDiffusion.Tests.CovarianceIdealEvent
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Density distortion of the Euler map and its perturbations

Actual-channel versions of the manuscript's `lem:euler-density` and
`lem:perturbed-euler-density`. The densities `q_u` are `Channel.outputDensity prior u`, the
Lebesgue densities of `Channel.outputLaw prior u`
(`Channel.outputLaw_eq_withDensity`). `C_s(z)` is `Channel.posteriorCovariance prior s z`, whose
matrix is `Posterior.channelCovarianceMatrix prior s z`, and the denoising residual is
`z - Channel.posteriorMean prior s z`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-! ### The likelihood identity `eq:euler-likelihood` -/

/-- The ratio of observation densities, `eq:euler-likelihood`: for arbitrary real `τ` and `Δ`,
`q_{s+τ}(Z^E + Δ) = q_s(z) e^{-r·Δ-|Δ|²/2} 𝔼_{ν_{s,z}} e^Φ`. -/
theorem outputDensity_channelEulerPoint (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    Channel.outputDensity prior (s + τ) (channelEulerPoint prior s τ z Δ) =
      Channel.outputDensity prior s z *
        Real.exp (-⟪z - Channel.posteriorMean prior s z, Δ⟫ - ‖Δ‖ ^ 2 / 2) *
        ∫ x, Real.exp (channelEulerTiltExponent prior s τ z Δ x) ∂Channel.posterior prior s z := by
  have h := integral_exp_channelEulerTiltExponent prior s τ z Δ
  have hs := (Channel.normalizer_pos prior s z).ne'
  set a := ⟪z - Channel.posteriorMean prior s z, Δ⟫ + ‖Δ‖ ^ 2 / 2 with ha
  have hN : Channel.normalizer prior (s + τ) (channelEulerPoint prior s τ z Δ) =
      Channel.normalizer prior s z * Real.exp (-⟪z - Channel.posteriorMean prior s z, Δ⟫ - ‖Δ‖ ^ 2 / 2) *
        ∫ x, Real.exp (channelEulerTiltExponent prior s τ z Δ x) ∂Channel.posterior prior s z := by
    rw [h]
    have : Real.exp (-⟪z - Channel.posteriorMean prior s z, Δ⟫ - ‖Δ‖ ^ 2 / 2) = (Real.exp a)⁻¹ := by
      rw [← Real.exp_neg]; congr 1; rw [ha]; ring
    rw [this]
    field_simp
  unfold Channel.outputDensity
  rw [hN]
  ring


/-! ### The trace and the first moment of the tilt exponent -/

/-- `𝔼_{ν_{s,z}} |Y_s - m_s|² = tr C_s(z)`, with `tr` the trace of the covariance matrix. -/
theorem integral_norm_sq_posteriorFluctuation_eq_trace (s : ℝ) (z : EuclideanSpace ℝ ι) :
    (∫ x, ‖Channel.posteriorFluctuation prior s z x‖ ^ 2 ∂Channel.posterior prior s z) =
      Matrix.trace (channelCovarianceMatrix prior s z) := by
  rw [Channel.integral_posteriorFluctuation_norm_sq]
  change LinearMap.trace ℝ (EuclideanSpace ℝ ι) (Channel.posteriorCovariance prior s z).toLinearMap = _
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι ℝ)]
  change (∑ i, ⟪EuclideanSpace.basisFun ι ℝ i, Channel.posteriorCovariance prior s z
    (EuclideanSpace.basisFun ι ℝ i)⟫) =
    ∑ i, ⟪Channel.posteriorCovariance prior s z (EuclideanSpace.basisFun ι ℝ i),
      EuclideanSpace.basisFun ι ℝ i⟫
  exact Finset.sum_congr rfl (fun i _ => real_inner_comm _ _)

/-- The tilt exponent is integrable and has mean `-(v²-1) tr C_s / 2`. -/
theorem integral_channelEulerTiltExponent (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    Integrable (channelEulerTiltExponent prior s τ z Δ) (Channel.posterior prior s z) ∧
      ∫ x, channelEulerTiltExponent prior s τ z Δ x ∂Channel.posterior prior s z =
        -(Real.exp τ ^ 2 - 1) / 2 * Matrix.trace (channelCovarianceMatrix prior s z) := by
  have hU : MemLp (Channel.posteriorFluctuation prior s z) 2 (Channel.posterior prior s z) := by
    simpa only [Nat.cast_ofNat] using Channel.memLp_posteriorFluctuation prior s z 2
  have hi := hU.integrable (by norm_num)
  set w : EuclideanSpace ℝ ι :=
    (Real.exp τ - 1) • (z - Channel.posteriorMean prior s z) + Real.exp τ • Δ with hw
  have hexpand : channelEulerTiltExponent prior s τ z Δ = fun x =>
      ⟪w, Channel.posteriorFluctuation prior s z x⟫ -
        (Real.exp τ ^ 2 - 1) / 2 * ‖Channel.posteriorFluctuation prior s z x‖ ^ 2 := by
    funext x
    unfold channelEulerTiltExponent channelEulerExponent
    rw [hw]
    ring
  have h1 : Integrable (fun x => ⟪w, Channel.posteriorFluctuation prior s z x⟫)
      (Channel.posterior prior s z) := hi.const_inner w
  have h2 : Integrable (fun x => (Real.exp τ ^ 2 - 1) / 2 *
      ‖Channel.posteriorFluctuation prior s z x‖ ^ 2) (Channel.posterior prior s z) :=
    hU.integrable_norm_pow'.const_mul _
  rw [hexpand]
  refine ⟨h1.sub h2, ?_⟩
  rw [integral_sub h1 h2, integral_inner hi w, Channel.integral_posteriorFluctuation,
    integral_const_mul, integral_norm_sq_posteriorFluctuation_eq_trace]
  simp
  ring

/-- Jensen: `𝔼_{ν_{s,z}} e^Φ ≥ e^{𝔼Φ} = exp(-(v²-1) tr C_s / 2)`. -/
theorem exp_neg_trace_le_integral_exp_channelEulerTiltExponent (s τ : ℝ)
    (z Δ : EuclideanSpace ℝ ι) :
    Real.exp (-(Real.exp τ ^ 2 - 1) / 2 * Matrix.trace (channelCovarianceMatrix prior s z)) ≤
      ∫ x, Real.exp (channelEulerTiltExponent prior s τ z Δ x) ∂Channel.posterior prior s z := by
  obtain ⟨hint, hmean⟩ := integral_channelEulerTiltExponent prior s τ z Δ
  set c := -(Real.exp τ ^ 2 - 1) / 2 * Matrix.trace (channelCovarianceMatrix prior s z) with hc
  have hexp := integrable_exp_channelEulerTiltExponent prior s τ z Δ
  have hlin : Integrable (fun x => Real.exp c * (1 + (channelEulerTiltExponent prior s τ z Δ x - c)))
      (Channel.posterior prior s z) :=
    (((integrable_const (1 : ℝ)).add (hint.sub (integrable_const c)))).const_mul _
  have hmono := integral_mono hlin hexp (fun x => by
    have h := Real.add_one_le_exp (channelEulerTiltExponent prior s τ z Δ x - c)
    have h2 : Real.exp (channelEulerTiltExponent prior s τ z Δ x) =
        Real.exp c * Real.exp (channelEulerTiltExponent prior s τ z Δ x - c) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos c).le)
  refine le_trans (le_of_eq ?_) hmono
  have h3 : Integrable (fun x => channelEulerTiltExponent prior s τ z Δ x - c)
      (Channel.posterior prior s z) := hint.sub (integrable_const c)
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) h3,
    integral_sub hint (integrable_const c), hmean]
  simp

/-- Lower bound for `q_{s+τ}` at a perturbed Euler point: `eq:euler-likelihood` plus Jensen. -/
theorem outputDensity_mul_exp_le_channelEulerPoint (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    Channel.outputDensity prior s z *
        Real.exp (-⟪z - Channel.posteriorMean prior s z, Δ⟫ - ‖Δ‖ ^ 2 / 2 -
          (Real.exp τ ^ 2 - 1) / 2 * Matrix.trace (channelCovarianceMatrix prior s z)) ≤
      Channel.outputDensity prior (s + τ) (channelEulerPoint prior s τ z Δ) := by
  rw [outputDensity_channelEulerPoint, sub_eq_add_neg _ ((Real.exp τ ^ 2 - 1) / 2 *
    Matrix.trace (channelCovarianceMatrix prior s z)), Real.exp_add, ← mul_assoc]
  have hJ := exp_neg_trace_le_integral_exp_channelEulerTiltExponent prior s τ z Δ
  have hpos := Channel.outputDensity_pos prior s z
  have hpos2 := Real.exp_pos (-⟪z - Channel.posteriorMean prior s z, Δ⟫ - ‖Δ‖ ^ 2 / 2)
  have : -((Real.exp τ ^ 2 - 1) / 2 * Matrix.trace (channelCovarianceMatrix prior s z)) =
      -(Real.exp τ ^ 2 - 1) / 2 * Matrix.trace (channelCovarianceMatrix prior s z) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hJ (mul_pos hpos hpos2).le


/-! ### Matrices of continuous linear maps -/

section Matrices

variable [DecidableEq ι]

/-- The matrix of a continuous linear map of `EuclideanSpace ℝ ι` in the standard basis. -/
def clmMatrix (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis
    D.toLinearMap

/-- Squared Frobenius norm `|D|_F² = ∑ᵢⱼ Dᵢⱼ²` of a continuous linear map. -/
def clmFrobeniusSq (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : ℝ :=
  frobeniusSq (clmMatrix D)

theorem clmMatrix_apply (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (i j : ι) :
    clmMatrix D i j = D (EuclideanSpace.single j 1) i := by
  simp [clmMatrix, LinearMap.toMatrix_apply]

theorem clmMatrix_add (D₁ D₂ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    clmMatrix (D₁ + D₂) = clmMatrix D₁ + clmMatrix D₂ := by
  simp [clmMatrix]

theorem clmMatrix_smul (c : ℝ) (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    clmMatrix (c • D) = c • clmMatrix D := by
  simp [clmMatrix]

theorem clmMatrix_id :
    clmMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) = 1 := by
  unfold clmMatrix
  rw [ContinuousLinearMap.coe_id]
  exact LinearMap.toMatrix_id _

theorem det_clmMatrix (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    (clmMatrix D).det = D.det := by
  exact LinearMap.det_toMatrix _ _

theorem trace_clmMatrix (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    Matrix.trace (clmMatrix D) = Channel.operatorTrace D := by
  change _ = LinearMap.trace ℝ (EuclideanSpace ℝ ι) D.toLinearMap
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun ι ℝ).toBasis]
  rfl

theorem clmFrobeniusSq_eq_sum (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    clmFrobeniusSq D = ∑ j, ‖D (EuclideanSpace.single j 1)‖ ^ 2 := by
  unfold clmFrobeniusSq frobeniusSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [clmMatrix_apply]

theorem matrixCLM_single_apply (A : Matrix ι ι ℝ) (i j : ι) :
    matrixCLM A (EuclideanSpace.single j 1) i = A i j := by
  have h := gaussianMatrixLinearMap_apply A (EuclideanSpace.single j 1) i
  change gaussianMatrixLinearMap A (EuclideanSpace.single j 1) i = _
  rw [h]
  simp [PiLp.inner_apply]

theorem clmMatrix_matrixCLM (A : Matrix ι ι ℝ) : clmMatrix (matrixCLM A) = A := by
  ext i j
  rw [clmMatrix_apply, matrixCLM_single_apply]

/-- The actual normalized posterior covariance matrix, with the type `Matrix ι ι ℝ`; this is
`Posterior.channelCovarianceMatrix` (`C_s(z)` in the manuscript). -/
def channelCovMat (s : ℝ) (z : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  channelCovarianceMatrix prior s z

omit [DecidableEq ι] in
/-- The actual posterior covariance operator is the operator of the actual covariance matrix. -/
theorem posteriorCovariance_eq_matrixCLM (s : ℝ) (z : EuclideanSpace ℝ ι) :
    Channel.posteriorCovariance prior s z = matrixCLM (channelCovMat prior s z) := by
  ext g : 1
  exact (SqrtDiffusion.Tests.gaussianMatrixLinearMap_channelCovariance prior s z g).symm

theorem clmMatrix_posteriorCovariance (s : ℝ) (z : EuclideanSpace ℝ ι) :
    clmMatrix (Channel.posteriorCovariance prior s z) = channelCovMat prior s z := by
  rw [posteriorCovariance_eq_matrixCLM, clmMatrix_matrixCLM]

omit [DecidableEq ι] in
theorem channelCovMat_posSemidef (s : ℝ) (z : EuclideanSpace ℝ ι) :
    (channelCovMat prior s z).PosSemidef :=
  SqrtDiffusion.Tests.channelCovarianceMatrix_posSemidef prior s z

theorem trace_channelCovMat (s : ℝ) (z : EuclideanSpace ℝ ι) :
    Matrix.trace (channelCovMat prior s z) =
      Channel.operatorTrace (Channel.posteriorCovariance prior s z) := by
  rw [← trace_clmMatrix, clmMatrix_posteriorCovariance]

theorem clmFrobeniusSq_posteriorCovariance (s : ℝ) (z : EuclideanSpace ℝ ι) :
    clmFrobeniusSq (Channel.posteriorCovariance prior s z) =
      frobeniusSq (channelCovMat prior s z) := by
  rw [clmFrobeniusSq, clmMatrix_posteriorCovariance]

end Matrices

/-! ### The Euler map: monotonicity, injectivity and Jacobian -/

/-- The Euler map `z ↦ Z^E(u) = z + (v - 1) m_s(z)`, `v = e^τ`, `u = s + τ`. -/
def eulerMap (s τ : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  z + (Real.exp τ - 1) • Channel.posteriorMean prior s z

theorem channelEulerPoint_zero_eq_eulerMap (s τ : ℝ) (z : EuclideanSpace ℝ ι) :
    channelEulerPoint prior s τ z 0 = eulerMap prior s τ z := by
  simp [channelEulerPoint, eulerMap]

/-- The derivative `D_z Z^E(u) = I + (v - 1) C_s(z)` of the Euler map. -/
def eulerJacobian (s τ : ℝ) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ContinuousLinearMap.id ℝ _ + (Real.exp τ - 1) • Channel.posteriorCovariance prior s z

theorem hasFDerivAt_eulerMap (hμ : MemLp id 2 prior) (s τ : ℝ) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (eulerMap prior s τ) (eulerJacobian prior s τ z) z := by
  have h1 := (Channel.hasFDerivAt_posteriorMean prior hμ s z).const_smul (Real.exp τ - 1)
  have h2 := (hasFDerivAt_id z).add h1
  exact h2

theorem continuous_eulerMap (hμ : MemLp id 2 prior) (s τ : ℝ) :
    Continuous (eulerMap prior s τ) :=
  continuous_iff_continuousAt.2 fun z => (hasFDerivAt_eulerMap prior hμ s τ z).continuousAt

/-- The posterior mean is monotone: `⟪m_s(z) - m_s(z'), z - z'⟫ ≥ 0`. -/
theorem inner_posteriorMean_sub_nonneg (hμ : MemLp id 2 prior) (s : ℝ)
    (z z' : EuclideanSpace ℝ ι) :
    0 ≤ ⟪Channel.posteriorMean prior s z - Channel.posteriorMean prior s z', z - z'⟫ := by
  set d := z - z' with hd
  let γ : ℝ → EuclideanSpace ℝ ι := fun θ => z' + θ • d
  have hγ : ∀ θ, HasDerivAt γ d θ := fun θ => by
    have h := ((hasDerivAt_id θ).smul_const d).const_add z'
    show HasDerivAt (fun θ => z' + θ • d) d θ
    simpa using h
  let φ : ℝ → ℝ := fun θ => ⟪Channel.posteriorMean prior s (γ θ), d⟫
  have hφ : ∀ θ, HasDerivAt φ ⟪Channel.posteriorCovariance prior s (γ θ) d, d⟫ θ := by
    intro θ
    have h1 := (Channel.hasFDerivAt_posteriorMean prior hμ s (γ θ)).comp_hasDerivAt θ (hγ θ)
    have h2 := h1.inner ℝ (hasDerivAt_const θ d)
    simpa [φ] using h2
  have hmono : Monotone φ := by
    apply monotone_of_deriv_nonneg
    · exact fun θ => (hφ θ).differentiableAt
    · intro θ
      rw [(hφ θ).deriv]
      exact Channel.posteriorCovariance_nonneg prior s (γ θ) d
  have h01 : φ 0 ≤ φ 1 := hmono zero_le_one
  have e0 : γ 0 = z' := by simp [γ]
  have e1 : γ 1 = z := by simp [γ, hd]
  simp only [φ, e0, e1] at h01
  rw [inner_sub_left]
  linarith

/-- Strong monotonicity of the Euler map, `⟪Z^E(z) - Z^E(z'), z - z'⟫ ≥ |z - z'|²`, the
consequence of `D_z Z^E ⪰ I` used for injectivity and properness. -/
theorem norm_sq_le_inner_eulerMap_sub (hμ : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 ≤ τ)
    (z z' : EuclideanSpace ℝ ι) :
    ‖z - z'‖ ^ 2 ≤ ⟪eulerMap prior s τ z - eulerMap prior s τ z', z - z'⟫ := by
  have hv : 0 ≤ Real.exp τ - 1 := by
    have := Real.one_le_exp hτ
    linarith
  have h := inner_posteriorMean_sub_nonneg prior hμ s z z'
  have heq : eulerMap prior s τ z - eulerMap prior s τ z' = (z - z') +
      (Real.exp τ - 1) • (Channel.posteriorMean prior s z - Channel.posteriorMean prior s z') := by
    unfold eulerMap
    module
  rw [heq, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  nlinarith

/-- The Euler map expands distances: `|z - z'| ≤ |Z^E(z) - Z^E(z')|`. -/
theorem norm_sub_le_norm_eulerMap_sub (hμ : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 ≤ τ)
    (z z' : EuclideanSpace ℝ ι) : ‖z - z'‖ ≤ ‖eulerMap prior s τ z - eulerMap prior s τ z'‖ := by
  have h := norm_sq_le_inner_eulerMap_sub prior hμ s τ hτ z z'
  have h2 := real_inner_le_norm (eulerMap prior s τ z - eulerMap prior s τ z') (z - z')
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < ‖z - z'‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  nlinarith [mul_lt_mul_of_pos_right hlt hpos]

theorem antilipschitzWith_eulerMap (hμ : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 ≤ τ) :
    AntilipschitzWith 1 (eulerMap prior s τ) := by
  refine AntilipschitzWith.of_le_mul_dist fun z z' => ?_
  simpa [dist_eq_norm] using norm_sub_le_norm_eulerMap_sub prior hμ s τ hτ z z'

/-- Collision argument for perturbed Euler maps: if `Δ` is `K`-Lipschitz on `S` with `K < 1`, then
`z ↦ Z^E(u) + Δ(z)` is injective on `S`. Indeed a collision gives
`|z - z'| ≤ |Z^E(z) - Z^E(z')| = |Δ(z') - Δ(z)| ≤ K |z - z'|` (compare the injectivity
arguments of `app:scaled-coefficients-injectivity`). -/
theorem injOn_eulerMap_add_of_lipschitzOn (hμ : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 ≤ τ)
    {Δ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {S : Set (EuclideanSpace ℝ ι)} {K : NNReal}
    (hK : K < 1) (hΔ : LipschitzOnWith K Δ S) :
    Set.InjOn (fun z => eulerMap prior s τ z + Δ z) S := by
  intro z hz z' hz' h
  have h1 := norm_sub_le_norm_eulerMap_sub prior hμ s τ hτ z z'
  have h2 : eulerMap prior s τ z - eulerMap prior s τ z' = Δ z' - Δ z := by
    have h3 : eulerMap prior s τ z - eulerMap prior s τ z' - (Δ z' - Δ z) =
        (eulerMap prior s τ z + Δ z) - (eulerMap prior s τ z' + Δ z') := by abel
    have h4 : (eulerMap prior s τ z + Δ z) - (eulerMap prior s τ z' + Δ z') = 0 :=
      sub_eq_zero.2 h
    rw [h4] at h3
    exact sub_eq_zero.1 h3
  have h5 : ‖Δ z' - Δ z‖ ≤ K * ‖z - z'‖ := by
    have := hΔ.dist_le_mul z' hz' z hz
    rw [dist_eq_norm, dist_eq_norm, ← norm_neg (z' - z), neg_sub] at this
    exact this
  rw [h2] at h1
  have hK1 : (K : ℝ) < 1 := by exact_mod_cast hK
  have h6 : ‖z - z'‖ ≤ 0 := by nlinarith [norm_nonneg (z - z')]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h6)

/-- Injectivity of the Euler map (first claim of `lem:euler-density`). -/
theorem injective_eulerMap (hμ : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 ≤ τ) :
    Function.Injective (eulerMap prior s τ) :=
  (antilipschitzWith_eulerMap prior hμ s τ hτ).injective

/-- Properness of the Euler map (second claim of the proof of `lem:euler-density`). -/
theorem isProperMap_eulerMap (hμ : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 ≤ τ) :
    IsProperMap (eulerMap prior s τ) := by
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨continuous_eulerMap prior hμ s τ, ?_⟩
  rw [← Metric.cobounded_eq_cocompact]
  exact (antilipschitzWith_eulerMap prior hμ s τ hτ).tendsto_cobounded

theorem measurable_eulerMap (hμ : MemLp id 2 prior) (s τ : ℝ) :
    Measurable (eulerMap prior s τ) :=
  (continuous_eulerMap prior hμ s τ).measurable


/-! ### `lem:euler-density`: the density distortion of the Euler map -/

section EulerDensityBound

variable [DecidableEq ι]

theorem det_eulerJacobian (s τ : ℝ) (z : EuclideanSpace ℝ ι) :
    (eulerJacobian prior s τ z).det =
      (1 + (Real.exp τ - 1) • channelCovMat prior s z).det := by
  rw [← det_clmMatrix, eulerJacobian, clmMatrix_add, clmMatrix_smul, clmMatrix_id,
    clmMatrix_posteriorCovariance]

/-- **`lem:euler-density`, multiplicative form.** For `τ ≥ 0` and every starting point `z`,
`q_s(z) ≤ q_u(Z^E(u)) · det D_zZ^E(u) · exp((v-1)²/2 · (tr C_s + |C_s|_F²))`, `u = s + τ`,
`v = e^τ`. Here `q_s = Channel.outputDensity prior s`, the Lebesgue density of
`Channel.outputLaw prior s`, and `D_zZ^E(u) = I + (v-1) C_s(z)` is the actual derivative
(`hasFDerivAt_eulerMap`). -/
theorem outputDensity_le_eulerMap (s τ : ℝ) (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ ι) :
    Channel.outputDensity prior s z ≤
      Channel.outputDensity prior (s + τ) (eulerMap prior s τ z) *
        (eulerJacobian prior s τ z).det *
        Real.exp ((Real.exp τ - 1) ^ 2 / 2 *
          (Matrix.trace (channelCovMat prior s z) + frobeniusSq (channelCovMat prior s z))) := by
  have hc : 0 ≤ Real.exp τ - 1 := by
    have := Real.one_le_exp hτ
    linarith
  set A := channelCovMat prior s z with hAdef
  have hA : A.PosSemidef := channelCovMat_posSemidef prior s z
  set c := Real.exp τ - 1 with hcdef
  have hq := outputDensity_mul_exp_le_channelEulerPoint prior s τ z 0
  rw [channelEulerPoint_zero_eq_eulerMap] at hq
  have hq' : Channel.outputDensity prior s z * Real.exp (-((c * (Real.exp τ + 1)) / 2 *
      Matrix.trace A)) ≤ Channel.outputDensity prior (s + τ) (eulerMap prior s τ z) := by
    have e : -((c * (Real.exp τ + 1)) / 2 * Matrix.trace A) =
        -⟪z - Channel.posteriorMean prior s z, (0 : EuclideanSpace ℝ ι)⟫ -
          ‖(0 : EuclideanSpace ℝ ι)‖ ^ 2 / 2 -
          (Real.exp τ ^ 2 - 1) / 2 * Matrix.trace (channelCovarianceMatrix prior s z) := by
      simp only [inner_zero_right, norm_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, sub_zero]
      rw [hcdef]
      have htr : Matrix.trace (channelCovarianceMatrix prior s z) = Matrix.trace A := rfl
      rw [htr]
      ring
    rw [e]
    exact hq
  have hpos := det_one_add_smul_posSemidef_pos hA c hc
  have hlog := log_det_one_add_ge_of_posSemidef (hA.smul hc)
  rw [Matrix.trace_smul, frobeniusSq_smul, smul_eq_mul] at hlog
  have hexp : Real.exp (c * Matrix.trace A - c ^ 2 * frobeniusSq A / 2) ≤ (1 + c • A).det := by
    calc _ ≤ Real.exp (Real.log (1 + c • A).det) := Real.exp_le_exp.2 hlog
      _ = _ := Real.exp_log hpos
  rw [det_eulerJacobian]
  have hsum : -((c * (Real.exp τ + 1)) / 2 * Matrix.trace A) +
      (c * Matrix.trace A - c ^ 2 * frobeniusSq A / 2) +
      c ^ 2 / 2 * (Matrix.trace A + frobeniusSq A) = 0 := by
    rw [hcdef]; ring
  calc Channel.outputDensity prior s z
      = Channel.outputDensity prior s z * Real.exp (-((c * (Real.exp τ + 1)) / 2 * Matrix.trace A) +
          (c * Matrix.trace A - c ^ 2 * frobeniusSq A / 2) +
          c ^ 2 / 2 * (Matrix.trace A + frobeniusSq A)) := by rw [hsum, Real.exp_zero, mul_one]
    _ = (Channel.outputDensity prior s z * Real.exp (-((c * (Real.exp τ + 1)) / 2 * Matrix.trace A))) *
          Real.exp (c * Matrix.trace A - c ^ 2 * frobeniusSq A / 2) *
          Real.exp (c ^ 2 / 2 * (Matrix.trace A + frobeniusSq A)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ Channel.outputDensity prior (s + τ) (eulerMap prior s τ z) * (1 + c • A).det *
          Real.exp (c ^ 2 / 2 * (Matrix.trace A + frobeniusSq A)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hq' hexp (Real.exp_pos _).le
            (Channel.outputDensity_pos prior (s + τ) (eulerMap prior s τ z)).le)
          (Real.exp_pos _).le

/-- **`lem:euler-density`, logarithmic form.** The density distortion
`log q_s(z) / (q_u(Z^E(u)) det D_zZ^E(u))` is at most `(v-1)²/2 (tr C_s + |C_s|_F²)`. -/
theorem log_outputDensity_div_le_eulerMap (s τ : ℝ) (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ ι) :
    Real.log (Channel.outputDensity prior s z /
        (Channel.outputDensity prior (s + τ) (eulerMap prior s τ z) *
          (eulerJacobian prior s τ z).det)) ≤
      (Real.exp τ - 1) ^ 2 / 2 *
        (Matrix.trace (channelCovMat prior s z) + frobeniusSq (channelCovMat prior s z)) := by
  have hc : 0 ≤ Real.exp τ - 1 := by
    have := Real.one_le_exp hτ
    linarith
  have hdet : 0 < (eulerJacobian prior s τ z).det := by
    rw [det_eulerJacobian]
    exact det_one_add_smul_posSemidef_pos (channelCovMat_posSemidef prior s z) _ hc
  have hqu := Channel.outputDensity_pos prior (s + τ) (eulerMap prior s τ z)
  have hqs := Channel.outputDensity_pos prior s z
  have h := outputDensity_le_eulerMap prior s τ hτ z
  rw [Real.log_le_iff_le_exp (div_pos hqs (mul_pos hqu hdet)), div_le_iff₀ (mul_pos hqu hdet)]
  linarith [mul_comm (Channel.outputDensity prior (s + τ) (eulerMap prior s τ z) *
    (eulerJacobian prior s τ z).det) (Real.exp ((Real.exp τ - 1) ^ 2 / 2 *
    (Matrix.trace (channelCovMat prior s z) + frobeniusSq (channelCovMat prior s z))))]

end EulerDensityBound

/-! ### `lem:perturbed-euler-density`: perturbed Euler maps -/

theorem exp_sub_one_le_two_mul {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : Real.exp τ - 1 ≤ 2 * τ := by
  have hconv := convexOn_exp.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ)) h0 (sub_nonneg.2 h1)
    (by ring : τ + (1 - τ) = 1)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at hconv
  have he := Real.exp_one_lt_three
  nlinarith

section PerturbedEulerDensityBound

variable [DecidableEq ι]

/-- **`lem:perturbed-euler-density`.** Fix `u = s + τ` with `0 ≤ τ ≤ 1`, a starting point `z`,
a displacement `Δ` and a linear map `D` (the derivative `DΔ(z)` of a `C¹` perturbation) with
`|D|_F² ≤ 1/4`, i.e. `|D|_F ≤ 1/2`. Then `det(D_zZ^E(u) + D) > 0` and
`q_s(z) ≤ q_u(Z^E(u)+Δ) · det(D_zZ^E(u) + D) · exp(r_s·Δ - tr D +
4 (τ² tr C_s + τ² |C_s|_F² + |Δ|² + |D|_F²))`, with `r_s = z - m_s(z)` the denoising
residual and the explicit absolute constant `C = 4`. Injectivity of the perturbed map is not
needed for this pointwise inequality; it enters only the change of variables. -/
theorem outputDensity_le_perturbedEulerPoint (s τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (z Δ : EuclideanSpace ℝ ι) (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hD : clmFrobeniusSq D ≤ 1 / 4) :
    0 < (eulerJacobian prior s τ z + D).det ∧
      Channel.outputDensity prior s z ≤
        Channel.outputDensity prior (s + τ) (channelEulerPoint prior s τ z Δ) *
          (eulerJacobian prior s τ z + D).det *
          Real.exp (⟪z - Channel.posteriorMean prior s z, Δ⟫ - Channel.operatorTrace D +
            4 * (τ ^ 2 * Matrix.trace (channelCovMat prior s z) +
              τ ^ 2 * frobeniusSq (channelCovMat prior s z) + ‖Δ‖ ^ 2 + clmFrobeniusSq D)) := by
  have hc : 0 ≤ Real.exp τ - 1 := by
    have := Real.one_le_exp hτ0
    linarith
  have hc2 : Real.exp τ - 1 ≤ 2 * τ := exp_sub_one_le_two_mul hτ0 hτ1
  set A := channelCovMat prior s z with hAdef
  have hA : A.PosSemidef := channelCovMat_posSemidef prior s z
  set c := Real.exp τ - 1 with hcdef
  set N := clmMatrix D with hNdef
  have hN : frobeniusSq N ≤ 1 / 4 := hD
  have hdetJ : (eulerJacobian prior s τ z + D).det = (1 + c • A + N).det := by
    rw [← det_clmMatrix, clmMatrix_add, eulerJacobian, clmMatrix_add, clmMatrix_smul, clmMatrix_id,
      clmMatrix_posteriorCovariance]
  obtain ⟨hpos, hlog⟩ := log_det_add_ge N hA c hc hN
  refine ⟨by rw [hdetJ]; exact hpos, ?_⟩
  rw [hdetJ]
  have hq := outputDensity_mul_exp_le_channelEulerPoint prior s τ z Δ
  have htr : Matrix.trace (channelCovarianceMatrix prior s z) = Matrix.trace A := rfl
  rw [htr] at hq
  have hTnn : 0 ≤ Matrix.trace A := hA.trace_nonneg
  have hFnn : 0 ≤ frobeniusSq A := frobeniusSq_nonneg A
  have hNnn : 0 ≤ frobeniusSq N := frobeniusSq_nonneg N
  have hexp : Real.exp (c * Matrix.trace A - c ^ 2 * frobeniusSq A / 2 + Matrix.trace N -
      c * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq N) - frobeniusSq N) ≤
      (1 + c • A + N).det := by
    calc _ ≤ Real.exp (Real.log (1 + c • A + N).det) := Real.exp_le_exp.2 hlog
      _ = _ := Real.exp_log hpos
  have htrN : Matrix.trace N = Channel.operatorTrace D := trace_clmMatrix D
  set r := ⟪z - Channel.posteriorMean prior s z, Δ⟫ with hr
  -- the exponent bookkeeping
  have hyoung : c * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq N) ≤
      c ^ 2 * frobeniusSq A / 2 + frobeniusSq N / 2 := by
    have h1 := Real.sq_sqrt hFnn
    have h2 := Real.sq_sqrt hNnn
    nlinarith [sq_nonneg (c * Real.sqrt (frobeniusSq A) - Real.sqrt (frobeniusSq N))]
  have hc3 : c ^ 2 ≤ 4 * τ ^ 2 := by nlinarith
  have hsum : 0 ≤ (-r - ‖Δ‖ ^ 2 / 2 - (Real.exp τ ^ 2 - 1) / 2 * Matrix.trace A) +
      (c * Matrix.trace A - c ^ 2 * frobeniusSq A / 2 + Matrix.trace N -
        c * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq N) - frobeniusSq N) +
      (r - Matrix.trace N + 4 * (τ ^ 2 * Matrix.trace A + τ ^ 2 * frobeniusSq A + ‖Δ‖ ^ 2 +
        frobeniusSq N)) := by
    have e : -(Real.exp τ ^ 2 - 1) / 2 = c - c * (Real.exp τ + 1) / 2 - c + 0 := by
      rw [hcdef]; ring
    have hv : (Real.exp τ ^ 2 - 1) / 2 = c + c ^ 2 / 2 := by rw [hcdef]; ring
    rw [hv]
    nlinarith [mul_nonneg hTnn (sq_nonneg (2 * τ)), mul_nonneg hTnn (sub_nonneg.2 hc3),
      mul_nonneg hFnn (sub_nonneg.2 hc3), sq_nonneg ‖Δ‖]
  calc Channel.outputDensity prior s z
      ≤ Channel.outputDensity prior s z * Real.exp ((-r - ‖Δ‖ ^ 2 / 2 -
          (Real.exp τ ^ 2 - 1) / 2 * Matrix.trace A) +
          (c * Matrix.trace A - c ^ 2 * frobeniusSq A / 2 + Matrix.trace N -
            c * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq N) - frobeniusSq N) +
          (r - Matrix.trace N + 4 * (τ ^ 2 * Matrix.trace A + τ ^ 2 * frobeniusSq A + ‖Δ‖ ^ 2 +
            frobeniusSq N))) := by
        have h1 : 1 ≤ Real.exp ((-r - ‖Δ‖ ^ 2 / 2 - (Real.exp τ ^ 2 - 1) / 2 * Matrix.trace A) +
          (c * Matrix.trace A - c ^ 2 * frobeniusSq A / 2 + Matrix.trace N -
            c * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq N) - frobeniusSq N) +
          (r - Matrix.trace N + 4 * (τ ^ 2 * Matrix.trace A + τ ^ 2 * frobeniusSq A + ‖Δ‖ ^ 2 +
            frobeniusSq N))) := Real.one_le_exp hsum
        have := Channel.outputDensity_pos prior s z
        nlinarith
    _ = (Channel.outputDensity prior s z * Real.exp (-r - ‖Δ‖ ^ 2 / 2 -
          (Real.exp τ ^ 2 - 1) / 2 * Matrix.trace A)) *
        Real.exp (c * Matrix.trace A - c ^ 2 * frobeniusSq A / 2 + Matrix.trace N -
          c * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq N) - frobeniusSq N) *
        Real.exp (r - Matrix.trace N + 4 * (τ ^ 2 * Matrix.trace A + τ ^ 2 * frobeniusSq A +
          ‖Δ‖ ^ 2 + frobeniusSq N)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ Channel.outputDensity prior (s + τ) (channelEulerPoint prior s τ z Δ) * (1 + c • A + N).det *
        Real.exp (r - Matrix.trace N + 4 * (τ ^ 2 * Matrix.trace A + τ ^ 2 * frobeniusSq A +
          ‖Δ‖ ^ 2 + frobeniusSq N)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hq hexp (Real.exp_pos _).le
            (Channel.outputDensity_pos prior (s + τ) (channelEulerPoint prior s τ z Δ)).le)
          (Real.exp_pos _).le
    _ = _ := by rw [htrN]; rfl


/-- `lem:perturbed-euler-density` with the hypothesis written as `|D|_F ≤ 1/2`. -/
theorem outputDensity_le_perturbedEulerPoint_of_frobenius_le (s τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (z Δ : EuclideanSpace ℝ ι)
    (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hD : Real.sqrt (clmFrobeniusSq D) ≤ 1 / 2) :
    0 < (eulerJacobian prior s τ z + D).det ∧
      Channel.outputDensity prior s z ≤
        Channel.outputDensity prior (s + τ) (channelEulerPoint prior s τ z Δ) *
          (eulerJacobian prior s τ z + D).det *
          Real.exp (⟪z - Channel.posteriorMean prior s z, Δ⟫ - Channel.operatorTrace D +
            4 * (τ ^ 2 * Matrix.trace (channelCovMat prior s z) +
              τ ^ 2 * frobeniusSq (channelCovMat prior s z) + ‖Δ‖ ^ 2 + clmFrobeniusSq D)) :=
  outputDensity_le_perturbedEulerPoint prior s τ hτ0 hτ1 z Δ D
    ((Real.sqrt_le_iff.1 hD).2.trans (by norm_num))

/-- **`lem:perturbed-euler-density`, logarithmic form (`eq:query-density`).** -/
theorem log_outputDensity_div_le_perturbedEulerPoint (s τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (z Δ : EuclideanSpace ℝ ι) (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hD : clmFrobeniusSq D ≤ 1 / 4) :
    Real.log (Channel.outputDensity prior s z /
        (Channel.outputDensity prior (s + τ) (channelEulerPoint prior s τ z Δ) *
          (eulerJacobian prior s τ z + D).det)) ≤
      ⟪z - Channel.posteriorMean prior s z, Δ⟫ - Channel.operatorTrace D +
        4 * (τ ^ 2 * Matrix.trace (channelCovMat prior s z) +
          τ ^ 2 * frobeniusSq (channelCovMat prior s z) + ‖Δ‖ ^ 2 + clmFrobeniusSq D) := by
  obtain ⟨hdet, h⟩ := outputDensity_le_perturbedEulerPoint prior s τ hτ0 hτ1 z Δ D hD
  have hqu := Channel.outputDensity_pos prior (s + τ) (channelEulerPoint prior s τ z Δ)
  have hqs := Channel.outputDensity_pos prior s z
  rw [Real.log_le_iff_le_exp (div_pos hqs (mul_pos hqu hdet)), div_le_iff₀ (mul_pos hqu hdet)]
  linarith [mul_comm (Channel.outputDensity prior (s + τ) (channelEulerPoint prior s τ z Δ) *
    (eulerJacobian prior s τ z + D).det) (Real.exp (⟪z - Channel.posteriorMean prior s z, Δ⟫ -
      Channel.operatorTrace D + 4 * (τ ^ 2 * Matrix.trace (channelCovMat prior s z) +
        τ ^ 2 * frobeniusSq (channelCovMat prior s z) + ‖Δ‖ ^ 2 + clmFrobeniusSq D)))]

omit [DecidableEq ι] in
theorem channelEulerPoint_eq_eulerMap_add (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    channelEulerPoint prior s τ z Δ = eulerMap prior s τ z + Δ := by
  simp [channelEulerPoint, eulerMap, add_assoc]

omit [DecidableEq ι] in
/-- The derivative of the perturbed Euler map `z ↦ Z^E(u) + Δ(z)` is `D_zZ^E(u) + DΔ(z)`. -/
theorem hasFDerivAt_eulerMap_add (hμ : MemLp id 2 prior) (s τ : ℝ)
    {Δ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {z : EuclideanSpace ℝ ι}
    (hΔ : HasFDerivAt Δ D z) :
    HasFDerivAt (fun z => eulerMap prior s τ z + Δ z) (eulerJacobian prior s τ z + D) z :=
  (hasFDerivAt_eulerMap prior hμ s τ z).add hΔ

end PerturbedEulerDensityBound

end SqrtDiffusion.Posterior
