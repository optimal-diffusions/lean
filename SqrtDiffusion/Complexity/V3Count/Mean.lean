import SqrtDiffusion.Complexity.V3Mmse.Increment
import SqrtDiffusion.Tests.GaussianQuadraticSpectrum
import SqrtDiffusion.Posterior.JeffreysDirectionalBound

/-! # The mean offset along a segment (`lem:auxiliary-failures`, the identity `hC = hC(I+hC)⁻¹ + h²𝒮_h(C)`)

`docs/implementation/V3-count.md`.  For a real positive semidefinite matrix `A` (the normalized posterior
covariance `C_u(x)`), `h > 0` and `𝒮_h(A) = A²(I + hA)⁻¹`, every eigenvalue satisfies
`λ = λ/(1+hλ) + hλ²/(1+hλ) ≤ 1/h + h tr 𝒮_h(A)`, hence `|A v| ≤ (1/h + h tr 𝒮_h(A)) |v|`
(`norm_gaussianMatrixLinearMap_le_inv_add_trace_Smat`).  With `D m_u = C_u`
(`Channel.hasFDerivAt_posteriorMean`) the fundamental theorem of calculus gives, for the segment
`x_θ = x + θΔ`,

  `|m_u(x+Δ) - m_u(x)| ≤ |Δ|/h + h |Δ| ∫₀¹ tr 𝒮_h(C_u(x_θ)) dθ`

(`ofReal_norm_posteriorMean_sub_le`, stated with the lower integral `∫⁻` so that no integrability of
`θ ↦ tr 𝒮_h(C_u(x_θ))` is needed). -/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Complexity.V3Count

open SqrtDiffusion.Complexity.V3Mmse

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A positive semidefinite matrix whose eigenvalues are at most `M` moves vectors by at most `M|v|`. -/
lemma norm_gaussianMatrixLinearMap_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {M : ℝ}
    (hM : ∀ i, hA.isHermitian.eigenvalues i ≤ M) (v : EuclideanSpace ℝ ι) :
    ‖Posterior.gaussianMatrixLinearMap A v‖ ≤ M * ‖v‖ := by
  have hsq : ‖Posterior.gaussianMatrixLinearMap A v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [Tests.gaussianMatrixLinearMap_spectral_norm_sq A hA.isHermitian v, mul_pow,
      ← hA.isHermitian.eigenvectorBasis.repr.norm_map v, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := hA.eigenvalues_nonneg i
    have h1 := hM i
    have : hA.isHermitian.eigenvalues i ^ 2 ≤ M ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((hA.isHermitian.eigenvectorBasis.repr v) i)]
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hv : v = 0 := by ext i; exact (hι.false i).elim
    subst hv
    simp
  · obtain ⟨i⟩ := hι
    have hM0 : 0 ≤ M := (hA.eigenvalues_nonneg i).trans (hM i)
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hM0 (norm_nonneg v))).2

/-- Every eigenvalue is at most `1/h + h tr 𝒮_h(A)`. -/
lemma eigenvalue_le_inv_add_trace_Smat {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {h : ℝ} (hh : 0 < h)
    (i : ι) :
    hA.isHermitian.eigenvalues i ≤ 1 / h + h * Matrix.trace (Smat h A) := by
  set l := hA.isHermitian.eigenvalues i with hl
  have hl0 : 0 ≤ l := hA.eigenvalues_nonneg i
  have hden : 0 < 1 + h * l := by positivity
  have hsum : l ^ 2 / (1 + h * l) ≤ Matrix.trace (Smat h A) := by
    rw [trace_Smat hA hh.le]
    exact Finset.single_le_sum (f := fun j => hA.isHermitian.eigenvalues j ^ 2 /
      (1 + h * hA.isHermitian.eigenvalues j)) (fun j _ => div_nonneg (sq_nonneg _)
        (by have := hA.eigenvalues_nonneg j; positivity)) (Finset.mem_univ i)
  have key : l = l / (1 + h * l) + h * (l ^ 2 / (1 + h * l)) := by
    field_simp
  have h1 : l / (1 + h * l) ≤ 1 / h := by
    rw [div_le_div_iff₀ hden hh]
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hsum hh.le
  linarith

/-- `|A v| ≤ (1/h + h tr 𝒮_h(A)) |v|`. -/
lemma norm_gaussianMatrixLinearMap_le_inv_add_trace_Smat {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {h : ℝ} (hh : 0 < h) (v : EuclideanSpace ℝ ι) :
    ‖Posterior.gaussianMatrixLinearMap A v‖ ≤ (1 / h + h * Matrix.trace (Smat h A)) * ‖v‖ :=
  norm_gaussianMatrixLinearMap_le hA (eigenvalue_le_inv_add_trace_Smat hA hh) v

end Spectral

section Segment

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The covariance is a continuous function of the observation (finite second moment). -/
lemma continuous_posteriorCovariance (hprior : MemLp id 2 prior) (u : ℝ) :
    Continuous (Channel.posteriorCovariance prior u) :=
  continuous_iff_continuousAt.mpr fun z =>
    (Channel.hasFDerivAt_posteriorCovariance_centered prior hprior u z).continuousAt

/-- `|m_u(x+Δ) - m_u(x)| ≤ |Δ|/h + h|Δ| ∫₀¹ tr 𝒮_h(C_u(x + θΔ)) dθ`, in `[0,∞]`. -/
theorem ofReal_norm_posteriorMean_sub_le (hprior : MemLp id 2 prior) (u : ℝ)
    (x Δ : EuclideanSpace ℝ ι) {h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal ‖Channel.posteriorMean prior u (x + Δ) - Channel.posteriorMean prior u x‖ ≤
      ENNReal.ofReal (‖Δ‖ / h) + ENNReal.ofReal (h * ‖Δ‖) *
        ∫⁻ θ in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (Matrix.trace (Smat h (Posterior.channelCovMat prior u (x + θ • Δ)))) := by
  set g : ℝ → EuclideanSpace ℝ ι := fun θ => Channel.posteriorMean prior u (x + θ • Δ) with hg
  set g' : ℝ → EuclideanSpace ℝ ι := fun θ => Channel.posteriorCovariance prior u (x + θ • Δ) Δ with hg'
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' θ) θ := by
    intro θ _
    have h1 := (Channel.hasFDerivAt_posteriorMean prior hprior u (x + θ • Δ)).comp_hasDerivAt θ
      (((hasDerivAt_id θ).smul_const Δ).const_add x)
    rw [one_smul] at h1
    exact h1
  have hC := continuous_posteriorCovariance prior hprior u
  have hcont : Continuous g' := by
    have hpath : Continuous (fun θ : ℝ => x + θ • Δ) := by fun_prop
    exact (hC.comp hpath).clm_apply continuous_const
  have hint : IntervalIntegrable g' volume 0 1 := hcont.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hnorm : ‖g 1 - g 0‖ ≤ ∫ θ in (0 : ℝ)..1, ‖g' θ‖ := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  have hg1 : g 1 = Channel.posteriorMean prior u (x + Δ) := by simp [hg]
  have hg0 : g 0 = Channel.posteriorMean prior u x := by simp [hg]
  rw [hg1, hg0] at hnorm
  have hnc : Continuous fun θ => ‖g' θ‖ := hcont.norm
  have hI : IntegrableOn (fun θ => ‖g' θ‖) (Ioc (0 : ℝ) 1) volume :=
    hnc.integrableOn_Ioc
  have e1 : ENNReal.ofReal (∫ θ in (0 : ℝ)..1, ‖g' θ‖) =
      ∫⁻ θ in Ioc (0 : ℝ) 1, ENNReal.ofReal ‖g' θ‖ := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ => norm_nonneg _)
  refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
  rw [e1]
  have hpt : ∀ θ, ENNReal.ofReal ‖g' θ‖ ≤ ENNReal.ofReal (‖Δ‖ / h) + ENNReal.ofReal (h * ‖Δ‖) *
      ENNReal.ofReal (Matrix.trace (Smat h (Posterior.channelCovMat prior u (x + θ • Δ)))) := by
    intro θ
    have hA := Posterior.channelCovMat_posSemidef prior u (x + θ • Δ)
    have hb := norm_gaussianMatrixLinearMap_le_inv_add_trace_Smat hA hh Δ
    have hCl : g' θ = Posterior.gaussianMatrixLinearMap
        (Posterior.channelCovMat prior u (x + θ • Δ)) Δ := by
      simp only [hg']
      rw [Posterior.posteriorCovariance_eq_matrixCLM]
      rfl
    have htr := trace_Smat_nonneg hA hh.le
    rw [hCl, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hb.trans (le_of_eq ?_))
    field_simp
  calc ∫⁻ θ in Ioc (0 : ℝ) 1, ENNReal.ofReal ‖g' θ‖
      ≤ ∫⁻ θ in Ioc (0 : ℝ) 1, (ENNReal.ofReal (‖Δ‖ / h) + ENNReal.ofReal (h * ‖Δ‖) *
        ENNReal.ofReal (Matrix.trace (Smat h (Posterior.channelCovMat prior u (x + θ • Δ))))) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (‖Δ‖ / h) + ENNReal.ofReal (h * ‖Δ‖) *
        ∫⁻ θ in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (Matrix.trace (Smat h (Posterior.channelCovMat prior u (x + θ • Δ)))) := by
      rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp

end Segment

end SqrtDiffusion.Complexity.V3Count
