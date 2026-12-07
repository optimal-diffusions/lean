import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCertCleanArith
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCert

/-!
# `prop:predictor-certificate` (ii) in the manuscript's form: `predictor_certificate_approx_ii_clean`

`docs/implementation/T5-v3-predcert-clean.md`.  For the coarse local step of the forward KL program (hypotheses of `predictor_certificate_approx`, `DirApproxV3KLPredCert`) and a starting weight
`w ∈ [0,1]` against `q_s` (`μ = w q_s`, or any finite `μ ≤ q_s`), the probability of the first prescribed score exception is at most

* `K 𝔏₂⁹ h ε_sc²/η` (`K = dirKLPredScoreConst S`, an absolute constant: `256 C₀⁴ C_dom/(c_cov² c_a) + 1152 e³ C₀/c_a`), on the retention event `dirKLPredRetAll` of the density comparison, plus
* `μ(univ) · 280 C₀⁴ e^{-𝔏₁/4}`, the weighted probability of the exceptional events of randomization of the density comparison (the complement of `dirKLPredRetAll`).

* `predictor_certificate_approx_ii_clean` (any finite `μ ≤ q_s`), `predictor_certificate_approx_ii_clean_weight` (`μ = w q_s`, `μ(univ) ≤ 1`),
  `predictor_certificate_approx_ii_clean_pow` (the power `𝔏₂^{n+9}`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u

section Main

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1)
  {h : ℝ} (hF : S.hF < h) (hhi : h ≤ S.hC)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
include G hκ hκmix hF hhi hprior hscore hass hu

/-- **`prop:predictor-certificate` (ii) in the manuscript's form** (any finite restricted measure `μ ≤ q_s` of starting points).
The `μ ⊗ ν`-mass of a first prescribed score exception on the retention event of the density comparison is at most `K 𝔏₂⁹ h ε_sc²/η`; the complement of the
retention event has mass at most `μ(univ) · 280 C₀⁴ e^{-𝔏₁/4}`; hence the mass of the first prescribed score exception is at most the sum. -/
theorem predictor_certificate_approx_ii_clean
    (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsFiniteMeasure μ] (hmu : μ ≤ Channel.outputLaw prior s) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d)))
        (dirKLPredFirstScoreException S h prior score s ∩ dirKLPredRetAll S h prior score s) ≤
        ENNReal.ofReal (dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta) ∧
      (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d))) (dirKLPredRetAll S h prior score s)ᶜ ≤
        μ univ * ENNReal.ofReal (280 * S.c.C0 ^ 4 * Real.exp (-S.L1 / 4)) ∧
      (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d)))
          (dirKLPredFirstScoreException S h prior score s) ≤
        ENNReal.ofReal (dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta) +
          μ univ * ENNReal.ofReal (280 * S.c.C0 ^ 4 * Real.exp (-S.L1 / 4)) := by
  have hlo : S.hF ≤ h := hF.le
  obtain ⟨h1, h2⟩ := (predictor_certificate_approx G hκ hκmix hF hhi prior hprior score hscore s umax εsc hass hu).2.1
    μ hmu
  have h1' := h1.trans (dirKLPredScoreBound_le_clean G hlo hhi εsc)
  have h2' := h2.trans (dirKLPredRandBound_le_exp hlo μ)
  refine ⟨h1', h2', ?_⟩
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add h1' h2'))
  intro q hq
  by_cases hr : q ∈ dirKLPredRetAll S h prior score s
  · exact Or.inl ⟨hq, hr⟩
  · exact Or.inr hr

/-- **The same for a starting weight `w ∈ [0, 1]` against `q_s`** (`μ = w q_s`, `μ(univ) ≤ 1`): the probability of a first prescribed score exception is at most
`K 𝔏₂⁹ h ε_sc²/η + 280 C₀⁴ e^{-𝔏₁/4}`. -/
theorem predictor_certificate_approx_ii_clean_weight
    (w : EuclideanSpace ℝ (Fin S.data.d) → ℝ) (hw : Measurable w) (hw01 : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    (((Channel.outputLaw prior s).withDensity fun x => ENNReal.ofReal (w x)).prod
        (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d)))
        (dirKLPredFirstScoreException S h prior score s) ≤
      ENNReal.ofReal (dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta) +
        ENNReal.ofReal (280 * S.c.C0 ^ 4 * Real.exp (-S.L1 / 4)) := by
  set μ : Measure (EuclideanSpace ℝ (Fin S.data.d)) :=
    (Channel.outputLaw prior s).withDensity fun x => ENNReal.ofReal (w x) with hμ
  have hmu : μ ≤ Channel.outputLaw prior s := by
    conv_rhs => rw [← withDensity_one (μ := Channel.outputLaw prior s)]
    exact withDensity_mono (Filter.Eventually.of_forall fun x => by
      simpa using ENNReal.ofReal_le_one.2 (hw01 x).2)
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hmu
  have hμ1 : μ univ ≤ 1 := by
    have := Measure.le_iff'.1 hmu univ
    simpa using this
  refine (predictor_certificate_approx_ii_clean G hκ hκmix hF hhi prior hprior score hscore s umax εsc hass hu μ
    hmu).2.2.trans ?_
  have : μ univ * ENNReal.ofReal (280 * S.c.C0 ^ 4 * Real.exp (-S.L1 / 4)) ≤
      1 * ENNReal.ofReal (280 * S.c.C0 ^ 4 * Real.exp (-S.L1 / 4)) := by gcongr
  rw [one_mul] at this
  exact add_le_add le_rfl this

/-- **The manuscript's `𝔏₂^C h ε_sc²/η`**: with `n` such that `K ≤ 𝔏₂ⁿ` (`dirKLPredScoreConst_le_pow`; `n` depends only on `C₀, c_a, c_cov`), the mass of the first prescribed score
exception under the weight `w` is at most `𝔏₂^{n+9} h ε_sc²/η + 280 C₀⁴ e^{-𝔏₁/4}`. -/
theorem predictor_certificate_approx_ii_clean_pow {n : ℕ} (hn : dirKLPredScoreConst S ≤ S.L2 ^ n)
    (w : EuclideanSpace ℝ (Fin S.data.d) → ℝ) (hw : Measurable w) (hw01 : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    (((Channel.outputLaw prior s).withDensity fun x => ENNReal.ofReal (w x)).prod
        (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d)))
        (dirKLPredFirstScoreException S h prior score s) ≤
      ENNReal.ofReal (S.L2 ^ (n + 9) * h * εsc ^ 2 / S.eta) +
        ENNReal.ofReal (280 * S.c.C0 ^ 4 * Real.exp (-S.L1 / 4)) := by
  refine (predictor_certificate_approx_ii_clean_weight G hκ hκmix hF hhi prior hprior score hscore s umax εsc hass hu
    w hw hw01).trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hη := S.eta_pos'
  have hh : 0 < h := S.sched.hF_pos.trans hF
  have hL2 := S.L2_pos
  have hX : 0 ≤ h * εsc ^ 2 / S.eta := by positivity
  calc dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta
      = (dirKLPredScoreConst S * S.L2 ^ 9) * (h * εsc ^ 2 / S.eta) := by ring
    _ ≤ (S.L2 ^ n * S.L2 ^ 9) * (h * εsc ^ 2 / S.eta) := by gcongr
    _ = S.L2 ^ (n + 9) * h * εsc ^ 2 / S.eta := by ring

end Main

end SqrtDiffusion.Algorithm.DirectApprox
