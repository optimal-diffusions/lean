import SqrtDiffusion.Algorithm.V3SamplerMain
import SqrtDiffusion.Algorithm.V3SamplerClaimC
import SqrtDiffusion.Algorithm.V3SamplerClaimD

/-! # `thm:main` for the concrete v3 sampler

`docs/implementation/V3-sampler.md`.  `main_theorem_v3`: for the sampler of `V3SamplerDef` (concrete adaptive loop on the nested grid,
predictor and tests of the T5 layer, exact-transition comparison process, implementation kernel `Kc` for the corrector), with the
parameters of the universal table `EarlyChoiceV3`,

`TV(π̂, π_δ) ≤ 5ξ + 4 B ε_sc + 3 n₀ L_c / N`,   `B = C_B √(d⋆/n₀) 𝔏₀^𝖻`,   `L_c = 𝔏₀^𝖼`.

Claims B, C, D and all arithmetic are proved (Claims C, D from the T5/V3 pieces); the only non-structural hypothesis is Claim A,
`ClaimAHyp`, on the corrector kernels.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder Set
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.V3Comparison SqrtDiffusion.Parameters.V3Arith SqrtDiffusion.Algorithm.DirectApprox.KLParamTable

variable (T : EarlyChoiceV3) (data : ProblemData) (sched : ReferenceSchedule T.c data)

/-- **`thm:main`** (`eq:tv-bound`) for the concrete v3 sampler. -/
theorem main_theorem_v3
    (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
    (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
    (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) [SamplerHyp (T.S data sched) prior score]
    (εsc : ℝ) (hεsc : 0 ≤ εsc)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
    (N : ℕ) (hN : 1 ≤ N)
    (Kc : Item → Kernel (Pt (T.S data sched) × Seeds (T.S data sched)) (Pt (T.S data sched)))
    [∀ c, IsMarkovKernel (Kc c)]
    (hA : ClaimAHyp prior score (v3TF T data sched prior (lintegral_sq_le prior hmem _ hm)) Kc T.P.CA sched.eta
      (aLocOf T data sched)) :
    totalVariationDistance
      ((finiteHistoryLaw (X := fun _ : ℕ => Rec (T.S data sched)) (mu0 (T.S data sched))
        (kap (T.S data sched) prior score N (v3TF T data sched prior (lintegral_sq_le prior hmem _ hm)) Kc false)
        (nMax (T.S data sched))).map (outFun (nMax (T.S data sched))))
      ((prior.prod (stdGaussian (Pt (T.S data sched)))).map
        (fun q => q.1 + Real.sqrt data.delta • q.2)) ≤
      5 * data.xi + 4 * (Bof T data sched * εsc) + 3 * (sched.n0 * Lc T data sched) / N := by
  have L := approxLayer_table T data sched prior hmem hm score εsc hass hdim
  have F := v3_arith T data sched
  have hm' := lintegral_sq_le prior hmem _ hm
  refine main_theorem_v3_of_claims T data sched prior hmem hm score εsc hεsc hass hdim N hN Kc hA
    (qgood prior N T.P.cv) (measurable_qgood prior N T.P.cv) ?_ ?_ ?_ ?_
  · -- Claim C
    have h := claimC_concrete prior score N (v3TF T data sched prior hm') Kc L (Cu T.c) F.Cu_nonneg F.span
      (data.xi ^ 2 / (T.P.Cx * (sched.common.W : ℝ))) F.tail
    exact h
  · intro x hx h0
    exact rej_sub_concrete prior score N (T.toEarlyChoice.cal data sched) (T.toEarlyChoice.calLast data sched)
      L.hprior L.hscore hass x hx h0
  · intro x hx h0
    exact exh_sub_concrete prior score N (T.toEarlyChoice.cal data sched) (T.toEarlyChoice.calLast data sched)
      L.hprior L.hscore hass F.cv_pos.le (F.cv_le) x hx h0
  · exact qgood_second_moment prior score N (v3TF T data sched prior hm') Kc (T.toEarlyChoice.cal data sched)
      (T.toEarlyChoice.calLast data sched) L.hprior hdim L.hscore hass F.cv_pos F.cv_le F.aux F.hexp

/-- **`thm:main` in the form of the document** (`eq:tv-bound`, `C = 5 + 4 C_B`, exponents `𝖻 = bexp`, `𝖼 = cexp` of the table):
`TV ≤ C [ξ + n₀ 𝔏₀^𝖼/N + √(d⋆/n₀) 𝔏₀^𝖻 ε_sc]`. -/
theorem main_theorem_v3_bigO
    (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
    (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
    (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) [SamplerHyp (T.S data sched) prior score]
    (εsc : ℝ) (hεsc : 0 ≤ εsc)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
    (N : ℕ) (hN : 1 ≤ N)
    (Kc : Item → Kernel (Pt (T.S data sched) × Seeds (T.S data sched)) (Pt (T.S data sched)))
    [∀ c, IsMarkovKernel (Kc c)]
    (hA : ClaimAHyp prior score (v3TF T data sched prior (lintegral_sq_le prior hmem _ hm)) Kc T.P.CA sched.eta
      (aLocOf T data sched)) :
    totalVariationDistance
      ((finiteHistoryLaw (X := fun _ : ℕ => Rec (T.S data sched)) (mu0 (T.S data sched))
        (kap (T.S data sched) prior score N (v3TF T data sched prior (lintegral_sq_le prior hmem _ hm)) Kc false)
        (nMax (T.S data sched))).map (outFun (nMax (T.S data sched))))
      ((prior.prod (stdGaussian (Pt (T.S data sched)))).map
        (fun q => q.1 + Real.sqrt data.delta • q.2)) ≤
      (5 + 4 * T.CB) * (data.xi + sched.n0 * sched.common.L0 ^ cexp T data sched / N +
        Real.sqrt (data.dstar / sched.n0) * sched.common.L0 ^ T.bexp * εsc) := by
  refine (main_theorem_v3 T data sched prior hmem hm score εsc hεsc hass hdim N hN Kc hA).trans ?_
  have hCB := T.one_le_CB
  have hξ := data.xi_pos.le
  have hn := sched.n0_pos
  have hL0 := sched.common.one_lt_L0
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 0 ≤ sched.n0 * sched.common.L0 ^ cexp T data sched / N := by positivity
  have h2 : 0 ≤ Real.sqrt (data.dstar / sched.n0) * sched.common.L0 ^ T.bexp * εsc := by positivity
  have e : Bof T data sched * εsc = T.CB * (Real.sqrt (data.dstar / sched.n0) * sched.common.L0 ^ T.bexp * εsc) := by
    unfold Bof; ring
  have e2 : 3 * (sched.n0 * Lc T data sched) / N = 3 * (sched.n0 * sched.common.L0 ^ cexp T data sched / N) := by
    unfold Lc; ring
  rw [e, e2]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ T.CB - 1) h2]

end SqrtDiffusion.Algorithm.V3Sampler
