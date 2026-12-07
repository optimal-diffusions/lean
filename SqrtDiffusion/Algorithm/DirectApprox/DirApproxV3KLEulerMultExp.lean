import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLEulerMultAsm
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLCompTransferExpDerived

/-!
# Item (iii) at the exponent `ϑ`, exact-score comparison with the multiplicative `lem:kl-euler-moments`

`docs/implementation/T5-v3-euler-mult.md`.  The theorems `dirKLAsm_completeness_exp_of_exact(_wide)` and `dirKLAsm_completeness_exp_of_exact_derived(_wide)`
(`DirApproxV3KLCompTransferExp`, `DirApproxV3KLCompTransferExpDerived`) for the bundled data `DirKLExactCompMult` (margin `mE` for `compEulerFamilyBoundMult`):

* `dirKLAsm_completeness_exp_of_exact_mult`, `dirKLAsm_completeness_exp_of_exact_wide_mult` (`hdisp` an argument);
* `dirKLAsm_completeness_exp_of_exact_derived_mult`, `dirKLAsm_completeness_exp_of_exact_derived_wide_mult` (`hdisp` derived, `X.xe = dirKLExactAux`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData

section ExpMult

variable (S : DirApproxSchedData) {h : ℝ} (prior : Measure (EuclideanSpace ℝ (Fin S.data.d)))
  [IsProbabilityMeasure prior] (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (s : ℝ)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) {N : ℕ} {ϑ : ℝ}

/-- `dirKLAsm_completeness_exp_of_exact` for the multiplicative comparison data `DirKLExactCompMult`. -/
theorem dirKLAsm_completeness_exp_of_exact_mult (hB : DirApproxCompBounds S.A)
    (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    {c0' : ℝ}
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score A.kl c0')
    (X : DirKLExactCompMult prior (schedParams S h) (schedParams_two_le_J S h) s h score A.kl (S.Ec h) c0' q)
    (hdisp : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      (∀ τ < (.auxCov kk pp : DirApproxV3KLSlot (schedParams S h)), q ∈ dirApproxV3KLDecisionSet (schedParams S h)
        (schedParams_two_le_J S h) s h score τ) →
      ‖dirApproxV3VAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score q.1
          (dirApproxV3KLToSeeds q.2).toV3 kk pp - X.xe kk pp‖ ≤ X.δa)
    {r' : ℝ}
    (hr : r' ≤ directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J)
    (hexact : ∀ i : Fin (schedParams S h).J, ∀ t ∈ directCoarsePanel (schedParams S h).J s h i,
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) (schedParams S h).K) d (directCoarsePanel (schedParams S h).J s h i) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard (schedParams_two_le_J S h) s h q.1
        (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) (schedParams S h).K t)‖ ≤ r') :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hcomp, hKLg⟩ := X.comp prior hdisp hh (schedEc_nonneg S hhi A.hEcK) A.hkl.hκ A.hkl.hK0 A.hkl.h3κ hgood hrej hrejKL
  exact dirKLAsm_completeness_exp S prior μ s score hB A hlo hhi q hgood hrej hrejKL (hcomp .startCov)
    (fun l => hcomp (.eulerCov l)) (fun kk pp => hcomp (.auxCov kk pp)) hKLg hr hexact

/-- `dirKLAsm_completeness_exp_of_exact_wide` for `DirKLExactCompMult`. -/
theorem dirKLAsm_completeness_exp_of_exact_wide_mult (hB : DirApproxCompBounds S.A)
    (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    {c0' : ℝ}
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score A.kl c0')
    (X : DirKLExactCompMult prior (schedParams S h) (schedParams_two_le_J S h) s h score A.kl (S.Ec h) c0' q)
    (hdisp : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      (∀ τ < (.auxCov kk pp : DirApproxV3KLSlot (schedParams S h)), q ∈ dirApproxV3KLDecisionSet (schedParams S h)
        (schedParams_two_le_J S h) s h score τ) →
      ‖dirApproxV3VAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score q.1
          (dirApproxV3KLToSeeds q.2).toV3 kk pp - X.xe kk pp‖ ≤ X.δa)
    (hg : WideCert prior S.sched.common.two_le_J s h S.X.Cstar (S.tol h) S.L2 S.d1 q.1 S.J) :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true :=
  dirKLAsm_completeness_exp_of_exact_mult S prior μ s score hB A hlo hhi q hgood hrej hrejKL X hdisp le_rfl
    (schedComp_hexact_wide S prior s h q.1 hlo hhi hg)

/-- `dirKLAsm_completeness_exp_of_exact_derived` for `DirKLExactCompMult`: the multiplicative exact-score comparison data, with the displacement derived. -/
theorem dirKLAsm_completeness_exp_of_exact_derived_mult (hB : DirApproxCompBounds S.A)
    (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    {c0' : ℝ}
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score A.kl c0')
    (X : DirKLExactCompMult prior (schedParams S h) (schedParams_two_le_J S h) s h score A.kl (S.Ec h) c0' q)
    (hxe : ∀ kk pp, X.xe kk pp = dirKLExactAux S prior s h q.1 kk pp)
    (hδa : (6 + 10 * S.X.Cstar * Real.exp S.A.cRho * (S.J : ℝ) ^ 2) * h * S.epsN h ≤ X.δa)
    {r' : ℝ}
    (hr : r' ≤ directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J)
    (hexact : ∀ i : Fin (schedParams S h).J, ∀ t ∈ directCoarsePanel (schedParams S h).J s h i,
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) (schedParams S h).K) d (directCoarsePanel (schedParams S h).J s h i) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard (schedParams_two_le_J S h) s h q.1
        (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) (schedParams S h).K t)‖ ≤ r') :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true :=
  dirKLAsm_completeness_exp_of_exact_mult S prior μ s score hB A hlo hhi q hgood hrej hrejKL X
    (fun kk pp hbef => by
      rw [hxe]
      exact (dirKLAsm_auxDisp_sched_exp S prior μ s score hB A hlo hhi q hgood kk pp hbef).trans hδa)
    hr hexact

/-- The same with the wide residual. -/
theorem dirKLAsm_completeness_exp_of_exact_derived_wide_mult (hB : DirApproxCompBounds S.A)
    (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    {c0' : ℝ}
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score A.kl c0')
    (X : DirKLExactCompMult prior (schedParams S h) (schedParams_two_le_J S h) s h score A.kl (S.Ec h) c0' q)
    (hxe : ∀ kk pp, X.xe kk pp = dirKLExactAux S prior s h q.1 kk pp)
    (hδa : (6 + 10 * S.X.Cstar * Real.exp S.A.cRho * (S.J : ℝ) ^ 2) * h * S.epsN h ≤ X.δa)
    (hg : WideCert prior S.sched.common.two_le_J s h S.X.Cstar (S.tol h) S.L2 S.d1 q.1 S.J) :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true :=
  dirKLAsm_completeness_exp_of_exact_derived_mult S prior μ s score hB A hlo hhi q hgood hrej hrejKL X hxe hδa le_rfl
    (schedComp_hexact_wide S prior s h q.1 hlo hhi hg)

end ExpMult

end SqrtDiffusion.Algorithm.DirectApprox
