import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLCompTransferExp
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLCompTransferDispExp

/-!
# Item (iii) at the exponent `ϑ` with the exact-score comparison hypotheses and the displacement derived

`docs/implementation/T5-v3-comp-transfer.md`, section 4.  `dirKLAsm_auxDisp_sched_exp` reads `dirKL_auxDisp_of_prefix` at the schedule (`DirApproxV3KLAsmExpInputs`):
the computed auxiliary point `(k, p)` of the program is within `(6 + 10 C_* e^{c_ρ} J²) h ε_n` of the canonical exact-score auxiliary point `dirKLExactAux`
(the point formed with the exact cache and the exact nodal data of the exact-score iterate; `RhoJ.coarsePotentialPoint` of the exact-score comparison, by
`dirApproxAuxPoint_eq_directComputedAuxPoint` and `dirDom_exactAux_eq_potential`) on every history before the first exception that accepts all slots before `auxCov k p`.
`dirKLAsm_completeness_exp_of_exact_derived` uses it as the hypothesis `hdisp` of `dirKLAsm_completeness_exp_of_exact`: the only remaining inputs of (iii) are the
exact-score comparison data (`DirKLExactComp` with `xe = dirKLExactAux`), the guards and margins, and `hexact`.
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

section Derived

variable (S : DirApproxSchedData) {h : ℝ} (prior : Measure (EuclideanSpace ℝ (Fin S.data.d)))
  [IsProbabilityMeasure prior] (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (s : ℝ)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) {N : ℕ} {ϑ : ℝ}

/-- **The canonical exact-score auxiliary point** `(k, p)` of the coarse step at `z`: the point `directComputedAuxPoint` with the exact cache `m_s(z)` and the coefficients
of the exact nodal data `directCoarseSamples` of the exact-score iterate `directCoarsePicard k` (`ρ = ρ_J`). -/
def dirKLExactAux (h : ℝ) (z : EuclideanSpace ℝ (Fin S.data.d)) (kk : Fin (schedParams S h).K)
    (pp : Posterior.HullIndex (schedParams S h).J) : EuclideanSpace ℝ (Fin S.data.d) :=
  directComputedAuxPoint (schedParams S h).J h (schedParams S h).Cstar (rhoJ S.A.cRho (schedParams S h).J) z
    (Channel.posteriorMean prior s z)
    (coarseCoefficient (schedParams_two_le_J S h)
      (directCoarseSamples (schedParams_two_le_J S h) s h (Channel.posteriorMean prior s z)
        (Channel.posteriorMean prior)
        (directCoarsePicard (schedParams_two_le_J S h) s h z (Channel.posteriorMean prior s z)
          (Channel.posteriorMean prior) kk))) pp

/-- **The displacement of the computed auxiliary point `(k, p)` at the schedule** (exponent `ϑ`): on a history before the first exception that accepts every slot
before `auxCov k p`, the computed auxiliary point is within `(6 + 10 C_* e^{c_ρ} J²) h ε_n` of `dirKLExactAux`. -/
theorem dirKLAsm_auxDisp_sched_exp (hB : DirApproxCompBounds S.A)
    (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J)
    (hbef : ∀ τ < (.auxCov kk pp : DirApproxV3KLSlot (schedParams S h)),
      q ∈ dirApproxV3KLDecisionSet (schedParams S h) (schedParams_two_le_J S h) s h score τ) :
    ‖dirApproxV3VAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score q.1
        (dirApproxV3KLToSeeds q.2).toV3 kk pp - dirKLExactAux S prior s h q.1 kk pp‖ ≤
      (6 + 10 * S.X.Cstar * Real.exp S.A.cRho * (S.J : ℝ) ^ 2) * h * S.epsN h := by
  have hN := dirKL_hN_exp S prior μ s score A
  have p0 : Parameters.CoarseTrajectoryScale (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar := A.hNJ ▸ S.scale hlo hhi
  have p : SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale ϑ (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar :=
    SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale.mk' p0 A.hϑlo A.hϑhi
  obtain ⟨hEc, hδ, hrate⟩ := S.margins hlo hhi
  rw [A.hNJ] at hδ hrate
  have hρ : (schedParams S h).ρ = rhoJ S.A.cRho (N + 1) := by
    show Predictor.rhoJ S.A.cRho S.J = _
    rw [A.hNJ]
  have hrate' : A.kl.k0 (schedParams S h) h + 6 * dirApproxShiftRadius (N + 1) S.L2 h (S.tol h) S.X.Cstar S.cρ (S.Ec h)
      (S.epsN h) * Real.sqrt (11 * (S.X.κ * S.tol h)) +
      2 * dirApproxShiftRadius (N + 1) S.L2 h (S.tol h) S.X.Cstar S.cρ (S.Ec h) (S.epsN h) * S.Ec h ≤ 4 / S.L2 := by
    have := A.hk0
    linarith
  have hEc' : h ^ 2 * S.Ec h ^ 2 ≤ 1 / S.L2 ^ 3 := hEc
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨ht, hΔ, -⟩ := dirKL_startupMarginsExp S prior μ s score A hh hhi
  rw [A.hNJ] at ht hΔ
  have hh6 : h ≤ 1 / 6 := by
    have h1 : (1 : ℝ) ≤ max 1 (632 * (12 * S.tol h)) := le_max_left _ _
    have := A.hκL
    nlinarith
  exact SqrtDiffusion.RhoJ.ExpG.dirKL_auxDisp_of_prefix prior hN (schedParams S h) A.hNJ (schedParams_two_le_J S h)
    (schedParams_Nval_pos S h) p S.X.Cstar_ge S.A.cRho_pos.le A.hcρJ hρ S.X.κ_le score A.k A.kn A.kv (S.Ec h)
    (S.epsN h) A.kl A.hstart_exp A.hexp_chain A.hκn A.hcn0 A.hcn q hgood hEc' hδ hrate' (S.epsN_nonneg h)
    (S.Ec_le_epsN hB.Kest_ge hhi) A.hKn A.hεnB (S.sched.common.one_lt_d1.le) ht hΔ hh6 A.hK1 A.hRs A.hKR A.hradius
    A.hD A.hDq A.hκL kk pp hbef

/-- **Item (iii) at the exponent `ϑ`: the exact-score comparison hypotheses, with the displacement derived.**  `dirKLAsm_completeness_exp_of_exact` with `hdisp` from
`dirKLAsm_auxDisp_sched_exp`: the exact auxiliary points of `X` are the canonical ones (`hxe`) and `δ_a` is at least `(6 + 10 C_* e^{c_ρ} J²) h ε_n` (`hδa`). -/
theorem dirKLAsm_completeness_exp_of_exact_derived (hB : DirApproxCompBounds S.A)
    (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    {c0' : ℝ}
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score A.kl c0')
    (X : DirKLExactComp prior (schedParams S h) (schedParams_two_le_J S h) s h score A.kl (S.Ec h) c0' q)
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
  dirKLAsm_completeness_exp_of_exact S prior μ s score hB A hlo hhi q hgood hrej hrejKL X
    (fun kk pp hbef => by
      rw [hxe]
      exact (dirKLAsm_auxDisp_sched_exp S prior μ s score hB A hlo hhi q hgood kk pp hbef).trans hδa)
    hr hexact

/-- The same with the wide residual (`hexact` from `WideCert`). -/
theorem dirKLAsm_completeness_exp_of_exact_derived_wide (hB : DirApproxCompBounds S.A)
    (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    {c0' : ℝ}
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score A.kl c0')
    (X : DirKLExactComp prior (schedParams S h) (schedParams_two_le_J S h) s h score A.kl (S.Ec h) c0' q)
    (hxe : ∀ kk pp, X.xe kk pp = dirKLExactAux S prior s h q.1 kk pp)
    (hδa : (6 + 10 * S.X.Cstar * Real.exp S.A.cRho * (S.J : ℝ) ^ 2) * h * S.epsN h ≤ X.δa)
    (hg : WideCert prior S.sched.common.two_le_J s h S.X.Cstar (S.tol h) S.L2 S.d1 q.1 S.J) :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true :=
  dirKLAsm_completeness_exp_of_exact_derived S prior μ s score hB A hlo hhi q hgood hrej hrejKL X hxe hδa le_rfl
    (schedComp_hexact_wide S prior s h q.1 hlo hhi hg)

end Derived

end SqrtDiffusion.Algorithm.DirectApprox
