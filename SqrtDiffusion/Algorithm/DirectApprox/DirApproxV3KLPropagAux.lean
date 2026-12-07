import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropagGuards
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireDisp
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.RowInduction

/-!
# Propagation: the auxiliary certificates of `RhoGood` at the exact-score auxiliary points

`docs/implementation/T5-v3-propagation.md`.  For a history `q` that, at every slot read by the first `m` rounds (`DirKLPre m`), satisfies the side
conditions, has no false decision and accepts, the exact-score auxiliary point `(k, p)`, `k < m`, carries

* `AuxMomentCert` (`lem:propagation` (c): transfer of the accepted second moment test at the computed auxiliary point by `lem:shift`), and
* the exponential moment `(ϑ_r, 16 d₁)` (from the starting event and the displacement of the exact point from `z + (e^{3h}-1) m_s(z)`, `expMoment_at_query_point`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
open SqrtDiffusion.RhoJ.ExpG (DirKLChain DirKLDispHyp)
universe u

theorem dirKLPre_mono {P : DirApproxParams} {m m' : ℕ} (hm : m ≤ m') {τ : DirApproxV3KLSlot P}
    (h : DirKLPre P m τ) : DirKLPre P m' τ := by
  cases τ with
  | cache => trivial
  | startCov => trivial
  | eulerCov l => trivial
  | node kk i j => exact lt_of_lt_of_le h hm
  | auxCov kk p => exact lt_of_lt_of_le h hm
  | validation a b => exact absurd h (by simp [DirKLPre])

section Aux

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **The auxiliary certificates of `RhoGood` for one slot `(k, p)`, `k < m`, from the prefix of good slots.** -/
theorem dirKL_aux_fields_of_prefix (S : DirApproxSchedData) {h : ℝ}
    (hJ : 2 ≤ (schedParams S h).J) (hNv : 0 < (schedParams S h).Nval)
    (hKJ : (schedParams S h).K ≤ (schedParams S h).J) (hh6 : h ≤ 1 / 6)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec εn : ℝ) (kl : DirKLKLParams)
    {ϑ' : ℝ} {N : ℕ} (hN : 0 < N) {b cρ R' : ℝ} [RhoJ.RhoJOK S.J cρ] (hb : b = S.L2)
    (C : DirKLChain (N := N) ϑ' b S.d1 h cρ (schedParams S h) k kn Ec εn kl)
    (Dh : DirKLDispHyp (N := N) ϑ' b S.d1 h (schedParams S h) kn Ec εn R')
    (Num : DirKLGoodNum h S.d1 Ec k kn kv)
    {c R : ℝ} (G : DirKLPropagGuards (N := N) S h k kl cρ Ec εn R c)
    (hδaux : (6 + 10 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn +
      2 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
        dirWireDataBound N b (schedParams S h).L Ec εn + (Real.exp (3 * h) - 1) * Ec ≤ 1)
    {ϑr : ℝ} (hϑr : ϑr ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1))
    (m : ℕ) (hm : m ≤ (schedParams S h).K) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι)
    (hpre : ∀ τ, DirKLPre (schedParams S h) m τ →
      q ∈ dirKLAsmSide prior (schedParams S h) hJ hNv s h score k kn kv Ec kl τ ∧
        q ∉ dirKLAsmBad prior (schedParams S h) hJ hNv s h score kn kv Ec kl τ)
    (hdec : ∀ τ, DirKLPre (schedParams S h) m τ →
      q ∈ dirApproxV3KLDecisionSet (schedParams S h) hJ s h score τ)
    (kk : Fin (schedParams S h).K) (hkk : kk.val < m) (pt : Posterior.HullIndex (schedParams S h).J) :
    RhoJ.AuxMomentCert prior s (Real.exp (3 * h)) (S.tol h) q.1
      (RhoJ.coarsePotentialPoint cρ hJ prior s h (schedParams S h).Cstar q.1
        (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt)) ∧
    PosteriorExpMoment prior (s + 3 * h)
      (RhoJ.coarsePotentialPoint cρ hJ prior s h (schedParams S h).Cstar q.1
        (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt)) ϑr (16 * S.d1) := by
  have hh : 0 < h := C.p.step_pos
  have hcache : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec :=
    (hpre .cache trivial).1.2
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hr := SqrtDiffusion.RhoJ.ExpG.dirKLGood_rounds_prefix prior hN (schedParams S h) C.hPJ hJ hNv C.p C.hC C.hc0
    C.hc1 C.hρ C.hκ score k kn kv Ec εn kl C.hstart_exp C.hexp_chain C.hκn C.hcn0 C.hcn kk.val kk.2.le q
    (fun τ hτ => hpre τ (dirKLPre_mono hkk.le hτ)) (fun τ hτ => hdec τ (dirKLPre_mono hkk.le hτ))
    C.hEc C.hδ C.hrate C.hεn C.hKn C.hεnB
  have herr := SqrtDiffusion.RhoJ.ExpG.dirKLGood_nodeErr_of_slots prior hN (schedParams S h) hJ hNv kn kv k Ec εn kl C
    score q kk hcache (fun j hj => hr.1 j hj) (fun j hj => hr.2.1 j hj) (fun i j _ => hpre (.node kk i j) hkk)
  obtain ⟨Δ', hpt, hΔ⟩ := SqrtDiffusion.RhoJ.ExpG.dirKLGood_aux_point_form prior hN (schedParams S h) hJ kn k Ec εn kl C
    score q.1 (dirApproxV3KLToSeeds q.2) kk.val pt hcache (hr.1 kk.val le_rfl) herr
  have hA := dirKL_aux_dist_of_rounds prior hN C Dh hKJ hh6 q.1 (dirApproxV3KLToSeeds q.2) kk pt hr hcache herr
  have h3 : 3 * h ≤ Real.log 2 := by
    have := Num.h3
    have := Real.log_two_gt_d9
    linarith
  set x := dirApproxV3VAuxPoint (schedParams S h) hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk pt with hx
  set y := RhoJ.coarsePotentialPoint cρ hJ prior s h (schedParams S h).Cstar q.1
    (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt) with hy
  have hr0 : 0 ≤ dirKLPropagR S h N cρ εn := by
    unfold dirKLPropagR
    have := C.hεn
    have := S.X.Cstar_ge
    have := Num.hh
    positivity
  have hyx : ‖y - x‖ ≤ dirKLPropagR S h N cρ εn := by
    rw [norm_sub_rev]; exact hA
  -- the accepted second moment test at the computed auxiliary point
  have hAcc : Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxV3Cache score s q.1) x ≤
      11 * (S.X.κ * S.tol h) :=
    dirKLGood_conclusion_slot prior (σ := .auxCov kk pt) (by nofun) (by nofun) (hpre (.auxCov kk pt) hkk).2
      (hdec (.auxCov kk pt) hkk)
  obtain ⟨hv, hvhi, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h Num.hh h3
  have hcov := (Tests.approxMom_certificates_of_soundness prior s (Real.exp (3 * h)) S.X.κ (S.tol h) hv hvhi
    (dirApproxV3Cache score s q.1) x hAcc).2.2
  rw [Real.log_exp] at hcov
  have hexpx : PosteriorExpMoment prior (s + 3 * h) x c (16 * S.d1) :=
    (((hpre (.auxCov kk pt) hkk).1.1.1).mono G.hck).mono_budget C.hexp_chain.2
  refine ⟨?_, ?_⟩
  · exact dirKL_prop_aux_cert prior s h c (16 * S.d1) R _ Ec _ _ (S.tol h) q.1 (dirApproxV3Cache score s q.1) x y
      Num.hh h3 hcache G.hc (by linarith [Num.hd1]) G.hR G.hKR G.hradius G.hrR G.hrq hyx hr0 hexpx hcov hAcc G.hM
  · have hstart32 : PosteriorExpMoment prior s q.1 (1 / 32) (16 * S.d1) :=
      (((hpre .startCov trivial).1.1.1).mono Num.hstart32.1).mono_budget Num.hstart32.2
    have hE1 : 0 ≤ Real.exp (3 * h) - 1 := by
      have := Real.one_le_exp (show 0 ≤ 3 * h by linarith [Num.hh])
      linarith
    have hsplit : y - q.1 - (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s q.1 =
        (y - x) + Δ' + (Real.exp (3 * h) - 1) •
          (dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1) := by
      rw [hpt]; module
    have hdx : ‖y - q.1 - (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s q.1‖ ≤ 1 := by
      rw [hsplit]
      refine le_trans ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hyx hΔ)) ?_)) hδaux
      rw [norm_smul, Real.norm_of_nonneg hE1]
      exact mul_le_mul le_rfl hcache (norm_nonneg _) hE1
    exact SqrtDiffusion.RhoJ.ExpG.expMoment_at_query_point prior s (3 * h) h q.1 y Num.hd1 hstart32
      (by linarith [Num.hh]) le_rfl Num.h3e hdx hϑr

end Aux

end SqrtDiffusion.Algorithm.DirectApprox
