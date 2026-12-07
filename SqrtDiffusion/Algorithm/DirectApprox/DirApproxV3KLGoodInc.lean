import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLGoodEuler

/-!
# The good event of the v3 KL assembly: the deterministic inclusions at the auxiliary, node and validation slots

`docs/implementation/T5-v3-good-event.md`.  For a history retained at the slot (reached, no earlier exception):

* `dirKLGood_aux_inc`: `Retained (auxCov k p) ⊆ dirKLGoodLoc (auxCov k p) ∩ Anc (auxCov k p)`: `T_k` and the nodal errors `≤ ε_n` of round `k` (from the
  slots before) bound the auxiliary shift, the forward moment gives the localization and `startMoment_at_computed_point` the anchor accuracy;
* `dirKLGood_node_anc`: `Retained (node k i j) ⊆ Anc (node k i j)` (the node point is within `4 B h` of the Euler curve);
* `dirKLGood_val_anc`: `Retained (validation i j) ⊆ Anc (validation i j)`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Aux

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
  {kl : DirKLKLParams} {d1 : ℝ}

/-- `δ ≤ 1/4` for the displacement budget of the coarse scale. -/
theorem dirKLGood_delta_le_quarter {ϑ : ℝ} {N : ℕ} {b d1 h L Cstar : ℝ}
    (p : SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale ϑ (N + 1) b d1 h L Cstar) :
    coarseTrajectoryDelta (N + 1) b h L Cstar ≤ 1 / 4 := by
  have h2 := p.toCoarseTrajectoryScale.auxiliaryDensity_displacement_budget
  have h0 := p.delta_nonneg
  nlinarith

/-- **The smallness `(e^{τ} - 1) E_c + r ≤ 1`** for `τ ≤ 3h` and a displacement `r` at most the auxiliary shift bound of the chain. -/
theorem dirKLGood_small_of_chain {ϑ : ℝ} {N : ℕ} {b d1 h cρ : ℝ} {Ec εn : ℝ}
    (C : SqrtDiffusion.RhoJ.ExpG.DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl) (hEc0 : 0 ≤ Ec) {τ : ℝ}
    (_hτ0 : 0 ≤ τ) (hτ : τ ≤ 3 * h) {r : ℝ}
    (hr : r ≤ 2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b P.L Ec εn) :
    (Real.exp τ - 1) * Ec + r ≤ 1 := by
  have hδ := C.hδ
  have hδq := dirKLGood_delta_le_quarter C.p
  have h1 : Real.exp τ ≤ Real.exp (3 * h) := Real.exp_le_exp.2 hτ
  have h2 : (Real.exp τ - 1) * Ec ≤ (Real.exp (3 * h) - 1) * Ec :=
    mul_le_mul_of_nonneg_right (by linarith) hEc0
  linarith

/-- **The localization and the anchor accuracy at every auxiliary slot are deterministic.** -/
theorem dirKLGood_aux_inc {ϑ : ℝ} {N : ℕ} (hN : 0 < N) {b cρ εn : ℝ}
    (C : SqrtDiffusion.RhoJ.ExpG.DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl)
    (Num : DirKLGoodNum h d1 Ec k kn kv) {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (kk : Fin P.K) (pt : HullIndex P.J)
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.auxCov kk pt)) :
    q ∈ dirKLGoodLoc prior P hJ s h score k kl (.auxCov kk pt) ∧
      q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv (.auxCov kk pt) := by
  have hcache := dirKLGood_retained_cache prior hret (dirKLGood_cache_lt_aux kk pt)
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hstart := dirKLGood_retained_start prior hret (dirKLGood_start_lt_aux kk pt) Num
  have hr := SqrtDiffusion.RhoJ.ExpG.dirKLGood_rounds_prefix prior hN P C.hPJ hJ hNv C.p C.hC C.hc0 C.hc1 C.hρ C.hκ
    score k kn kv Ec εn kl C.hstart_exp C.hexp_chain C.hκn C.hcn0 C.hcn kk.val kk.2.le q
    (fun τ hτ => dirKLGood_retained_before prior hret (dirKLPre_lt_aux τ hτ kk rfl pt))
    (fun τ hτ => dirKLGood_retained_decision prior hret (dirKLPre_lt_aux τ hτ kk rfl pt))
    C.hEc C.hδ C.hrate C.hεn C.hKn C.hεnB
  have herr := SqrtDiffusion.RhoJ.ExpG.dirKLGood_nodeErr_of_slots prior hN P hJ hNv kn kv k Ec εn kl C score q kk hcache
    (fun j hj => hr.1 j hj) (fun j hj => hr.2.1 j hj)
    (fun i j _ => dirKLGood_retained_before prior hret (dirKLGood_node_lt_aux kk i j pt))
  obtain ⟨Δ', hpt, hΔ⟩ := SqrtDiffusion.RhoJ.ExpG.dirKLGood_aux_point_form prior hN P hJ kn k Ec εn kl C score q.1
    (dirApproxV3KLToSeeds q.2) kk.val pt hcache (hr.1 kk.val le_rfl) herr
  have hsmall := dirKLGood_small_of_chain C hEc0 (τ := 3 * h) (by linarith [Num.hh]) le_rfl
    (r := 2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b P.L Ec εn) le_rfl
  have hτ0 : 0 ≤ 3 * h := by linarith [Num.hh]
  have hloc := dirKLGood_loc_computed_point prior s (3 * h) h q.1 Δ' (dirApproxV3Cache score s q.1) Num.hd1 hstart hτ0
    le_rfl Num.h3e hcache hΔ hsmall Num.hcf
  have hanc := dirKLGood_anc_computed_point prior s (3 * h) h q.1 Δ' (dirApproxV3Cache score s q.1) Num.hd1 hstart hτ0
    le_rfl Num.h3 hcache hΔ hsmall
  refine ⟨?_, ?_⟩
  · show PosteriorExpMoment prior (s + 3 * h)
      (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk.val pt) k.cf k.Kf
    rw [hpt]
    exact hloc.mono_budget Num.hKf
  · show ‖dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1) -
      Channel.posteriorMean prior (s + 3 * h)
        (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk.val pt)‖ ≤ k.R
    rw [hpt]
    exact hanc.trans Num.hRs

/-- The data bound is non-negative. -/
theorem dirKLGood_dataBound_nonneg {ϑ : ℝ} {N : ℕ} {b d1 h cρ : ℝ} {Ec εn : ℝ}
    (C : SqrtDiffusion.RhoJ.ExpG.DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl) (hEc0 : 0 ≤ Ec) :
    0 ≤ dirWireDataBound N b P.L Ec εn := by
  unfold dirWireDataBound
  have := Real.sqrt_nonneg (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * P.L))
  have := C.hεn
  linarith

/-- **The smallness at a node**: `(e^τ - 1) E_c + 4 B h ≤ 1` for `0 ≤ τ ≤ 3h`. -/
theorem dirKLGood_node_small {ϑ : ℝ} {N : ℕ} {b d1 h cρ : ℝ} {Ec εn : ℝ} (hh : 0 ≤ h)
    (C : SqrtDiffusion.RhoJ.ExpG.DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl) (hEc0 : 0 ≤ Ec) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 3 * h) :
    (Real.exp τ - 1) * Ec + 4 * dirWireDataBound N b P.L Ec εn * h ≤ 1 := by
  have hB0 := dirKLGood_dataBound_nonneg C hEc0
  refine dirKLGood_small_of_chain C hEc0 hτ0 hτ ?_
  have hC := C.hC
  have hexp1 : 1 ≤ Real.exp cρ := Real.one_le_exp C.hc0
  have hn1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    nlinarith
  have hfac : (2 : ℝ) * 32 * 1 * 1 ≤ 2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 := by gcongr
  have hX : 0 ≤ dirWireDataBound N b P.L Ec εn * h := mul_nonneg hB0 hh
  nlinarith

/-- **The anchor accuracy at every unshared Picard node is deterministic.** -/
theorem dirKLGood_node_anc {ϑ : ℝ} {N : ℕ} (hN : 0 < N) {b cρ εn : ℝ}
    (C : SqrtDiffusion.RhoJ.ExpG.DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl)
    (Num : DirKLGoodNum h d1 Ec k kn kv) {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (kk : Fin P.K) (i j : Fin P.J)
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.node kk i j)) :
    q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv (.node kk i j) := by
  intro hns
  have hns' : ¬ (i.val ≠ 0 ∧ j.val = 0) := hns
  have hcache := dirKLGood_retained_cache prior hret (dirKLGood_cache_lt_node kk i j)
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hstart := dirKLGood_retained_start prior hret (dirKLGood_start_lt_node kk i j) Num
  have hr := SqrtDiffusion.RhoJ.ExpG.dirKLGood_rounds_prefix prior hN P C.hPJ hJ hNv C.p C.hC C.hc0 C.hc1 C.hρ C.hκ
    score k kn kv Ec εn kl C.hstart_exp C.hexp_chain C.hκn C.hcn0 C.hcn kk.val kk.2.le q
    (fun τ hτ => dirKLGood_retained_before prior hret (dirKLPre_lt_node τ hτ kk rfl i j))
    (fun τ hτ => dirKLGood_retained_decision prior hret (dirKLPre_lt_node τ hτ kk rfl i j))
    C.hEc C.hδ C.hrate C.hεn C.hKn C.hεnB
  obtain ⟨Δ', hpt, hΔ, hτ0, hτh⟩ := SqrtDiffusion.RhoJ.ExpG.dirKLGood_node_point_form hN P hJ kn k Ec εn kl C score
    q.1 (dirApproxV3KLToSeeds q.2) kk.val i j hns' (dirKLGood_dataBound_nonneg C hEc0)
    (fun j' hj' q' j'' => hr.2.2 j' (by omega) q' j'')
  have hh := Num.hh
  have hsmall := dirKLGood_node_small hh C hEc0 hτ0 (by linarith : coarseNode hJ s h i j - s ≤ 3 * h)
  have hanc := dirKLGood_anc_computed_point prior s (coarseNode hJ s h i j - s) h q.1 Δ'
    (dirApproxV3Cache score s q.1) Num.hd1 hstart hτ0 (by linarith) Num.h3 hcache hΔ hsmall
  rw [show s + (coarseNode hJ s h i j - s) = coarseNode hJ s h i j by ring, ← hpt] at hanc
  exact hanc.trans Num.hRn

/-- **The anchor accuracy at every unshared validation node is deterministic.** -/
theorem dirKLGood_val_anc {ϑ : ℝ} {N : ℕ} (hN : 0 < N) {b cρ εn : ℝ}
    (C : SqrtDiffusion.RhoJ.ExpG.DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl)
    (Num : DirKLGoodNum h d1 Ec k kn kv) {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (i : Fin P.J) (j : Fin (P.Nval + 1))
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.validation i j)) :
    q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv (.validation i j) := by
  intro hns
  have hcache := dirKLGood_retained_cache prior hret (dirKLGood_cache_lt_validation i j)
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hstart := dirKLGood_retained_start prior hret (dirKLGood_start_lt_validation i j) Num
  have hr := SqrtDiffusion.RhoJ.ExpG.dirKLGood_rounds_prefix prior hN P C.hPJ hJ hNv C.p C.hC C.hc0 C.hc1 C.hρ C.hκ
    score k kn kv Ec εn kl C.hstart_exp C.hexp_chain C.hκn C.hcn0 C.hcn P.K le_rfl q
    (fun τ hτ => dirKLGood_retained_before prior hret (dirKLPre_lt_validation τ hτ i j))
    (fun τ hτ => dirKLGood_retained_decision prior hret (dirKLPre_lt_validation τ hτ i j))
    C.hEc C.hδ C.hrate C.hεn C.hKn C.hεnB
  obtain ⟨Δ', hpt, hΔ, hτ0, hτh⟩ := SqrtDiffusion.RhoJ.ExpG.dirKLGood_val_point_form hN P hJ hNv kn k Ec εn kl C score
    q.1 (dirApproxV3KLToSeeds q.2) i j (dirKLGood_dataBound_nonneg C hEc0)
    (fun j' hj' q' j'' => hr.2.2 j' (by omega) q' j'')
  have hh := Num.hh
  have hsmall := dirKLGood_node_small hh C hEc0 hτ0 (by linarith : dirApproxValNode hNv s h i j - s ≤ 3 * h)
  have hanc := dirKLGood_anc_computed_point prior s (dirApproxValNode hNv s h i j - s) h q.1 Δ'
    (dirApproxV3Cache score s q.1) Num.hd1 hstart hτ0 (by linarith) Num.h3 hcache hΔ hsmall
  rw [show s + (dirApproxValNode hNv s h i j - s) = dirApproxValNode hNv s h i j by ring, ← hpt] at hanc
  exact hanc.trans Num.hRv

end Aux

end SqrtDiffusion.Algorithm.DirectApprox
