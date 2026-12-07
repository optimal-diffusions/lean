import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLVirtualReject
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropagMeas
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseAuxiliarySegmentDomination
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySegmentMeasurable

/-!
# The virtual certificates preceding an auxiliary point (`lem:auxiliary-failures`, the set `Γ_g`)

`docs/implementation/V3-count.md`.

* `rhoStarGood_of_virtual_prefix`: `rhoStarGood_of_virtual` (`DirApproxV3KLVirtualInd`) with the second moment certificates (V4) only
  at the auxiliary points of the rows `< M`; the induction of the existing theorem never used the later rows.
* `virtualGamma S prior h cv s m`: the set of starting points `z` at which (V1), (V2), (V3) and (V4) at the auxiliary points of the
  rows `< m` hold; `Γ_g` of `lem:auxiliary-failures` for an auxiliary point of the row `m`, and `VirtualCerts` for `m = J`
  (`virtualCerts_iff_mem_virtualGamma`).
* `virtual_rhoStarGood_prefix`: the wide record through row `m` on `virtualGamma`.
* `measurableSet_virtualGamma`, `measurableSet_virtualCerts`: the sets are measurable. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Set InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale expMoment_at_point expMoment_at_query_point)
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Parameters
open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.RhoStar

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **`rhoStarGood_of_virtual` with the second moment certificates (V4) only at the auxiliary points of the rows `< M`.**
The wide record `RhoGood ϑ cρ … z m` holds for every `m ≤ M ≤ J` once the starting point satisfies (V1), (V2), (V3) and (V4) at
the auxiliary points of the rows `< M` formed with `ρ_*`: the induction on the rows of `rhoStarGood_of_virtual` uses (V4) at the row
`n < m` only to pass from `m = n` to `m = n + 1`.  This is the hypothesis "the virtual certificates preceding this auxiliary point
hold" of `lem:auxiliary-failures`. -/
theorem rhoStarGood_of_virtual_prefix {J : ℕ} (cρ : ℝ) [RhoStarOK J cρ] {ϑ : ℝ}
    (hJ : 2 ≤ J) (M : ℕ) (hM : M ≤ J) (s h Cstar eps L b d1 : ℝ) (z : EuclideanSpace ℝ ι) {Lv η : ℝ}
    (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar) (h3 : 3 * h ≤ Real.log 2) (hC : 32 ≤ Cstar)
    (heps : 0 < eps) (hepsL : eps ≤ L)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1))
    (hd1 : 1 ≤ d1)
    (h3e : Real.exp (3 * h) ≤ 1 + 1 / 2048)
    (hϑ : ϑ ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1))
    (hδ1 : coarseTrajectoryDelta J b h L Cstar ≤ 1)
    (hLv0 : 0 ≤ Lv) (hLvL : Lv ≤ L) (hη0 : 0 ≤ η) (hη4 : η ≤ 1 / 4) (hηb : η ≤ 2 / b)
    (hcS : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ Lv)
    (hcE : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h) (coarseTrajectoryEuler prior s h z))) ≤ Lv)
    (hKL : klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal η)
    (hA : ∀ (k : Fin J) (a : HullIndex J), k.val < M →
      Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
        (coarsePotentialPoint cρ hJ prior s h Cstar z (k, a)))) ≤ Lv) :
    ∀ m : ℕ, m ≤ M → RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m := by
  have hh := p.step_pos
  have hv1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hv2 : Real.exp (3 * h) ≤ 2 :=
    (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))
  have hEulerEq : channelEulerPoint prior s (3 * h) z 0 = coarseTrajectoryEuler prior s h z := by
    rw [channelEulerPoint_zero_eq_eulerMap, coarseTrajectoryEuler_eq_eulerMap]
  have hL0 : 0 < L := p.tolerance_pos
  have hKLr : (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z))).toReal ≤ η := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKL
    rwa [ENNReal.toReal_ofReal hη0] at this
  obtain ⟨hoff, hAE⟩ := virtual_euler_moment prior s h hh.le z hLv0 hη0 (hη4.trans (by norm_num)) hcS hcE hKLr
  have hEcert : AuxMomentCert prior s (Real.exp (3 * h)) L z (coarseTrajectoryEuler prior s h z) := by
    refine auxMomentCert_of_second_moment prior s _ L (Lv * (1 + 8 * η)) z _ ?_ hAE
    nlinarith
  have hmE : PosteriorExpMoment prior (s + 3 * h) (coarseTrajectoryEuler prior s h z) ϑ (16 * d1) := by
    have := expMoment_at_point prior s (3 * h) h z 0 hd1 hstart (by linarith) le_rfl h3e (by simp) hϑ
    rwa [hEulerEq] at this
  have hKL2 : klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal (2 / b) :=
    hKL.trans (ENNReal.ofReal_le_ofReal hηb)
  have hθ0 : 0 < ϑ := p.theta_pos
  have hθ1 : ϑ ≤ 1 / 32 := p.theta_hi
  have hstart' : PosteriorExpMoment prior s z ϑ (16 * d1) := hstart.mono_exponent hθ1
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨hstart', hmE, by linarith, by linarith, hEcert.2.2, hKL2, fun k hk a => absurd hk (by omega), hθ0, hθ1⟩
  | succ n ih =>
    intro hn
    have hg := ih (by omega)
    have hfam := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z n hg p h3 hC heps
      hepsL (by omega)
    refine ⟨hg.1, hg.2, hg.3, hg.4, hg.5, hg.6, ?_, hθ0, hθ1⟩
    intro k hk a
    by_cases hkn : k.val < n
    · exact hg.aux k hkn a
    · have hkeq : k.val = n := by omega
      have hdisp := coarsePotentialPoint_displacement_le cρ prior hJ s h z Cstar b d1 L p h3 hC k.val
        (by rw [hkeq]; exact hfam n le_rfl) k rfl a
      set x := coarsePotentialPoint cρ hJ prior s h Cstar z (k, a) with hx
      refine ⟨auxMomentCert_of_second_moment prior s _ L Lv z x (by linarith) (hA k a (by omega)), ?_⟩
      have hdx : ‖x - z - (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s z‖ ≤ 1 := by
        have e : channelPosteriorPairDisplacement prior s (s + 3 * h) z x =
            x - z - (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s z := by
          unfold channelPosteriorPairDisplacement
          rw [add_sub_cancel_left]
        rw [← e]
        exact hdisp.trans hδ1
      exact expMoment_at_query_point prior s (3 * h) h z x hd1 hstart (by linarith) le_rfl h3e hdx hϑ


end SqrtDiffusion.RhoStar.ExpG

namespace SqrtDiffusion.Complexity.V3Count

open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Parameters
open SqrtDiffusion.Algorithm.DirectApprox

variable (S : DirApproxSchedData)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

/-- **`Γ_m`: the starting points at which the virtual certificates preceding the auxiliary points of the row `m` hold**:
(V1) the starting moment bound, (V2) `|C_s(z)|_F ≤ c_v L_h` and `|C_{u₊}(Z^E(u₊))|_F ≤ c_v L_h`, (V3) the forward KL from the
starting posterior to the Euler look-ahead posterior is at most `c_v/𝔏₂`, and (V4) `|A*_{u₊,x}|_F ≤ c_v L_h` at the auxiliary
points (formed with `ρ_* = 26/25`) of the rows `< m`.  For `m = J` this is the set where `VirtualCerts` holds. -/
def virtualGamma (h cv s : ℝ) (m : ℕ) : Set (EuclideanSpace ℝ (Fin S.data.d)) :=
  {z | PosteriorExpMoment prior s z (1 / 32) (16 * S.d1) ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ cv * S.tol h ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
      (coarseTrajectoryEuler prior s h z))) ≤ cv * S.tol h ∧
    klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤
        ENNReal.ofReal (cv / S.L2) ∧
    ∀ (k : Fin S.J) (a : Posterior.HullIndex S.J), k.val < m →
      Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
        (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z
          (k, a)))) ≤ cv * S.tol h}

variable {S prior}

theorem virtualCerts_iff_mem_virtualGamma {h cv s : ℝ} {z : EuclideanSpace ℝ (Fin S.data.d)} :
    VirtualCerts S h prior s z cv ↔ z ∈ virtualGamma S prior h cv s S.J := by
  constructor
  · intro V
    exact ⟨V.start_moment, V.cov_start, V.cov_euler, V.kl_euler, fun k a _ => V.aux k a⟩
  · intro hz
    exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, fun k a => hz.2.2.2.2 k a k.isLt⟩

theorem virtualGamma_anti {h cv s : ℝ} {m m' : ℕ} (hmm : m ≤ m') :
    virtualGamma S prior h cv s m' ⊆ virtualGamma S prior h cv s m :=
  fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, fun k a hk => hz.2.2.2.2 k a (hk.trans_le hmm)⟩

/-- **The wide record through the row `m` on `Γ_m`** (the exact-score comparison with `ρ_*`, `eq:geometry-hypotheses`). -/
theorem virtual_rhoStarGood_prefix {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) {cv : ℝ} (hcv0 : 0 ≤ cv)
    (hcv1 : cv ≤ 1 / 32000) (s : ℝ) {m : ℕ} (hm : m ≤ S.J) {z : EuclideanSpace ℝ (Fin S.data.d)}
    (hz : z ∈ virtualGamma S prior h cv s m) :
    RhoStar.ExpG.RhoGood RhoJ.ExpG.lastExp ((S.J : ℝ) / 25) prior S.sched.common.two_le_J s h S.X.Cstar
      (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z m := by
  have hL2 := S.L2_pos
  have hbig := S.L2_ge_big
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have h3e := RhoJ.ExpG.exp_three_h_le S hhi hh
  have p := RhoJ.ExpG.CoarseTrajectoryScale.mk' (S.scale hlo hhi) RhoJ.ExpG.lastExp_range.1
    RhoJ.ExpG.lastExp_range.2
  have hd1 : 1 ≤ S.d1 := S.sched.common.one_lt_d1.le
  have heps : 0 < 1 / S.L2 ^ 2 := by positivity
  have hepsL : 1 / S.L2 ^ 2 ≤ S.tol h := by
    have h1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    have h3 : 1 / S.L2 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have htol := S.tol_pos h
  have hη0 : 0 ≤ cv / S.L2 := by positivity
  have := RhoStar.ExpG.rhoStarGood_of_virtual_prefix prior ((S.J : ℝ) / 25) S.sched.common.two_le_J m hm s h
    S.X.Cstar (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z p (S.three_h_le_log_two hlo hhi) S.X.Cstar_ge heps hepsL
    hz.1 hd1 h3e (RhoJ.ExpG.instExp_le hd1) (coarseTrajectoryDelta_le_one (S.scale hlo hhi))
    (Lv := cv * S.tol h) (η := cv / S.L2) (mul_nonneg hcv0 htol.le) ?_ hη0 ?_ ?_ hz.2.1 hz.2.2.1 hz.2.2.2.1
    (fun k a hk => hz.2.2.2.2 k a hk) m le_rfl
  · exact this
  · nlinarith
  · rw [div_le_iff₀ hL2]; nlinarith
  · rw [div_le_div_iff₀ hL2 hL2]; nlinarith


/-- The auxiliary point of the `ρ_*` construction is a measurable function of the starting point. -/
theorem measurable_rhoStar_coarsePotentialPoint (k : Fin S.J × Posterior.HullIndex S.J) :
    Measurable (fun z : EuclideanSpace ℝ (Fin S.data.d) =>
      RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z k) := by
  have hz : Measurable (id : EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) := measurable_id
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin S.data.d) => Channel.posteriorMean prior s z) :=
    (Channel.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  have hv := measurable_coarsePotentialValues S.sched.common.two_le_J prior s h hz k.1
  unfold RhoStar.coarsePotentialPoint RhoStar.coarseAuxPoint
  have he : Measurable (fun z : EuclideanSpace ℝ (Fin S.data.d) => directEulerCurve s z
      (Channel.posteriorMean prior s z) (s + 3 * h)) :=
    measurable_id.add (hm.const_smul (Real.exp (s + 3 * h - s) - 1))
  exact he.add ((measurable_coarseCoefficient S.sched.common.two_le_J hv k.2.1.1 k.2.1.2).const_smul
    (hullAuxSign k.2.2 * (S.X.Cstar * h * (S.J : ℝ) ^ 2 * (RhoStar.rhoJ ((S.J : ℝ) / 25) S.J) ^ k.2.1.2.val)))

/-- `Γ_m` is measurable. -/
theorem measurableSet_virtualGamma (h cv s : ℝ) (m : ℕ) :
    MeasurableSet (virtualGamma S prior h cv s m) := by
  have hz : Measurable (id : EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) := measurable_id
  have hE : Measurable (coarseTrajectoryEuler prior s h) :=
    Algorithm.Execution.measurable_coarseTrajectoryEuler prior s h
  have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin S.data.d) |
      PosteriorExpMoment prior s z (1 / 32) (16 * S.d1)} :=
    measurableSet_posteriorExpMoment_general prior s (1 / 32) _ hz
  have hcs : MeasurableSet {z : EuclideanSpace ℝ (Fin S.data.d) |
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ cv * S.tol h} :=
    measurableSet_le (RetainedComparison.approxAsm_measurable_covFrob prior s hz) measurable_const
  have hce : MeasurableSet {z : EuclideanSpace ℝ (Fin S.data.d) |
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
        (coarseTrajectoryEuler prior s h z))) ≤ cv * S.tol h} :=
    measurableSet_le (RetainedComparison.approxAsm_measurable_covFrob prior _ hE) measurable_const
  have hkl : MeasurableSet {z : EuclideanSpace ℝ (Fin S.data.d) |
      klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤
        ENNReal.ofReal (cv / S.L2)} := by
    have hm : Measurable (fun z : EuclideanSpace ℝ (Fin S.data.d) => klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z))) := by
      have h0 := (RetainedComparison.approxAsm_measurable_toReal_klDiv prior s (s + 3 * h) hz hE).ennreal_ofReal
      convert h0 using 1
      funext z
      simp only [id_eq]
      rw [ENNReal.ofReal_toReal (klDiv_posterior_pair_ne_top prior s (s + 3 * h) z _)]
    exact measurableSet_le hm measurable_const
  have haux : ∀ (k : Fin S.J) (a : Posterior.HullIndex S.J), MeasurableSet {z : EuclideanSpace ℝ (Fin S.data.d) |
      Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
        (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z
          (k, a)))) ≤ cv * S.tol h} := by
    intro k a
    have hx := measurable_rhoStar_coarsePotentialPoint (S := S) (prior := prior) (s := s) (h := h) (k, a)
    exact measurableSet_le (Tests.measurable_historyTestedFrobeniusSq prior (fun _ => s)
      (fun _ => Real.exp (3 * h)) id _ measurable_const measurable_const hz hx).sqrt measurable_const
  have hall : MeasurableSet {z : EuclideanSpace ℝ (Fin S.data.d) | ∀ (k : Fin S.J) (a : Posterior.HullIndex S.J),
      k.val < m → Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
        (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z
          (k, a)))) ≤ cv * S.tol h} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun a => ?_
    by_cases hk : k.val < m
    · simpa [hk] using haux k a
    · simp [hk]
  exact hs.inter (hcs.inter (hce.inter (hkl.inter hall)))

theorem measurableSet_virtualCerts (h cv s : ℝ) :
    MeasurableSet {z : EuclideanSpace ℝ (Fin S.data.d) | VirtualCerts S h prior s z cv} := by
  have := measurableSet_virtualGamma (S := S) (prior := prior) h cv s S.J
  convert this using 1
  ext z
  exact virtualCerts_iff_mem_virtualGamma

end SqrtDiffusion.Complexity.V3Count
