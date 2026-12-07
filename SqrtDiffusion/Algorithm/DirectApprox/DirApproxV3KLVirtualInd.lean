import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLLastCoarseWideInd
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLVirtualGeom

/-!
# `lem:rejection`, the row-by-row induction: the wide record `RhoStar.ExpG.RhoGood` from the virtual certificates V2--V4

`docs/implementation/T5-v3-virtual.md`.  Manuscript: `top_down_proof.tex`, proof of `lem:rejection` (l. 2009--2011): by (V2), (V3) and `eq:mean-H` the exact Euler mean offset is
`≲ c_v² L_h/𝔏₂`, so the second moment `A*` at the Euler look-ahead point is at most `2 c_v L_h`; at a new auxiliary point (V4) bounds `A*`, and the certificates of the preceding
iterates give the displacement `|β_g| ≲_log √(L_h/𝔏₂)` (`prop:geometry`(d)), i.e. the hypotheses `eq:geometry-hypotheses` for the next iterate with `ρ = ρ_*`; by induction they
hold through the last iterate.

* `norm_testedMeanOffset_eq_posterior`: bridge between the two spellings of the mean offset `ζ`.
* `virtual_euler_moment`: from (V2), (V3) (the covariance bounds at `(s,z)` and at the Euler look-ahead point and the forward KL) the mean offset at the Euler look-ahead point
  satisfies `|ζ|² ≤ 8 η L'` (`eq:mean-H`) and `|A*|_F ≤ L'(1 + 8η)`.
* `rhoStarGood_of_virtual`: the exponent-generic wide record `RhoGood ϑ cρ … z m`, for every `m ≤ J`, from the starting moment bound (V1), (V2), (V3) and the second moment bound (V4)
  at the auxiliary points of the rows `< m` (a hypothesis only on the points formed with `ρ_*`); the displacements and the exponential moments at the auxiliary points are derived by
  the prefix induction `coarseTrajectory_prefix_induction`, as in `rhoStarGood_of_local_exp`. -/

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

/-- The mean offset `ζ = v⁻¹ m_{s+τ}(x) - m_s(z)` of the tests is the mean offset of the tested posterior at time `u = s + τ`. -/
theorem testedMeanOffset_eq_posterior (s τ : ℝ) (z x : EuclideanSpace ℝ ι) :
    Tests.testedMeanOffset prior s (Real.exp τ) z x = Posterior.testedMeanOffset prior s z (s + τ) x := by
  unfold Tests.testedMeanOffset Tests.testedBaseMean Posterior.testedMeanOffset
  rw [Real.log_exp, ← Real.exp_neg]
  congr 3
  ring

/-- **`eq:mean-H` at the Euler look-ahead point.**  Covariance bounds `≤ L'` at `(s,z)` and at `(s+3h, Z^E(u₊))` and forward KL at most `η ≤ 1/2` give
`|ζ|² ≤ 8 η L'` and `|A*|_F ≤ L' (1 + 8 η)` for the second moment about the exact starting mean. -/
theorem virtual_euler_moment (s h : ℝ) (hh : 0 ≤ h) (z : EuclideanSpace ℝ ι) {Lv η : ℝ} (hLv : 0 ≤ Lv) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2)
    (hcS : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ Lv)
    (hcE : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h) (coarseTrajectoryEuler prior s h z))) ≤ Lv)
    (hKL : (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z))).toReal ≤ η) :
    ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z (coarseTrajectoryEuler prior s h z)‖ ^ 2 ≤ 8 * η * Lv ∧
    Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
      (coarseTrajectoryEuler prior s h z))) ≤ Lv * (1 + 8 * η) := by
  have hv1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hH : squaredHellinger (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤ η :=
    (squaredHellinger_le_finite_klDiv (posterior_pair_absolutelyContinuous prior _ _ _ _)
      (klDiv_posterior_pair_ne_top prior s (s + 3 * h) z _ |> fun h => h)).trans hKL
  have hoff := norm_sq_testedMeanOffset_le_hellinger prior (s := s) (u := s + 3 * h) (Q := η) (L := Lv) z
    (coarseTrajectoryEuler prior s h z) (by linarith) hη hLv hcS hcE hH
  rw [← testedMeanOffset_eq_posterior prior s (3 * h) z] at hoff
  have hoff' : ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z (coarseTrajectoryEuler prior s h z)‖ ^ 2 ≤
      8 * η * Lv := hoff
  refine ⟨hoff', ?_⟩
  have hcert := (Tests.testedSecondMomentMatrix_certificates prior s (Real.exp (3 * h)) z
    (coarseTrajectoryEuler prior s h z)).2.2
  have hbase : Real.sqrt (frobeniusSq (Tests.testedBaseCovariance prior s (Real.exp (3 * h))
      (coarseTrajectoryEuler prior s h z))) ≤ Lv := by
    rw [Tests.frobenius_testedBaseCovariance, Real.log_exp]
    have hi : ((Real.exp (3 * h))⁻¹) ^ 2 ≤ 1 := by
      have : (Real.exp (3 * h))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1
      have h0 : 0 ≤ (Real.exp (3 * h))⁻¹ := by positivity
      nlinarith
    calc ((Real.exp (3 * h))⁻¹) ^ 2 * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _)
      _ = _ := one_mul _
      _ ≤ Lv := hcE
  nlinarith

/-- The three inequalities of `AuxMomentCert` (second moment, covariance, mean offset) from `|A*|_F ≤ L'` with `L' ≤ 3 L` (the certificate carries `3 L` in all three places). -/
theorem auxMomentCert_of_second_moment (s v L Lv : ℝ) (z x : EuclideanSpace ℝ ι) (hLv : Lv ≤ 3 * L)
    (hA : Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s v z x)) ≤ Lv) :
    AuxMomentCert prior s v L z x := by
  have hc := Tests.testedSecondMomentMatrix_certificates prior s v z x
  have h0 : 0 ≤ Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s v z x)) := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hc.1, hc.2.1]

/-- **`rhoStarGood_of_virtual`: the hypotheses `eq:geometry-hypotheses` for `ρ = ρ_*` through the last iterate, from the virtual certificates.**  The wide record
`RhoGood ϑ cρ … z m` holds for every `m ≤ J` once the starting point satisfies the starting moment bound (V1), the covariance bounds at `(s,z)` and at the Euler look-ahead point
and the forward KL (V2, V3, at the levels `L'`, `η`), and the second moment `|A*|_F ≤ L'` holds at every auxiliary point of the rows `< J` formed with `ρ_*` (V4).  The induction on the
rows is that of `rhoStarGood_of_local_exp`: the displacement of the points of the next row comes from the previous rows (`coarseTrajectory_prefix_induction`), the exponential moments
at them from the starting moment bound (`expMoment_at_query_point`). -/
theorem rhoStarGood_of_virtual {J : ℕ} (cρ : ℝ) [RhoStarOK J cρ] {ϑ : ℝ}
    (hJ : 2 ≤ J) (s h Cstar eps L b d1 : ℝ) (z : EuclideanSpace ℝ ι) {Lv η : ℝ}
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
    (hA : ∀ (k : Fin J) (a : HullIndex J),
      Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
        (coarsePotentialPoint cρ hJ prior s h Cstar z (k, a)))) ≤ Lv) :
    ∀ m : ℕ, m ≤ J → RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m := by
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
      refine ⟨auxMomentCert_of_second_moment prior s _ L Lv z x (by linarith) (hA k a), ?_⟩
      have hdx : ‖x - z - (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s z‖ ≤ 1 := by
        have e : channelPosteriorPairDisplacement prior s (s + 3 * h) z x =
            x - z - (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s z := by
          unfold channelPosteriorPairDisplacement
          rw [add_sub_cancel_left]
        rw [← e]
        exact hdisp.trans hδ1
      exact expMoment_at_query_point prior s (3 * h) h z x hd1 hstart (by linarith) le_rfl h3e hdx hϑ

end SqrtDiffusion.RhoStar.ExpG
