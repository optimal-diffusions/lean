import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndLast
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Posterior.ForwardMoments

/-! # `lem:last-coarse-acceptance`: `RhoGood` by induction on the rows, from the local posterior lemma

`rhoGood_of_local`: at a starting point `z` with `PosteriorExpMoment prior s z (1/32) (16 d₁)` and numerical margins
(hypotheses `hτ`, `hδ`, `hnum`, `hε`, `hjeff`, discharged for the schedule in `DirApproxV3BndLastSched`), the record-free
certificate hypotheses `RhoGood cρ … z m` of the exact-score comparison at `ρ_J` hold for **every** `m ≤ J`, with no executed
test.  The inductive step uses the family induction already available at row `n` (`coarsePotentialPoint_displacement_le`) to
place the auxiliary points of row `n` in the local ball, then `auxMomentCert_of_local`.

Inputs not derived (explicit hypotheses): the own-centered exponential moments `(1/32, 16 d₁)` at the Euler look-ahead
point and at every auxiliary point (`hmE`, `hmA`; the content of `lem:forward-posterior-moments`, see
`forwardNominal_of_strong_start`).
-/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution SqrtDiffusion.RhoJ
  SqrtDiffusion.Parameters

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **The nominal moments of `lem:forward-posterior-moments` in the form `(1/32, 16 d₁)`.**  For a starting event
`PosteriorExpMoment prior s z κ K₀`, `κ > 0`, `K₀ ≤ A d₁`, and the Euler-type point `x = z + (e^τ-1) m_s + Δ`,
`0 ≤ τ ≤ 3h ≤ τ_*(κ)`, `|Δ| ≤ 1`, `lem:forward-posterior-moments` gives the moment with exponent `c_f` and level
`C_f (A+1) d₁`; if `1/32 ≤ c_f` and `(1/32)/c_f · C_f (A+1) ≤ 16`, Jensen (exponent lowering) gives `(1/32, 16 d₁)`.
Here only the first half is proved, as `forwardMoments_nominal` (re-exported); the Jensen step is the hypothesis
`hjensen` (a statement about the exponent/level only). -/
theorem forwardNominal_of_strong_start (s τ h : ℝ) (z Δ : EuclideanSpace ℝ ι) {κ K₀ A d₁ : ℝ}
    (hκ : 0 < κ) (hd₁ : 1 ≤ d₁) (hK₀ : 0 ≤ K₀) (hKA : K₀ ≤ A * d₁)
    (hm : PosteriorExpMoment prior s z κ K₀) (hτ0 : 0 ≤ τ) (hτh : τ ≤ 3 * h)
    (h3 : 3 * h ≤ forwardMomentsTauStar κ) (hΔ : ‖Δ‖ ≤ 1)
    (hjensen : PosteriorExpMoment prior (s + τ) (channelEulerPoint prior s τ z Δ) (forwardMomentsExp κ)
      (forwardMomentsConst κ * (A + 1) * d₁) →
      PosteriorExpMoment prior (s + τ) (channelEulerPoint prior s τ z Δ) (1 / 32) (16 * d₁)) :
    PosteriorExpMoment prior (s + τ) (channelEulerPoint prior s τ z Δ) (1 / 32) (16 * d₁) :=
  hjensen (forwardMoments_nominal prior s τ h z Δ (Channel.posteriorMean prior s z) hκ hd₁ hK₀ hKA hm hτ0 hτh h3 hΔ
    (E := 0) (by simp)).1

section Induction
variable {J : ℕ} (cρ : ℝ) [RhoJOK J cρ]
variable (hJ : 2 ≤ J) (s h Cstar eps L b d1 : ℝ) (z : EuclideanSpace ℝ ι)

/-- **`RhoGood` for every row from the local posterior lemma.** -/
theorem rhoGood_of_local
    (p : CoarseTrajectoryScale J b d1 h L Cstar) (h3 : 3 * h ≤ Real.log 2) (hC : 32 ≤ Cstar)
    (heps : 0 < eps) (hepsL : eps ≤ L)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1))
    (hd1 : 1 ≤ d1)
    (hτ : 3 * h ≤ fineLocalRadius (1 / 32) 16 / d1)
    (hδ : coarseTrajectoryDelta J b h L Cstar ≤ fineLocalRadius (1 / 32) 16 / Real.sqrt d1)
    (hnum : fineLocalCovConstant (1 / 32) 16 * d1 +
      (fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (d1 * Real.sqrt d1) +
        fineLocalMeanSpaceConstant (1 / 32) 16 * coarseTrajectoryDelta J b h L Cstar * d1) ^ 2 ≤ 3 * L)
    (hε : 160 * (Real.exp (3 * h) ^ 2 - 1) * 16 * d1 ≤ 1 / 32)
    (hjeff : 1792 * ((Real.exp (3 * h) ^ 2 - 1) * ((5 / 2) * 16 * d1) / (1 / 32)) ^ 2 ≤ 2 / b)
    (hmE : PosteriorExpMoment prior (s + 3 * h) (coarseTrajectoryEuler prior s h z) (1 / 32) (16 * d1))
    (hmA : ∀ (k : Fin J) (a : HullIndex J),
      PosteriorExpMoment prior (s + 3 * h) (coarsePotentialPoint cρ hJ prior s h Cstar z (k, a))
        (1 / 32) (16 * d1)) :
    ∀ m : ℕ, m ≤ J → RhoGood cρ prior hJ s h Cstar eps L b d1 z m := by
  have hh := p.step_pos
  have hδ0 := p.delta_nonneg
  have hv1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hv2 : Real.exp (3 * h) ≤ 2 :=
    (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))
  have hc : (0 : ℝ) < 1 / 32 := by norm_num
  have hC16 : (1 : ℝ) ≤ 16 := by norm_num
  have hLoc : LocalMoments prior s z (1 / 32) 16 d1 := hstart
  -- the Euler look-ahead point (zero displacement)
  have hEulerEq : channelEulerPoint prior s (3 * h) z 0 = coarseTrajectoryEuler prior s h z := by
    rw [channelEulerPoint_zero_eq_eulerMap, coarseTrajectoryEuler_eq_eulerMap]
  have hEcert : AuxMomentCert prior s (Real.exp (3 * h)) L z (coarseTrajectoryEuler prior s h z) := by
    rw [← hEulerEq]
    exact auxMomentCert_of_local prior s h z 0 hc hC16 hd1 hh.le hLoc hτ (by simpa using hδ0) hδ hnum
  have hcovS : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 12 * L := by
    have hτ0 : |(0 : ℝ)| ≤ fineLocalRadius (1 / 32) 16 / d1 := by
      rw [abs_zero]; exact div_nonneg (fineLocalRadius_pos hc hC16).le (by linarith)
    have := (fineLocal_real_bounds prior s 0 z 0 hc hC16 hd1 hLoc hτ0
      (by rw [norm_zero]; exact div_nonneg (fineLocalRadius_pos hc hC16).le (Real.sqrt_nonneg _))).2
    have hz : channelEulerPoint prior s 0 z 0 = z := by simp [channelEulerPoint]
    rw [hz, add_zero] at this
    have hD : 0 ≤ (fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (d1 * Real.sqrt d1) +
        fineLocalMeanSpaceConstant (1 / 32) 16 * coarseTrajectoryDelta J b h L Cstar * d1) ^ 2 := sq_nonneg _
    have hL : 0 ≤ L := by
      have := p.tolerance_pos; linarith
    linarith
  have hKL : klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal (2 / b) := by
    have hj := fineEuler_jeffreys_le prior s (3 * h) z 0 hc hC16 hd1 hstart (by linarith)
      (by simp; positivity) hε
    rw [hEulerEq] at hj
    refine (klDiv_le_jeffreysDiv _ _).trans ?_
    rw [← ENNReal.ofReal_toReal hj.1]
    exact ENNReal.ofReal_le_ofReal (hj.2.trans hjeff)
  intro m
  induction m with
  | zero =>
    intro _
    have hcE : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
        (coarseTrajectoryEuler prior s h z))) ≤ 12 * L := by
      have := AuxMomentCert.covariance_source (prior := prior) (s := s) hv1 hv2 hEcert
      rwa [Real.log_exp] at this
    exact ⟨hstart, hmE, hcovS, hcE, hEcert.2.2, hKL, fun k hk a => absurd hk (by omega)⟩
  | succ n ih =>
    intro hn
    have hg := ih (by omega)
    have hfam := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z n hg p h3 hC heps
      hepsL (by omega)
    refine ⟨hg.1, hg.2, hg.3, hg.4, hg.5, hg.6, ?_⟩
    intro k hk a
    by_cases hkn : k.val < n
    · exact hg.aux k hkn a
    · have hkeq : k.val = n := by omega
      refine ⟨?_, hmA k a⟩
      have hdisp := coarsePotentialPoint_displacement_le cρ prior hJ s h z Cstar b d1 L p h3 hC k.val
        (by rw [hkeq]; exact hfam n le_rfl) k rfl a
      set x := coarsePotentialPoint cρ hJ prior s h Cstar z (k, a) with hx
      have hxe : x = channelEulerPoint prior s (3 * h) z (channelPosteriorPairDisplacement prior s (s + 3 * h) z x) := by
        unfold channelEulerPoint channelPosteriorPairDisplacement
        simp only [add_sub_cancel_left]
        abel
      rw [hxe]
      exact auxMomentCert_of_local prior s h z _ hc hC16 hd1 hh.le hLoc hτ hdisp hδ hnum

end Induction

end SqrtDiffusion.Algorithm.DirectApprox
