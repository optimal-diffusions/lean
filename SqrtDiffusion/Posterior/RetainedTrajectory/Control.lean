import SqrtDiffusion.Posterior.RetainedTrajectory.Real

/-!
# Real-time hull control along the retained Picard iterate (Track C, part 2)

Retained analogues of `CoarseHullReal`, `CoarseRealMoment` and the covariance part of
`CoarseHullBounds` for the real times `u ∈ I_ι` of the retained mesh.  The hypotheses are the
genuine posterior hypotheses `PositiveTrajectoryTested` for the auxiliary points of the update
`k` (`RetainedTrajectoryTested`) and the explicit smallness guard of the Euler-offset tilt
`64 (17 h²)(B + log(16/((1/80) min{1,L}))) ≤ 1/80` (`B = positiveTrajectoryBudget L D Q δ`).
Nothing about the iterate or its posterior is assumed: `ν_{u,Z^{[k+1]}_u}` is identified with the
weighted measure `H_u ν_{s,z}` (`posterior_retainedPicard_eq`).
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N M : ℕ} {hN : 0 < N} {s h Cstar ρ : ℝ} {x : Fin (M + 1) → ℝ}

/-! ### Identification of the real density -/

section Identification

variable (hm : Predictor.RetainedMeshHyp s h x) {i : Fin M} {z : EuclideanSpace ℝ ι}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : ℕ} {u : ℝ}

include hm in
/-- The hull likelihood of the retained weights at real `u ∈ I_ι` is the density of the complex
Euler tilt at the real parameter `(u - s, Z^{[k+1]}_u - Z^E(u))`. -/
theorem retainedTraj_likelihood_eq (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ)
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    retainedTrajLikelihood prior hN s h Cstar ρ x i z F k u =
      channelComplexTiltDensity prior s z
        (channelComplexRealParameter (u - s)
          (retainedTrajIterate prior hN s x z F k u -
            Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u)) := by
  funext y
  exact congrFun (retainedPicard_hullLikelihood_eq prior hN hm hh hC hρ z F k i hu) y

include hm in
/-- The hull likelihood is real and non-negative: it is the cast of its real part. -/
theorem retainedTraj_likelihood_ofReal (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ)
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) (y : EuclideanSpace ℝ ι) :
    retainedTrajLikelihood prior hN s h Cstar ρ x i z F k u y =
      (retainedTrajDensity prior hN s h Cstar ρ x i z F k u y : ℂ) := by
  unfold retainedTrajDensity
  rw [retainedTraj_likelihood_eq prior hm hh hC hρ hu, channelComplexTiltDensity_real,
    Complex.ofReal_re]

include hm in
theorem retainedTraj_density_nonneg (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ)
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) (y : EuclideanSpace ℝ ι) :
    0 ≤ retainedTrajDensity prior hN s h Cstar ρ x i z F k u y := by
  unfold retainedTrajDensity
  rw [retainedTraj_likelihood_eq prior hm hh hC hρ hu, channelComplexTiltDensity_real,
    Complex.ofReal_re]
  exact div_nonneg (Real.exp_nonneg _) (channelEuler_partition_pos prior s (u - s) z _).le

include hm in
theorem measurable_retainedTrajDensity (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ)
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    Measurable (retainedTrajDensity prior hN s h Cstar ρ x i z F k u) := by
  have : retainedTrajDensity prior hN s h Cstar ρ x i z F k u = fun y =>
      (channelComplexTiltDensity prior s z (channelComplexRealParameter (u - s)
        (retainedTrajIterate prior hN s x z F k u -
          Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u)) y).re := by
    funext y
    unfold retainedTrajDensity
    rw [retainedTraj_likelihood_eq prior hm hh hC hρ hu]
  rw [this]
  exact Complex.measurable_re.comp (measurable_channelComplexTiltDensity prior s z _)

include hm in
/-- **The posterior at the retained iterate** (exact scores, real time): `ν_{u,Z^{[k+1]}_u}` is
`positiveWeightMeasure ν_{s,z}` of the real density `H_u`. -/
theorem retainedTraj_posterior_eq (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ)
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u) =
      positiveWeightMeasure (Channel.posterior prior s z)
        (retainedTrajDensity prior hN s h Cstar ρ x i z F k u) :=
  posterior_retainedPicard_eq prior hN hm hh hC hρ z F k i hu

/-- The displacement of the pair `((s,z), (u, Z))` is `Z - Z^E(u)`. -/
theorem retainedTraj_pairDisplacement (s u : ℝ) (z Z : EuclideanSpace ℝ ι) :
    channelPosteriorPairDisplacement prior s u z Z =
      Z - Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u := by
  unfold channelPosteriorPairDisplacement Predictor.directEulerCurve
  module

end Identification

/-! ### Smallness of the Euler offset and the KL sum -/

section Smallness

variable {L D Q δ : ℝ}

/-- `log(16/((1/80) min{1,L})) ≥ 0` for `L > 0`. -/
theorem retainedTraj_log_nonneg (hL : 0 < L) :
    0 ≤ Real.log (16 / ((1 / 80) * min 1 L)) := by
  have hden : 0 < (1 / 80 : ℝ) * min 1 L := mul_pos (by norm_num) (lt_min (by norm_num) hL)
  have hden1 : (1 / 80 : ℝ) * min 1 L ≤ 1 / 80 := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (min_le_left 1 L) (by norm_num : (0 : ℝ) ≤ 1 / 80)
  exact Real.log_nonneg (by rw [le_div_iff₀ hden]; linarith)

variable (hm : Predictor.RetainedMeshHyp s h x) {i : Fin M} {z : EuclideanSpace ℝ ι}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : ℕ} {u : ℝ}

include hm in
/-- The guard `64 (17 h²)(B + log(16/((1/80) min{1,L}))) ≤ 1/80` gives the smallness of the Euler
offset `c_u` at every real `u ∈ I_ι`: `64 |c_u| (B + log) ≤ 1/80`, `64 |c_u| B ≤ 1/80` and
`|c_u| ≤ 17 (u-s) h`. -/
theorem retainedTraj_tilt_small (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2) (hρ : 1 ≤ ρ)
    (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar) (hL : 0 < L) (hB : 1 ≤ positiveTrajectoryBudget L D Q δ)
    (hc : 64 * (17 * h ^ 2) * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80)
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    ‖Predictor.hullEulerOffset s h (u : ℂ)‖ ≤ 17 * (u - s) * h ∧
      64 * ‖Predictor.hullEulerOffset s h (u : ℂ)‖ * (positiveTrajectoryBudget L D Q δ +
        Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80 ∧
      64 * ‖Predictor.hullEulerOffset s h (u : ℂ)‖ * positiveTrajectoryBudget L D Q δ ≤ 1 / 80 := by
  obtain ⟨hsu, hus⟩ := retainedTraj_time_bounds hm hu
  have hcoef := (retainedTraj_coefficients (N := 0) (Cstar := Cstar) (ρ := ρ) hm hh h3 hρ hρ' hC hu).1
  have hcn : ‖Predictor.hullEulerOffset s h (u : ℂ)‖ ≤ 17 * (u - s) * h := hcoef.c_le
  have hlog := retainedTraj_log_nonneg hL
  have hc0 : 0 ≤ ‖Predictor.hullEulerOffset s h (u : ℂ)‖ := norm_nonneg _
  have hle : ‖Predictor.hullEulerOffset s h (u : ℂ)‖ ≤ 17 * h ^ 2 := by
    refine hcn.trans ?_
    nlinarith
  have h1 : 64 * ‖Predictor.hullEulerOffset s h (u : ℂ)‖ * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80 := by
    refine le_trans ?_ hc
    gcongr
  refine ⟨hcn, h1, le_trans ?_ h1⟩
  gcongr
  linarith

/-- The KL sum of the tested family is at most `Q`. -/
theorem retainedTraj_klSum_le (hT : RetainedTrajectoryTested prior hN s h Cstar ρ x i z F k L D Q δ) :
    0 ≤ ∑ b : Fin (N + 1) × Bool, (InformationTheory.klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (hullTestedTime s h b)
          (retainedTrajAux prior hN s h Cstar ρ x i z F k b))).toReal ∧
      ∑ b : Fin (N + 1) × Bool, (InformationTheory.klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (hullTestedTime s h b)
          (retainedTrajAux prior hN s h Cstar ρ x i z F k b))).toReal ≤ Q := by
  refine ⟨Finset.sum_nonneg fun b _ => ENNReal.toReal_nonneg, ?_⟩
  have hfin : ∀ b ∈ (Finset.univ : Finset (Fin (N + 1) × Bool)),
      InformationTheory.klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (hullTestedTime s h b)
          (retainedTrajAux prior hN s h Cstar ρ x i z F k b)) ≠ ⊤ :=
    fun b _ => klDiv_posterior_pair_ne_top prior s _ z _
  rw [← ENNReal.toReal_sum hfin]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hT.kl).trans_eq
    (ENNReal.toReal_ofReal hT.Q_nonneg)

end Smallness

/-- The remainder `M' = 32 C(2) ς J_{KL} + 3584 ε²` of `trajectory_hull_control`, with the weight
mass `ς = ∑ Re ς_{r,±}`, the offset size `‖c‖`, the budget `B` and the KL sum `J_{KL}`;
`ε = ‖c‖ B/(1/80)`. -/
def retainedTrajRemainder (mass c B Jkl : ℝ) : ℝ :=
  32 * interpolationRemainderConstant 2 * mass * Jkl + 3584 * (c * B / (1 / 80)) ^ 2

/-! ### The hull control at real times -/

section HullControl

variable {L D Q δ : ℝ}
variable (hm : Predictor.RetainedMeshHyp s h x) (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
  (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar)
  {i : Fin M} {z : EuclideanSpace ℝ ι}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : ℕ}
  (hT : RetainedTrajectoryTested prior hN s h Cstar ρ x i z F k L D Q δ)
  (hc : 64 * (17 * h ^ 2) * (positiveTrajectoryBudget L D Q δ +
    Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80)
  {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ))
include hm hh h3 hρ hρ' hC hT hc hu

/-- **Real-time hull control for the retained iterate** (`lem:trajectory-neighborhood`,
(a) and (b), at real times and at the starting-point exponent `1/80`).  Write `μ = ν_{s,z}`,
`w = H_u` (real, `retainedTrajDensity`), `ν = ν_{u,Z^{[k+1]}_u}`, `U = Y_s - m_s`,
`Θ = |U|² + |r_s·U|`, `c = c_u` and `B = positiveTrajectoryBudget L D Q δ`.  Then
`ν = w μ`, `∫ w dμ = 1`, `∫ (w-1)² dμ ≤ M'`, `∫ w e^{θ''Θ} dμ ≤ 4e^B` for `θ'' + |c| ≤ 1/80`,
`|Cov_ν(U)|_F ≤ 158 L`, and, for every direction `v`,
`(E_ν⟨v,U⟩)² ≤ M' ∫ ⟨v,U⟩² dμ`, where `M'` is `retainedTrajRemainder`. -/
theorem retainedTraj_hullControl :
    Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u) =
        positiveWeightMeasure (Channel.posterior prior s z)
          (retainedTrajDensity prior hN s h Cstar ρ x i z F k u) ∧
      (∫ y, retainedTrajDensity prior hN s h Cstar ρ x i z F k u y
        ∂Channel.posterior prior s z) = 1 ∧
      (MemLp (fun y => retainedTrajDensity prior hN s h Cstar ρ x i z F k u y - 1) 2
          (Channel.posterior prior s z) ∧
        (∫ y, (retainedTrajDensity prior hN s h Cstar ρ x i z F k u y - 1) ^ 2
            ∂Channel.posterior prior s z) ≤
          retainedTrajRemainder
            (∑ b : Fin (N + 1) × Bool,
              (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ) b).re)
            ‖Predictor.hullEulerOffset s h (u : ℂ)‖ (positiveTrajectoryBudget L D Q δ)
            (∑ b : Fin (N + 1) × Bool, (InformationTheory.klDiv (Channel.posterior prior s z)
              (Channel.posterior prior (hullTestedTime s h b)
                (retainedTrajAux prior hN s h Cstar ρ x i z F k b))).toReal)) ∧
      (∀ θ'' : ℝ, θ'' + ‖Predictor.hullEulerOffset s h (u : ℂ)‖ ≤ 1 / 80 →
        Integrable (fun y => retainedTrajDensity prior hN s h Cstar ρ x i z F k u y *
          Real.exp (θ'' * channelExpMomentStatistic prior s z y)) (Channel.posterior prior s z) ∧
        (∫ y, retainedTrajDensity prior hN s h Cstar ρ x i z F k u y *
          Real.exp (θ'' * channelExpMomentStatistic prior s z y) ∂Channel.posterior prior s z) ≤
            4 * Real.exp (positiveTrajectoryBudget L D Q δ)) ∧
      Real.sqrt (frobeniusSq (realCenteredSecondMoment
        (Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u))
        (Channel.posteriorFluctuation prior s z))) ≤ 158 * L ∧
      (∀ v : EuclideanSpace ℝ ι,
        (∑ j, v j * ∫ y, Channel.posteriorFluctuation prior s z y j
          ∂Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u)) ^ 2 ≤
        retainedTrajRemainder
            (∑ b : Fin (N + 1) × Bool,
              (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ) b).re)
            ‖Predictor.hullEulerOffset s h (u : ℂ)‖ (positiveTrajectoryBudget L D Q δ)
            (∑ b : Fin (N + 1) × Bool, (InformationTheory.klDiv (Channel.posterior prior s z)
              (Channel.posterior prior (hullTestedTime s h b)
                (retainedTrajAux prior hN s h Cstar ρ x i z F k b))).toReal) *
          ∫ y, ⟪v, Channel.posteriorFluctuation prior s z y⟫ ^ 2
            ∂Channel.posterior prior s z) := by
  have hC0 : 0 < Cstar := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hL := hT.scale_pos
  obtain ⟨-, hc', -⟩ := retainedTraj_tilt_small hm hh h3 hρ hρ' hC
    hL hT.one_le_budget hc hu
  have key := retainedHull_positiveTrajectory_control prior hm hh h3 hρ hρ' hC i
    (retainedHullCoefficients hN s x (Channel.posteriorMean prior s z) F z k i)
    (retainedTraj_mem_ellipse hm hρ hu) hT hc'
  simp only [] at key
  have hparam : (((u : ℂ) - (s : ℂ)),
      retainedHullDisplacement s (x i.castSucc) (x i.succ)
        (retainedHullCoefficients hN s x (Channel.posteriorMean prior s z) F z k i) (u : ℂ)) =
      channelComplexRealParameter (u - s)
        (retainedTrajIterate prior hN s x z F k u -
          Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u) := by
    have h2 := (retainedPicard_succ_eq_euler_add_hull hN hm z (Channel.posteriorMean prior s z) F k
      i hu).2
    unfold channelComplexRealParameter
    rw [Complex.ofReal_sub, h2]
  rw [hparam] at key
  have hH : channelComplexTiltDensity prior s z (channelComplexRealParameter (u - s)
      (retainedTrajIterate prior hN s x z F k u -
        Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u)) =
      fun y => (retainedTrajDensity prior hN s h Cstar ρ x i z F k u y : ℂ) := by
    funext y
    rw [← retainedTraj_likelihood_eq prior hm hh hC0 hρ0 hu,
      retainedTraj_likelihood_ofReal prior hm hh hC0 hρ0 hu]
  rw [hH] at key
  simp only [] at key
  obtain ⟨⟨hmass, -⟩, ⟨hL2, hL2b⟩, hexp, ⟨hcov, -⟩, hmean⟩ := key
  set w := retainedTrajDensity prior hN s h Cstar ρ x i z F k u with hw
  have hwm : Measurable w := measurable_retainedTrajDensity prior hm hh hC0 hρ0 hu
  have hw0 : ∀ y, 0 ≤ w y := retainedTraj_density_nonneg prior hm hh hC0 hρ0 hu
  have hν := retainedTraj_posterior_eq prior (hN := hN) (z := z) (F := F) (k := k) hm hh hC0 hρ0 hu
  refine ⟨hν, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [integral_complex_ofReal] at hmass
    exact_mod_cast hmass
  · have := hL2.re
    simpa using this
  · have e : (∫ y, (w y - 1) ^ 2 ∂Channel.posterior prior s z) =
        ∫ y, ‖(w y : ℂ) - 1‖ ^ 2 ∂Channel.posterior prior s z := by
      congr 1
      ext y
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [e]
    exact hL2b
  · intro θ'' hθ''
    obtain ⟨hI, hB⟩ := hexp θ'' hθ''
    have hnorm : ∀ y, ‖(w y : ℂ)‖ = w y := fun y => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 y)]
    simp only [hnorm] at hI hB
    exact ⟨hI, hB⟩
  · rw [hν]
    have hcm : complexCenteredSecondMoment (Channel.posterior prior s z) (fun y => (w y : ℂ))
        (Channel.posteriorFluctuation prior s z) = fun i j =>
        ((realCenteredSecondMoment (positiveWeightMeasure (Channel.posterior prior s z) w)
          (Channel.posteriorFluctuation prior s z) i j : ℝ) : ℂ) := by
      funext a b
      exact retainedTraj_complexCenteredSecondMoment_ofReal w _ hwm hw0 a b
    rw [hcm, ← sqrt_frobeniusSq_eq_complexFrobeniusNorm] at hcov
    exact hcov
  · intro v
    rw [hν]
    obtain ⟨-, h3', -⟩ := hmean v
    have hcw : ∀ j, (complexWeightedMean (Channel.posterior prior s z) (fun y => (w y : ℂ))
        (Channel.posteriorFluctuation prior s z) j).re =
        ∫ y, Channel.posteriorFluctuation prior s z y j
          ∂positiveWeightMeasure (Channel.posterior prior s z) w := fun j => by
      rw [retainedTraj_complexWeightedMean_ofReal w _ hwm hw0, Complex.ofReal_re]
    simp only [hcw] at h3'
    exact h3'

end HullControl

end SqrtDiffusion.Posterior
