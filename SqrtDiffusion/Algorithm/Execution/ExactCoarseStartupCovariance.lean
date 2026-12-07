import SqrtDiffusion.Posterior.CoarseStartupHull
import SqrtDiffusion.Algorithm.Execution.ExactCoarseRealMoment
import SqrtDiffusion.Algorithm.Execution.ExactCoarseResidual

/-! # Startup covariance and exponential moment of the final exact coarse candidate

On the startup interval the returned candidate is the Euler curve `Z^E(u) = z + (e^{u-s} - 1) m_s(z)`.
Its covariance `|C_u|_F` and its exponential moment bound `eq:exp-moment` follow from the starting-point
certificates through the uniformly weighted hull of the zero coefficient array (`Posterior/CoarseStartupHull`)
and the real-time recentering of `Posterior/RealTimeExpMomentRecentering`.  No hypothesis beyond the
earlier-good prefix is used.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters

section Generic
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar b d1 L : ℝ) (z : EuclideanSpace ℝ ι)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar)
variable (hT0 : CoarseTrajectoryPriorFamily prior hJ s h Cstar b d1 L z 0)
variable (hrad : directCoarseStartup J h≤eulerTiltCommonRadius (1/32)/(16*d1))
include p h3 hC hT0 hrad

/-- **Startup covariance and exponential moment of the Euler iterate.**  At every real time of the startup
interval after the starting time, the Euler point has `|C_t|_F ≤ 7584 L` and the exponential moment bound
`eq:exp-moment`, from the starting-point certificates and the common-centre moment of the uniform hull. -/
theorem coarseStartup_euler_bounds {t : ℝ} (ht0 : s<t) (ht : t≤s+directCoarseStartup J h) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior t (eulerMap prior s (t-s) z)))≤7584*L ∧
    PosteriorExpMoment prior t (eulerMap prior s (t-s) z) (1/1920)
      (3*(coarseTrajectoryDbar J b d1 h L Cstar+Real.log 4)) := by
  have hh := p.step_pos
  have hJ0 : J≠0 := by omega
  have hτ0 : 0<t-s := sub_pos.mpr ht0
  have hτ0' : directCoarseStartup J h≤h := (directCoarseStartup_le_half hJ hh).trans (by linarith)
  have hτh : t-s≤h := by linarith
  obtain ⟨y,hy0,hy1,hyς⟩ := hullTotalWeight_real hh (x := t) ht0.le (by linarith)
  have hypos : y≠0 := by
    have h1 := hullTotalWeight_ofReal s h t
    rw [hyς] at h1
    have h2 : y=((Real.exp (t-s))^2-1)/(Real.exp (6*h)-1) := by exact_mod_cast h1
    rw [h2]
    apply ne_of_gt
    apply div_pos
    · have : t-s+1<Real.exp (t-s) := Real.add_one_lt_exp hτ0.ne'
      nlinarith
    · exact exp_six_mul_sub_one_pos hh
  have hnorm : ‖(t:ℂ)-(s:ℂ)‖=t-s := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
  have hcn : ‖hullEulerOffset s h (t:ℂ)‖≤17*(t-s)*h := by
    have := norm_hullEulerOffset_le (s := s) hh h3 (u := (t:ℂ)) (by rw [hnorm]; linarith)
    rwa [hnorm] at this
  have hσ : HullCoefficients (startupHullWeights J y) (hullEulerOffset s h (t:ℂ)) (17*(t-s)*h) := by
    refine ⟨fun k => ?_, fun k => ?_, ?_, hcn⟩
    · simp only [startupHullWeights, Complex.ofReal_re]
      positivity
    · unfold startupHullWeights
      rw [Complex.ofReal_im, Complex.ofReal_re, abs_zero]
      positivity
    · rw [sum_startupHullWeights J hJ0 y, Complex.norm_real, Real.norm_of_nonneg hy0]
      linarith
  have hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (hullAuxPoint prior J s h Cstar (26/25) z (fun _ _ => 0)) (12*L) (16*d1)
      (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L Cstar) := hT0
  have hbud := hT.one_le_budget
  have hden : 0<(1/80:ℝ)*min 1 (12*L) :=
    mul_pos (by norm_num) (lt_min (by norm_num) hT.scale_pos)
  have hden1 : (1/80:ℝ)*min 1 (12*L)≤1/80 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 (12*L)) (by norm_num : (0:ℝ)≤1/80)
  have hlog : 0≤Real.log (16/((1/80)*min 1 (12*L))) := Real.log_nonneg (by
    rw [le_div_iff₀ hden]; linarith)
  have hcsmall : 64*‖hullEulerOffset s h (t:ℂ)‖*(positiveTrajectoryBudget (12*L) (16*d1)
      (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L Cstar)+
      Real.log (16/((1/80)*min 1 (12*L))))≤1/80 := by
    have h34 : ‖hullEulerOffset s h (t:ℂ)‖≤34*h^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h34 (by norm_num))
      (by linarith)).trans p.tilt_guard
  have hH := startup_hullLikelihood_eq prior hJ0 s hh (by linarith : 0<Cstar) hyς hypos z
  have hK : 1≤16*d1 := by have := p.intrinsic; linarith
  have hτ : |t-s|≤eulerTiltCommonRadius (1/32)/(16*d1) := by
    rw [abs_of_pos hτ0]; linarith
  have hv : Real.exp (t-s)≤2 := by
    calc Real.exp (t-s)≤Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log (by norm_num)
  have hpt : s+(t-s)=t := by ring
  have hE : channelEulerPoint prior s (t-s) z 0=eulerMap prior s (t-s) z :=
    channelEulerPoint_zero_eq_eulerMap prior s (t-s) z
  refine ⟨?_, ?_⟩
  · have hcov := hullLikelihood_real_euler_covariance_le prior s z hT hσ hcsmall hH hK hτ hT.exp_start hv
    rw [hpt, hE] at hcov
    linarith
  · obtain ⟨hi,hb⟩ := hullLikelihood_real_common_centre_moment prior s z hT hσ hcsmall hH
    rw [hpt, hE] at hi hb
    have hDb := p.Dbar_nonneg
    have hK4 : 4*Real.exp (positiveTrajectoryBudget (12*L) (16*d1) (coarseTrajectoryQ J b)
        (coarseTrajectoryDelta J b h L Cstar)) =
        Real.exp (coarseTrajectoryDbar J b d1 h L Cstar+Real.log 4) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
      unfold coarseTrajectoryDbar
      ring
    rw [hK4] at hb
    have hdisp : ‖channelPosteriorPairDisplacement prior s t z (eulerMap prior s (t-s) z)‖≤0 := by
      simp [channelPosteriorPairDisplacement, eulerMap]
    have hlog4 : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
    have hmom := posteriorExpMoment_of_common_centre prior s t z (eulerMap prior s (t-s) z)
      (c₀ := 1/160) (K := coarseTrajectoryDbar J b d1 h L Cstar+Real.log 4) (δ := 0)
      (by norm_num) (by norm_num) (by linarith) ht0.le hv hdisp hi hb
    norm_num only [show (1/160:ℝ)/12 = 1/1920 by norm_num] at hmom
    simpa using hmom

end Generic

section Canonical
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ)

/-- On the startup interval every row of the canonical coarse Picard iteration is the Euler map. -/
theorem canonicalCoarsePicard_startup_euler (hh : 0<h) (K : ℕ) (x : EuclideanSpace ℝ ι) {u : ℝ}
    (hu : u∈directCoarseStartupInterval J s h) :
    canonicalCoarsePicard prior hJ s h K u x=eulerMap prior s (u-s) x := by
  rw [canonicalCoarsePicard, directCoarsePicard_on_startup hJ s hh x _ _ K hu]
  rfl

end Canonical

section Exact
variable {c : Constants} {data : ProblemData} {H : Type*}
variable (p : ExactSchedule c data) (Cstar : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (s h : ℝ) (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin p.common.J → HullIndex p.common.J → Fin p.common.J →
  EuclideanSpace ℝ (Fin data.d))
variable (hc : DirectCoarseResidualCalibration c Cstar) (hC : 32≤Cstar)
variable (hlo : p.hF≤h) (hhi : h≤p.hC)

include hc hC hlo hhi in
/-- **Startup covariance and exponential moment of the final exact coarse candidate.** On the closed startup
interval the candidate (every row, in particular the returned one) has `|C_u|_F ≤ 7584 L_h` and the
exponential moment bound `eq:exp-moment` with exponent `1/1920` and budget `1700 J^3 d_1`. -/
theorem exactCoarseStartup_certificates (m : ℕ) (w : H)
    (hg : ExactCoarseTrajectoryGoodPrefix p Cstar prior s h z g0 g1 gs m w) (K : ℕ) {u : ℝ}
    (hu : u∈directCoarseStartupInterval p.common.J s h) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
      (canonicalCoarsePicard prior p.common.two_le_J s h K u (z w))))≤7584*p.tolerance h ∧
    PosteriorExpMoment prior u (canonicalCoarsePicard prior p.common.two_le_J s h K u (z w))
      (1/1920) (1700*(p.common.J:ℝ)^3*p.common.d1) := by
  obtain ⟨hp,h3,heps,hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hc.1 hC hlo hhi
  have hh := hp.step_pos
  have heu := canonicalCoarsePicard_startup_euler prior p.common.two_le_J s h hh K (z w) hu
  rw [heu]
  have hpre := coarseTrajectoryGoodPrefix_prefix prior p.common.two_le_J s h Cstar _ _ _ _ z g0 g1 gs
    w m hg hp h3 heps hepsL
  have hbud := hp.real_moment_budget_le hC
  rcases eq_or_lt_of_le hu.1 with hs | hs
  · subst hs
    have e0 : eulerMap prior s (s-s) (z w)=z w := by simp [eulerMap]
    rw [e0]
    refine ⟨hpre.1.trans (by have := hp.tolerance_pos; linarith), ?_⟩
    have hj := hp.J_cube
    have hd := hp.intrinsic
    exact (hg.2.2.1.mono (by norm_num : (1/1920:ℝ)≤1/32)).mono_budget (by nlinarith)
  · have hT0 := coarseTrajectory_zero_family prior p.common.two_le_J s h Cstar _ _ _ _ z g0 g1 gs w m hg
      hp h3 heps hepsL
    have hrad := p.directResidual_startup_radius hc hlo hhi
    obtain ⟨hcov, hmom⟩ := coarseStartup_euler_bounds prior p.common.two_le_J s h Cstar _ _ _ (z w) hp h3 hC
      hT0 hrad hs hu.2
    refine ⟨hcov, hmom.mono_budget ?_⟩
    nlinarith [sq_nonneg (4/3*coarseContractionFirstBound (J := p.common.J) h p.common.L2 (p.tolerance h))]

end Exact

end SqrtDiffusion.Algorithm.Execution
