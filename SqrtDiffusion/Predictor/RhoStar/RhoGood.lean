import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryKL
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryDisplacement
import SqrtDiffusion.Tests.PosteriorCertificatePropagation

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # The certificate hypotheses of the exact-score comparison at `ρ_J`

`prop:approximate-exact-counterpart` requires, at the tested points of the exact-score
construction, the covariance, mean displacement, mixed-time Jeffreys and equal-time Jeffreys
certificates, and the exponential moment bound `eq:exp-moment`.  The structure `RhoGood` is the
record-free statement of these hypotheses at a starting point `z`, with the auxiliary points of
the first `m` Picard rows formed with `ρ_J`; it replaces the execution record
`CoarseTrajectoryGoodPrefix` of the exact-score program (no seed, test history or false decision
event is involved).  The certificates at an auxiliary point are the conclusions of the second
moment test (covariance and mean offset); the equal-time Jeffreys certificate is derived from them
(`coarseTrajectory_auxiliary_kl`), as in the manuscript.

The parameter `eps` is the tolerance of the (non-executed) tests and plays no role in the
definition; it is kept so that all statements have the argument pattern of the `Coarse*` chain.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution Posterior Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}

/-- The covariance and mean certificates of the second moment test at the query point `x`. -/
def AuxMomentCert (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s v L : ℝ) (z x : EuclideanSpace ℝ ι) : Prop :=
  Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s v z x)) ≤ 3*L ∧
  Real.sqrt (frobeniusSq (Tests.testedBaseCovariance prior s v x)) ≤ 3*L ∧
  ‖Tests.testedMeanOffset prior s v z x‖^2 ≤ 3*L

variable (cρ : ℝ)
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)

/-- Record-free good starting point: certificates at the starting point, the Euler look-ahead
point and the auxiliary points of the first `m` rows (formed with `ρ_J`). -/
structure RhoGood (cρ : ℝ) [RhoStarOK J cρ] (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ) (z : EuclideanSpace ℝ ι) (m : ℕ) : Prop where
  exp_start : PosteriorExpMoment prior s z (1/32) (16*d1)
  exp_euler : PosteriorExpMoment prior (s+3*h) (coarseTrajectoryEuler prior s h z) (1/32) (16*d1)
  cov_start : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 12*L
  cov_euler : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+3*h)
    (coarseTrajectoryEuler prior s h z))) ≤ 12*L
  mean_euler : ‖Tests.testedMeanOffset prior s (Real.exp (3*h)) z
    (coarseTrajectoryEuler prior s h z)‖^2 ≤ 3*L
  kl_euler : klDiv (Channel.posterior prior s z)
    (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal (2/b)
  aux : ∀ k : Fin J, k.val<m → ∀ a : HullIndex J,
    AuxMomentCert prior s (Real.exp (3*h)) L z (coarsePotentialPoint cρ hJ prior s h Cstar z (k,a)) ∧
    PosteriorExpMoment prior (s+3*h) (coarsePotentialPoint cρ hJ prior s h Cstar z (k,a))
      (1/32) (16*d1)

variable {cρ prior hJ s h Cstar eps L b d1}
theorem RhoGood.mono {z : EuclideanSpace ℝ ι} {m n : ℕ}
    (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m) (hn : n≤m) :
    RhoGood cρ prior hJ s h Cstar eps L b d1 z n :=
  ⟨hg.1,hg.2,hg.3,hg.4,hg.5,hg.6,fun k hk a => hg.aux k (hk.trans_le hn) a⟩

variable (cρ prior hJ s h Cstar eps L b d1)
variable (z : EuclideanSpace ℝ ι) (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
include hg

theorem coarseTrajectoryGoodPrefix_prefix (p : CoarseTrajectoryScale J b d1 h L Cstar)
    (h3 : 3*h≤Real.log 2) (heps : 0<eps) (hepsL : eps≤L) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 12*L ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+3*h) (coarseTrajectoryEuler prior s h z))) ≤ 12*L ∧
    ‖Tests.testedMeanOffset prior s (Real.exp (3*h)) z (coarseTrajectoryEuler prior s h z)‖^2 ≤ 3*L ∧
    klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal (2/b) :=
  ⟨hg.cov_start, hg.cov_euler, hg.mean_euler, hg.kl_euler⟩

theorem coarseTrajectoryGoodPrefix_aux_moment (k : Fin J) (hk : k.val<m) (a : HullIndex J) :
    PosteriorExpMoment prior (s+3*h) (coarsePotentialPoint cρ hJ prior s h Cstar z (k,a)) (1/32) (16*d1) :=
  (hg.aux k hk a).2

theorem coarseTrajectoryGoodPrefix_aux_certificates (heps : 0<eps) (hepsL : eps≤L)
    (k : Fin J) (hk : k.val<m) (a : HullIndex J) :
    AuxMomentCert prior s (Real.exp (3*h)) L z (coarsePotentialPoint cρ hJ prior s h Cstar z (k,a)) :=
  (hg.aux k hk a).1

omit hg in
/-- The covariance at an auxiliary point (`v ∈ [1,2]`) from the second moment test certificate. -/
theorem AuxMomentCert.covariance_source {z x : EuclideanSpace ℝ ι} {v L : ℝ}
    (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (hc : AuxMomentCert prior s v L z x) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+Real.log v) x)) ≤ 12*L := by
  have h := Tests.channelCovariance_frobenius_le_four_testedSecondMoment prior s v hvlo hvhi z x
  exact h.trans (by linarith [hc.1])

omit hg in
open scoped RealInnerProductSpace in
/-- Three-point KL bound with a KL certificate at the base point. -/
theorem starting_kl_le_of_kl_certificates (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s v L j0 j1 : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (hL : 0 ≤ L) (z x Δ : EuclideanSpace ℝ ι)
    (hE : ‖Tests.testedMeanOffset prior s v z x‖ ^ 2 ≤ 3 * L)
    (hK0 : klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + Real.log v) x) ≤
      ENNReal.ofReal j0)
    (hJ1 : jeffreysDiv (Channel.posterior prior (s + Real.log v) x)
      (Channel.posterior prior (s + Real.log v) (x + Δ)) ≤ ENNReal.ofReal j1)
    (hj0 : 0 ≤ j0) (hj1 : 0 ≤ j1) :
    (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + Real.log v) (x + Δ))).toReal ≤
      j0 + j1 + 2 * Real.sqrt 3 * ‖Δ‖ * Real.sqrt L := by
  have hv : 0 < v := by linarith
  rw [Tests.toReal_klDiv_start_auxiliary prior s v hv]
  have hKL0 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK0
  have hKL1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((klDiv_le_jeffreysDiv _ _).trans hJ1)
  rw [ENNReal.toReal_ofReal hj0] at hKL0
  rw [ENNReal.toReal_ofReal hj1] at hKL1
  have hnorm := Tests.norm_le_sqrt_three_mul_of_sq_le hL hE
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm Δ (Tests.testedMeanOffset prior s v z x))
  have hscaled := mul_le_mul_of_nonneg_left hi hv.le
  have hsize := mul_le_mul_of_nonneg_left hnorm (norm_nonneg Δ)
  have hprod := mul_le_mul_of_nonneg_left hsize hv.le
  have hcap := mul_le_mul_of_nonneg_right hvhi
    (show 0 ≤ ‖Δ‖ * (Real.sqrt 3 * Real.sqrt L) by positivity)
  nlinarith only [hKL0, hKL1, hscaled, hprod, hcap]

omit hg in
theorem coarseTrajectory_auxiliary_kl_of_kl {J : ℕ} (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s h L b d1 Cstar : ℝ) (z x : EuclideanSpace ℝ ι)
    (p : CoarseTrajectoryScale J b d1 h L Cstar) (h3 : 3*h ≤ Real.log 2)
    (hE : ‖Tests.testedMeanOffset prior s (Real.exp (3*h)) z (coarseTrajectoryEuler prior s h z)‖^2 ≤ 3*L)
    (hAux : ‖Tests.testedMeanOffset prior s (Real.exp (3*h)) z x‖^2 ≤ 3*L)
    (hK0 : klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal (2/b))
    (hdisp : ‖channelPosteriorPairDisplacement prior s (s+3*h) z x‖ ≤
      coarseTrajectoryDelta J b h L Cstar) :
    (jeffreysDiv (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z))
      (Channel.posterior prior (s+3*h) x)).toReal ≤
        4*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L ∧
    (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s+3*h) x)).toReal ≤
        2/b+6*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L ∧
    (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s+3*h) x)).toReal ≤ 4/b ∧
    klDiv (Channel.posterior prior s z) (Channel.posterior prior (s+3*h) x) ≤ ENNReal.ofReal (4/b) := by
  have hvlo : 1 ≤ Real.exp (3*h) := Real.one_le_exp (by linarith [p.step_pos])
  have hvhi : Real.exp (3*h) ≤ 2 := (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))
  let Δ := x-coarseTrajectoryEuler prior s h z
  have hx : coarseTrajectoryEuler prior s h z+Δ=x := by dsimp [Δ]; abel
  have hδ : ‖Δ‖ ≤ coarseTrajectoryDelta J b h L Cstar := by
    simpa only [coarseTrajectory_displacement_eq_sub_euler, Δ] using hdisp
  have hA : ‖Tests.testedMeanOffset prior s (Real.exp (3*h)) z
      (coarseTrajectoryEuler prior s h z+Δ)‖^2 ≤ 3*L := by rwa [hx]
  have he := Tests.equalTime_jeffreys_le_of_mean_certificates prior s (Real.exp (3*h)) L
    hvlo hvhi p.tolerance_pos.le z (coarseTrajectoryEuler prior s h z) Δ hE hA
  simp only [Real.log_exp,hx] at he
  have he' : (jeffreysDiv (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z))
      (Channel.posterior prior (s+3*h) x)).toReal ≤
      4*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L :=
    he.trans (by gcongr)
  have hJ1 : jeffreysDiv (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z))
      (Channel.posterior prior (s+3*h) x) ≤
      ENNReal.ofReal (4*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L) := by
    rw [← ENNReal.ofReal_toReal (Tests.jeffreys_equalTime_ne_top prior (s+3*h) _ _)]
    exact ENNReal.ofReal_le_ofReal he'
  have hj0 : 0 ≤ 2/b := by have := p.b_pos; positivity
  have hj1 : 0 ≤ 4*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L := by
    have := p.delta_nonneg; positivity
  have hk := starting_kl_le_of_kl_certificates prior s (Real.exp (3*h)) L (2/b)
    (4*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L) hvlo hvhi p.tolerance_pos.le
    z (coarseTrajectoryEuler prior s h z) Δ hE
    (by simpa only [Real.log_exp] using hK0) (by simpa only [Real.log_exp,hx] using hJ1) hj0 hj1
  simp only [Real.log_exp,hx] at hk
  have hk' : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s+3*h) x)).toReal ≤
      2/b+6*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L := by
    have hm : 2*Real.sqrt 3*‖Δ‖*Real.sqrt L ≤
      2*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L := by gcongr
    linarith
  have hk4 : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s+3*h) x)).toReal ≤ 4/b := by
    have hm := p.delta_kl_margin
    calc _ ≤ 2/b+6*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L := hk'
         _ ≤ 2/b+2*(1/b) := by linarith
         _ = 4/b := by ring
  refine ⟨he',hk',hk4,?_⟩
  rw [← ENNReal.ofReal_toReal (klDiv_posterior_pair_ne_top prior s (s+3*h) z x)]
  exact ENNReal.ofReal_le_ofReal hk4

end SqrtDiffusion.RhoStar
