import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySignedTraceBound
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliaryDensityRemainder
import SqrtDiffusion.Algorithm.Execution.CoarseFrobeniusMoment

/-! # Genuine density distortion on every original Euler-to-auxiliary segment

All bounds are pointwise original-prefix conclusions. The determinant is
proved positive using the actual perturbed-Euler theorem. No retained-law
normalization or endpoint-to-segment density inference is used.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set
open Posterior Predictor Parameters
open scoped ENNReal RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ)

def coarseAuxiliarySegmentDeriv (k : Fin J × HullIndex J) (θ : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  eulerJacobian prior s (3*h) x+θ • coarseAuxPerturbationDeriv prior hJ s h Cstar k x

def coarseAuxiliarySegmentRemainder (k : Fin J × HullIndex J) (θ : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  4*((3*h)^2*Matrix.trace (channelCovMat prior s x)+(3*h)^2*frobeniusSq (channelCovMat prior s x)+
    ‖θ • coarseAuxPerturbation prior hJ s h Cstar k x‖^2+
    clmFrobeniusSq (θ • coarseAuxPerturbationDeriv prior hJ s h Cstar k x))

omit [DecidableEq ι] in
theorem hasFDerivAt_coarseAuxiliarySegment (hp : MemLp id 2 prior)
    (k : Fin J × HullIndex J) (θ : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (coarseAuxiliarySegment prior hJ s h Cstar k θ)
      (coarseAuxiliarySegmentDeriv prior hJ s h Cstar k θ x) x :=
  hasFDerivAt_eulerMap_add prior hp s (3*h)
    (hasFDerivAt_coarseAuxSegmentPerturbation prior hJ s h Cstar hp k θ x)

variable {H : Type*} (eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Genuine scaled Frobenius control, including theta0 and degenerate covariance. -/
theorem coarseAuxiliarySegment_derivative_small (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (a : HullIndex J) {θ : ℝ} (hθ : θ∈Icc (0:ℝ) 1) :
    Real.sqrt (clmFrobeniusSq (θ • coarseAuxPerturbationDeriv prior hJ s h Cstar (k,a) (z w)))≤1/4 ∧
    clmFrobeniusSq (θ • coarseAuxPerturbationDeriv prior hJ s h Cstar (k,a) (z w))≤1/16 := by
  have hd := coarseAuxiliaryDensity_derivative_small prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k hk a
  have hs : Real.sqrt (clmFrobeniusSq (θ • coarseAuxPerturbationDeriv prior hJ s h Cstar (k,a) (z w)))≤1/4 := by
    rw [← norm_clmComplexEuclidean,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1,
      norm_clmComplexEuclidean]
    exact (mul_le_mul_of_nonneg_left hd.1 hθ.1).trans (by linarith [hθ.2])
  have h0 : 0≤clmFrobeniusSq (θ • coarseAuxPerturbationDeriv prior hJ s h Cstar (k,a) (z w)) := frobeniusSq_nonneg _
  have he := Real.sq_sqrt h0
  have hn := Real.sqrt_nonneg (clmFrobeniusSq (θ • coarseAuxPerturbationDeriv prior hJ s h Cstar (k,a) (z w)))
  exact ⟨hs,by nlinarith⟩

/-- Starting covariance terms are unchanged; each scaled perturbation term is still at most1/16. -/
theorem coarseAuxiliarySegment_remainder_le_one (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (a : HullIndex J) {θ : ℝ} (hθ : θ∈Icc (0:ℝ) 1) :
    coarseAuxiliarySegmentRemainder prior hJ s h Cstar (k,a) θ (z w)≤1 := by
  obtain ⟨ht,hc,hv,_⟩ := coarseAuxiliaryDensity_terms prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k hk a
  have hn : ‖θ • coarseAuxPerturbation prior hJ s h Cstar (k,a) (z w)‖≤
      ‖coarseAuxPerturbation prior hJ s h Cstar (k,a) (z w)‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1]
    exact (mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)).trans_eq (one_mul _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hd := (coarseAuxiliarySegment_derivative_small prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k hk a hθ).2
  unfold coarseAuxiliarySegmentRemainder
  linarith

/-- Positivity comes from the actual perturbed-Euler Jacobian, not from nonvanishing. -/
theorem coarseAuxiliarySegment_det_pos (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (a : HullIndex J) {θ : ℝ} (hθ : θ∈Icc (0:ℝ) 1) :
    0<(coarseAuxiliarySegmentDeriv prior hJ s h Cstar (k,a) θ (z w)).det := by
  have hd := (coarseAuxiliarySegment_derivative_small prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k hk a hθ).2
  exact (outputDensity_le_perturbedEulerPoint prior s (3*h) (by linarith [p.step_pos])
    (by linarith [Real.log_two_lt_d9]) (z w)
    (θ • coarseAuxPerturbation prior hJ s h Cstar (k,a) (z w))
    (θ • coarseAuxPerturbationDeriv prior hJ s h Cstar (k,a) (z w)) (by linarith)).1

variable (hprior : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≠∞)
include hprior

/-- The exact signed allowance plus the actual quadratic remainder gives3/2 on the full segment. -/
theorem coarseAuxiliarySegment_log_density_le (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (a : HullIndex J) {θ : ℝ} (hθ : θ∈Icc (0:ℝ) 1) :
    Real.log (Channel.outputDensity prior s (z w)/
      (Channel.outputDensity prior (s+3*h) (coarseAuxiliarySegment prior hJ s h Cstar (k,a) θ (z w))*
        (coarseAuxiliarySegmentDeriv prior hJ s h Cstar (k,a) θ (z w)).det))≤3/2 := by
  have hd := (coarseAuxiliarySegment_derivative_small prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k hk a hθ).2
  have hl := log_outputDensity_div_le_perturbedEulerPoint prior s (3*h) (by linarith [p.step_pos])
    (by linarith [Real.log_two_lt_d9]) (z w)
    (θ • coarseAuxPerturbation prior hJ s h Cstar (k,a) (z w))
    (θ • coarseAuxPerturbationDeriv prior hJ s h Cstar (k,a) (z w)) (by linarith)
  rw [channelEulerPoint_eq_eulerMap_add] at hl
  have hr := coarseAuxiliarySegment_remainder_le_one prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k hk a hθ
  have hs := coarseAuxSegmentPerturbation_signedTrace_abs_le_half prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL
    (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) hm k hk a hθ
  have hab := le_abs_self (⟪z w-Channel.posteriorMean prior s (z w),
    θ • coarseAuxPerturbation prior hJ s h Cstar (k,a) (z w)⟫-
    Channel.operatorTrace (θ • coarseAuxPerturbationDeriv prior hJ s h Cstar (k,a) (z w)))
  change _≤_+coarseAuxiliarySegmentRemainder prior hJ s h Cstar (k,a) θ (z w) at hl
  exact hl.trans (by linarith)

/-- Original channel densities and genuine positive determinant, with no retained mass factor. -/
theorem coarseAuxiliarySegment_density_le (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (a : HullIndex J) {θ : ℝ} (hθ : θ∈Icc (0:ℝ) 1) :
    Channel.outputDensity prior s (z w)≤Real.exp (3/2)*
      Channel.outputDensity prior (s+3*h) (coarseAuxiliarySegment prior hJ s h Cstar (k,a) θ (z w))*
        (coarseAuxiliarySegmentDeriv prior hJ s h Cstar (k,a) θ (z w)).det := by
  have hd := coarseAuxiliarySegment_det_pos prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k hk a hθ
  have hl := coarseAuxiliarySegment_log_density_le prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hprior hm k hk a hθ
  have hs := Channel.outputDensity_pos prior s (z w)
  have ht := Channel.outputDensity_pos prior (s+3*h) (coarseAuxiliarySegment prior hJ s h Cstar (k,a) θ (z w))
  have hb := (Real.log_le_iff_le_exp (div_pos hs (mul_pos ht hd))).mp hl
  exact (div_le_iff₀ (mul_pos ht hd)).mp hb |>.trans_eq (by ring)

end SqrtDiffusion.Algorithm.Execution
