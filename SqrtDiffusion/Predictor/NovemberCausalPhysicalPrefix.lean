import SqrtDiffusion.Predictor.NovemberCausalFullHorizon
import SqrtDiffusion.Predictor.NovemberCausalBootstrap
import SqrtDiffusion.Posterior.ChannelShiftPackage

/-! The exact-flow integral and the source spatial posterior shift are
combined with the causal tape event. The remaining regularity budget is at
the exact flow, not at the numerically computed trajectory. -/

open MeasureTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Posterior
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {X : Type*} {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D s b : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
variable (hsb : s ≤ b)

def exactElapsed (z : E) (t : ℝ) : E :=
  forcingExtension hsb (exactFlow prior hD hm hsb z) (s+t)

def exactElapsedVelocity (z : E) (t : ℝ) : E :=
  Channel.posteriorMean prior (s+t) (exactElapsed prior hD hm hsb z t)

def exactCenteredVelocity (z : E) (t : ℝ) : E :=
  exactElapsedVelocity prior hD hm hsb z t -
    Real.exp t • Channel.posteriorMean prior s z

theorem exactElapsed_initial (z : E) : exactElapsed prior hD hm hsb z 0 = z := by
  simpa [exactElapsed, forcingExtension_of_mem hsb _ (show s ∈ Icc s b from ⟨le_rfl,hsb⟩)]
    using exactFlow_initial prior hD hm hsb z

theorem exactCenteredVelocity_zero (z : E) : exactCenteredVelocity prior hD hm hsb z 0 = 0 := by
  simp [exactCenteredVelocity, exactElapsedVelocity, exactElapsed_initial]

theorem exactElapsed_integral (z : E) {t : ℝ} (ht : t ∈ Icc 0 (b-s)) :
    IntervalIntegrable (exactElapsedVelocity prior hD hm hsb z) volume 0 t ∧
    (∫ u in 0..t, exactElapsedVelocity prior hD hm hsb z u) =
      exactElapsed prior hD hm hsb z t - z := by
  have hmean := continuous_posteriorMean_joint prior (memLp_prior_of_nn_moment prior hm)
  have hpt : Continuous (exactElapsed prior hD hm hsb z) :=
    (forcingExtension hsb (exactFlow prior hD hm hsb z)).continuous.comp
      (continuous_const.add continuous_id)
  have hvel : Continuous (exactElapsedVelocity prior hD hm hsb z) :=
    hmean.comp ((continuous_const.add continuous_id).prodMk hpt)
  refine ⟨hvel.intervalIntegrable _ _,?_⟩
  have hmem : s+t ∈ Icc s b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he := exactFlow_integral prior hD hm hsb z ⟨s+t,hmem⟩
  have ht' : exactElapsed prior hD hm hsb z t = exactFlow prior hD hm hsb z ⟨s+t,hmem⟩ :=
    forcingExtension_of_mem hsb _ hmem
  rw [ht', he, add_sub_cancel_left]
  unfold exactElapsedVelocity exactElapsed
  simp_rw [add_comm s]
  simpa only [zero_add] using
    (intervalIntegral.integral_comp_add_right
      (f := fun r => Channel.posteriorMean prior r (forcingExtension hsb (exactFlow prior hD hm hsb z) r))
      (a := 0) (b := t) s)

/-- Specialize the audited spatial shift transfer to the endpoint of the
segment from the exact flow to the numerical input. -/
theorem posterior_neighborhood_from_exact
    (u c K R L d : ℝ) (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hKR : K ≤ R^2) (hL : 1 ≤ L)
    (hsmall : d * R ≤ min (Real.log 2) (eulerTiltCommonRadius c))
    (hquad : d^2/c ≤ 1) (htail : K+1+Real.log (4/c) ≤ c*R^2/2)
    (y : E)
    (hMom : Integrable (fun w => Real.exp (c * channelComplexTiltStatistic prior u y w))
      (Channel.posterior prior u y))
    (hExp : (∫ w, Real.exp (c * channelComplexTiltStatistic prior u y w)
      ∂Channel.posterior prior u y) ≤ Real.exp K)
    (hCov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u y)) ≤ L)
    (x : E) (hx : ‖x-y‖ ≤ d) :
    Integrable (fun w => Real.exp ((c/6) * channelComplexTiltStatistic prior u x w))
      (Channel.posterior prior u x) ∧
    (∫ w, Real.exp ((c/6) * channelComplexTiltStatistic prior u x w)
      ∂Channel.posterior prior u x) ≤ Real.exp ((17+c)*K) ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ 3*L ∧
    ‖Channel.posteriorMean prior u x - Channel.posteriorMean prior u y‖ ≤ 3*L*‖x-y‖ := by
  have hΔ := (mul_le_mul_of_nonneg_right hx hR).trans hsmall
  have hΔq : ‖x-y‖^2/c ≤ 1 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) hc.le).trans hquad
  have hp := channel_spatial_shift_control prior u c K R L hc hK hR hKR hL
    y (x-y) hΔ hΔq htail hMom hExp hCov
  have he : y + (x-y) = x := by abel
  obtain ⟨hi,hM,hC⟩ := hp.1 1 ⟨by norm_num,le_rfl⟩
  simp only [one_smul, he] at hi hM hC
  refine ⟨hi,hM,hC,?_⟩
  simpa only [zero_smul, add_zero, one_smul, he, sub_zero, abs_one, mul_one] using
    hp.2.1 0 ⟨le_rfl,by norm_num⟩ 1 ⟨by norm_num,le_rfl⟩

set_option maxHeartbeats 1800000 in
/-- The first pre-draw displacement estimate with the actual square mesh,
actual tests, and exact flow, and with the prior posterior neighborhood
estimates obtained from moments at the exact flow. -/
theorem fullHorizon_preceding_physical_position
    {s h η c cacheCut e σ radius c₁ K R L A eps cacheBudget : ℝ}
    (hh : 0 < h) (hη : 0 ≤ η) (hc : 0 ≤ c) (hσ : 0 ≤ σ) (he : 0 ≤ e)
    (hradius : 0 ≤ radius) (hA : 0 ≤ A) (heps : 0 ≤ eps)
    (hbudget0 : 0 ≤ cacheBudget)
    (hc₁ : 0 < c₁) (hK : 1 ≤ K) (hR : 0 ≤ R) (hKR : K ≤ R^2) (hL : 1 ≤ L)
    (hsmall : radius*R ≤ min (Real.log 2) (eulerTiltCommonRadius c₁))
    (hquad : radius^2/c₁ ≤ 1) (htail : K+1+Real.log (4/c₁) ≤ c₁*R^2/2)
    {m J r : ℕ} (hmP : 0 < m) (hr : 2*r^2 ≤ m)
    (hshort : 21*(3*L)*h ≤ 1/2)
    (hbudget : 42*(elapsedTime h m J m*A+h*(e+σ+cacheBudget+eps+cacheBudget)) ≤ radius)
    (hscale : Real.exp h * cacheCut ≤ cacheBudget)
    (z cache : X → E) (learned : ℝ → E → E)
    (i : Fin (fullHorizonPaidCount m J)) (state : X × (Fin i.val → E))
    (hgood : let d := fullHorizonData (J := J) s h η c hmP hr z cache learned
      state ∈ tapePreceding (d.cacheStart prior cacheCut)
        (fun j : Fin (fullHorizonPaidCount m J) => d.bad prior e (ENNReal.ofReal (σ^2)) j.val) i)
    (hMom : ∀ t ∈ Icc 0 h,
      let y := exactElapsed prior hD hm (le_add_of_nonneg_right (a := s) hh.le) (z state.1) t
      Integrable (fun w => Real.exp (c₁*channelComplexTiltStatistic prior (s+t) y w))
        (Channel.posterior prior (s+t) y) ∧
      (∫ w, Real.exp (c₁*channelComplexTiltStatistic prior (s+t) y w)
        ∂Channel.posterior prior (s+t) y) ≤ Real.exp K ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+t) y)) ≤ L)
    (hStartup : ∀ t ∈ Ioc 0 (elapsedTime h m J m),
      ‖Real.exp t • cache state.1 -
        exactElapsedVelocity prior hD hm (le_add_of_nonneg_right (a := s) hh.le) (z state.1) t‖ ≤ A)
    (hFit : ∀ j < i.val+1, m ≤ j →
      ∃ a : Fin (r+1) → E, ∀ θ ∈ Icc (-((r : ℝ)^2)) 1,
        ‖exactCenteredVelocity prior hD hm (le_add_of_nonneg_right (a := s) hh.le) (z state.1)
          (elapsedTime h m J j + (elapsedTime h m J (j+1)-elapsedTime h m J j)*θ) -
          SqrtDiffusion.Predictor.vectorPolynomialEval a θ‖ ≤ eps) :
    let d := fullHorizonData (J := J) s h η c hmP hr z cache learned
    ‖d.pos i.val state -
      exactElapsed prior hD hm (le_add_of_nonneg_right (a := s) hh.le) (z state.1) (d.elapsed i.val)‖ ≤ radius := by
  let d := fullHorizonData (J := J) s h η c hmP hr z cache learned
  let hsb : s ≤ s+h := le_add_of_nonneg_right hh.le
  let p := z state.1
  let xref := exactElapsed prior hD hm hsb p
  let vref := exactElapsedVelocity prior hD hm hsb p
  let cref := exactCenteredVelocity prior hD hm hsb p
  let cached := Channel.posteriorMean prior s p
  let oracle := finiteNodalValue d.mesh d.time d.tilt (cache state.1) learned state.2
  have htimeN : i.val+1 ≤ (J+1)*m := by
    have hi := i.isLt
    unfold fullHorizonPaidCount at hi
    omega
  have ht : elapsedTime h m J (i.val+1) ≤ h := by
    exact ((strictMono_nat_of_lt_succ (elapsedTime_lt_succ hh hmP J)).monotone htimeN).trans_eq
      (elapsedTime_terminal h J hmP)
  obtain ⟨hcacheActual,hnodal⟩ := d.preceding_gate_nodal_bounds prior i state hσ
    (mul_nonneg (mul_nonneg hc hη) hh.le) hgood
  have hstartcache : ∀ t ∈ Icc 0 h, ‖Real.exp t • (cache state.1-cached)‖ ≤ cacheBudget := by
    intro t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul (Real.exp_le_exp.mpr ht.2) hcacheActual (norm_nonneg _) (Real.exp_nonneg _)).trans hscale
  have hnear : ∀ t ∈ Icc 0 (elapsedTime h m J (i.val+1)), ∀ x,
      ‖x-xref t‖ ≤ radius →
      ‖Channel.posteriorMean prior (s+t) x-vref t‖ ≤ (3*L)*‖x-xref t‖ := by
    intro t ht' x hx
    obtain ⟨hi,hM,hC⟩ := hMom t ⟨ht'.1,ht'.2.trans ht⟩
    exact (posterior_neighborhood_from_exact prior (s+t) c₁ K R L radius
      hc₁ hK hR hKR hL hsmall hquad htail (xref t) hi hM hC x hx).2.2.2
  have hres := causal_prefix_from_neighborhood hh hmP hr p (cache state.1) cached
    oracle xref vref cref (fun t => Channel.posteriorMean prior (s+t))
    (i.val+1) htimeN (by linarith) hA (add_nonneg he hσ) heps hbudget0 hradius hshort
    hbudget
    (fun t ht' => exactElapsed_integral prior hD hm hsb p ⟨ht'.1, by linarith [ht'.2]⟩)
    (fun t => by simp [cref, exactCenteredVelocity, cached, vref])
    (exactCenteredVelocity_zero prior hD hm hsb p)
    hstartcache hStartup hnodal hnear hFit
  exact hres.1 (i.val+1) le_rfl

end SqrtDiffusion.Predictor.NovemberCausal
