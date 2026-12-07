import SqrtDiffusion.Algorithm.DigestionMaskedPredictorEvents
import SqrtDiffusion.Predictor.NovemberCausalPhysicalPrefix
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Position at the next actual paid query, using only previous successful
live tests and the true zero-datum prefix. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion
variable {X : Type*} {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 500000 in
/-- The first pre-draw displacement estimate with the actual square mesh,
actual tests, and exact flow, and with the prior posterior neighborhood
estimates obtained from moments at the exact flow. -/
theorem masked_fullHorizon_preceding_physical_position
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] {D : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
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
    (hStartupMargin : (1+(3*L)*h)*A ≤ e+σ)
    (z cache : X → E) (learned : ℝ → E → E)
    (i : Fin (fullHorizonPaidCount m J)) (state : X × (Fin i.val → E))
    (hgood : let d := fullHorizonData (J := J) s h η c hmP hr z cache learned
      state ∈ tapePreceding (d.cacheStart prior cacheCut)
        (fun j : Fin (fullHorizonPaidCount m J) => MaskedPredictorData.bad d prior e (ENNReal.ofReal (σ^2)) j.val) i)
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
    ‖MaskedPredictorData.pos d i.val state -
      exactElapsed prior hD hm (le_add_of_nonneg_right (a := s) hh.le) (z state.1) (d.elapsed i.val)‖ ≤ radius := by
  let d := fullHorizonData (J := J) s h η c hmP hr z cache learned
  let hsb : s ≤ s+h := le_add_of_nonneg_right hh.le
  let p := z state.1
  let xref := exactElapsed prior hD hm hsb p
  let vref := exactElapsedVelocity prior hD hm hsb p
  let cref := exactCenteredVelocity prior hD hm hsb p
  let cached := Channel.posteriorMean prior s p
  let oracle := maskedFiniteNodal d.mesh d.time d.tilt (cache state.1) learned state.2
  have htimeN : i.val+1 ≤ (J+1)*m := by
    have hi := i.isLt
    unfold fullHorizonPaidCount at hi
    omega
  have ht : elapsedTime h m J (i.val+1) ≤ h := by
    exact ((strictMono_nat_of_lt_succ (elapsedTime_lt_succ hh hmP J)).monotone htimeN).trans_eq
      (elapsedTime_terminal h J hmP)
  have hcacheActual : ‖cache state.1 - cached‖ ≤ cacheCut := hgood.1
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
  have hNearAll (t : ℝ) (ht' : t ∈ Icc 0 h) (x : E) (hx : ‖x-xref t‖ ≤ radius) :
      ‖Channel.posteriorMean prior (s+t) x-vref t‖ ≤ (3*L)*‖x-xref t‖ := by
    obtain ⟨hi,hM,hC⟩ := hMom t ht'
    exact (posterior_neighborhood_from_exact prior (s+t) c₁ K R L radius
      hc₁ hK hR hKR hL hsmall hquad htail (xref t) hi hM hC x hx).2.2.2
  have hnodal (k : ℕ) (hk0 : 0 < k) (hk : k < i.val+1) :
      let M := squareMesh h m J r hmP hr
      let x := position M p (cache state.1) oracle k
      ‖oracle k x-Channel.posteriorMean prior (s+M.time k) x‖ ≤ e+σ := by
    dsimp only
    by_cases hlive : m ≤ k
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
      have hj : j < i.val := by omega
      have hevent : tapeNode (⟨j,hj⟩ : Fin i.val) state ∉
          MaskedPredictorData.bad d prior e (ENNReal.ofReal (σ^2)) j :=
        Set.mem_iInter.mp hgood.2 ⟨j,hj⟩
      exact MaskedPredictorData.nodal_error_le_of_tests_pass d prior (⟨j,hj⟩ : Fin i.val)
        state hσ (mul_nonneg (mul_nonneg hc hη) hh.le) (show d.mesh.startup ≤ j+1 from hlive) hevent
    · let t := elapsedTime h m J k
      let τ₀ := elapsedTime h m J m
      have hmono := strictMono_nat_of_lt_succ (elapsedTime_lt_succ hh hmP J)
      have ht0 : 0 < t := by
        have hk' := hmono hk0
        rw [elapsedTime_zero] at hk'
        exact hk'
      have htτ : t ≤ τ₀ := hmono.monotone (Nat.le_of_not_ge hlive)
      have hτh : τ₀ ≤ h := (hmono.monotone (by nlinarith : m ≤ (J+1)*m)).trans_eq
        (elapsedTime_terminal h J hmP)
      have ht' : t ∈ Icc 0 h := ⟨ht0.le,htτ.trans hτh⟩
      have hI := exactElapsed_integral prior hD hm hsb p
        (show t ∈ Icc 0 (s+h-s) from ⟨ht'.1,by linarith only [ht'.2]⟩)
      have hV : IntervalIntegrable vref MeasureTheory.volume 0 t := hI.1
      have hE : IntervalIntegrable (fun u => Real.exp u • cache state.1) MeasureTheory.volume 0 t :=
        (Real.continuous_exp.smul continuous_const).intervalIntegrable _ _
      have hEquation : euler p (cache state.1) t-xref t =
          ∫ u in 0..t, Real.exp u • cache state.1-vref u := by
        rw [intervalIntegral.integral_sub hE hV,intervalIntegral.integral_smul_const,integral_exp,
          Real.exp_zero,hI.2]
        unfold euler
        abel
      have hBudget₀ : τ₀*A ≤ radius := by
        have h₁ : 0 ≤ h*(e+σ+cacheBudget+eps+cacheBudget) := by positivity
        have h₂ : 0 ≤ τ₀*A := mul_nonneg (ht0.le.trans htτ) hA
        nlinarith only [hbudget,h₁,h₂]
      have hMasked := masked_startup_local_oracle_error (cache state.1) (euler p (cache state.1))
        xref vref (fun u => Channel.posteriorMean prior (s+u) (euler p (cache state.1) u))
        ht0.le htτ hA (by positivity) hBudget₀ hEquation hStartup
        (hNearAll t ht' (euler p (cache state.1) t)) (hStartup t ⟨ht0,htτ⟩)
      have hBudget₁ : (1+(3*L)*τ₀)*A ≤ e+σ := by
        calc
          _ ≤ (1+(3*L)*h)*A := by gcongr
          _ ≤ _ := hStartupMargin
      change ‖oracle k (position d.mesh p (cache state.1) oracle k) -
        Channel.posteriorMean prior (s+t) (position d.mesh p (cache state.1) oracle k)‖ ≤ _
      have heuler := position_eq_euler_of_pos_le_startup d.mesh p (cache state.1) oracle hk0
        (show k ≤ d.mesh.startup from Nat.le_of_not_ge hlive)
      rw [heuler]
      change ‖maskedFiniteNodal d.mesh s d.tilt (cache state.1) learned state.2 k
        (euler p (cache state.1) t) - Channel.posteriorMean prior (s+t) (euler p (cache state.1) t)‖ ≤ _
      rw [maskedFiniteNodal,ite_eq_left (show k < d.mesh.startup from Nat.lt_of_not_ge hlive)]
      exact hMasked.trans hBudget₁
  have hres := causal_prefix_from_neighborhood hh hmP hr p (cache state.1) cached
    oracle xref vref cref (fun t => Channel.posteriorMean prior (s+t))
    (i.val+1) htimeN (by linarith) hA (add_nonneg he hσ) heps hbudget0 hradius hshort
    hbudget
    (fun t ht' => exactElapsed_integral prior hD hm hsb p ⟨ht'.1, by linarith [ht'.2]⟩)
    (fun t => by simp [cref, exactCenteredVelocity, cached, vref])
    (exactCenteredVelocity_zero prior hD hm hsb p)
    hstartcache hStartup hnodal hnear hFit
  exact hres.1 (i.val+1) le_rfl

end SqrtDiffusion.Algorithm.Digestion
