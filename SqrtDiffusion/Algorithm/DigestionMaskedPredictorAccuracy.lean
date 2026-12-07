import SqrtDiffusion.Algorithm.DigestionMaskedPredictorEvents
import SqrtDiffusion.Predictor.NovemberCausalPaidAccuracy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! All-horizon deterministic analytic-theorem adapter for the actual
zero-datum startup and live-success tests. -/
open MeasureTheory Set SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Algorithm.Digestion

variable {ι : Type} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

/-- On success of the actual complete tape, every paid datum used by the
terminal square mesh is accurate. There is no call at the terminal time. -/
theorem actual_masked_fullHorizon_accuracy
    (prior : Measure V) [IsProbabilityMeasure prior] (learned : ℝ × V → V)
    {D s h η c : ℝ} (hD : 0 ≤ D)
    (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hh : 0 < h) (hη : 0 ≤ η) (hc : 0 ≤ c)
    {m J r : ℕ} (hm : 0 < m) (hr0 : 0 < r) (hr : 2*r^2 ≤ m)
    {γ τ A F cStart K FStart W Ktube R₀ radius cacheCut cacheBudget σ locCut startup : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hA : 0 ≤ A) (hcStart : 0 < cStart) (hK : 0 ≤ K)
    (hKtube : 1 ≤ Ktube) (hR₀ : 0 ≤ R₀) (hKR : Ktube ≤ R₀^2) (hF : 1 ≤ F)
    (hRad : 0 ≤ radius) (hCB : 0 ≤ cacheBudget) (hσ : 0 ≤ σ) (hLocCut : 0 ≤ locCut)
    (hStartup₀ : 0 ≤ startup)
    (hStartup' : (1+3*F*h)*startup ≤ locCut+σ)
    (hTime : h ≤ forwardMomentsTauStar cStart)
    (hTube : forwardMomentsConst cStart*(K+(h*A)^2) ≤ Ktube)
    (hSmall : radius*R₀ ≤ min (Real.log 2) (eulerTiltCommonRadius (forwardMomentsExp cStart)))
    (hQuad : radius^2/(forwardMomentsExp cStart) ≤ 1)
    (hTail : Ktube+1+Real.log (4/(forwardMomentsExp cStart)) ≤ (forwardMomentsExp cStart)*R₀^2/2)
    (hShort : 21*(3*F)*h ≤ 1/2)
    (hBudget : 42*(elapsedTime h m J m*startup+
      h*(locCut+σ+cacheBudget+A*(1/2:ℝ)^r+cacheBudget)) ≤ radius)
    (hCache : Real.exp h*cacheCut ≤ cacheBudget)
    (hStencil : 8*(r:ℝ)^2 ≤ γ*(m:ℝ))
    (q : V × (Fin (fullHorizonPaidCount m J) → V))
    (hSource : PicardStartingCaps prior s q.1 cStart K FStart W)
    (hp2 : ExactFlowP2 prior (s := s) hD hmom hh q.1 γ τ A F)
    (hSmooth : ContDiffOn ℝ ((r+2:ℕ):WithTop ℕ∞)
      (exactCenteredDisplacement prior (s := s) hD hmom hh.le q.1) (Icc 0 h))
    (hStart : (A/(γ*τ))*elapsedTime h m J m+cacheBudget ≤ startup) :
    let d := fullHorizonData (J := J) s h η c hm hr id (fun z => learned (s,z)) (fun t z => learned (t,z))
    let oracle := maskedFiniteNodal d.mesh s d.tilt (d.cache q.1) d.learned q.2
    let mesh := squareMesh h m J r hm hr
    let weights := squareWeights h m J r hm hr
    let cells := (J+1)*m
    let Y := glue mesh.time (causalPoint mesh weights q.1 (d.cache q.1) oracle) q.1 cells
    let Vpay := glue mesh.time (causalVelocity mesh weights q.1 (d.cache q.1) oracle) 0 cells
    let sh : s ≤ s+h := le_add_of_nonneg_right hh.le
    q.1 ∈ d.cacheStart prior cacheCut →
    (∀ i : Fin (fullHorizonPaidCount m J),
      m ≤ i.val+1 → tapeNode i q ∉
        MaskedPredictorData.bad d prior locCut (ENNReal.ofReal (σ^2)) i.val) →
    (∀ t ∈ Icc 0 h, ‖Y t-exactElapsed prior hD hmom sh q.1 t‖ ≤ radius) ∧
    (∀ t ∈ Ioc 0 h, ‖Vpay t-exactElapsedVelocity prior hD hmom sh q.1 t‖ ≤
      max startup (21*(3*F*radius+(locCut+σ)+cacheBudget+A*(1/2:ℝ)^r+cacheBudget))) := by
  dsimp only
  intro hCached hPaid
  let d := fullHorizonData (J := J) s h η c hm hr id (fun z => learned (s,z)) (fun t z => learned (t,z))
  let sh : s ≤ s+h := le_add_of_nonneg_right hh.le
  let z := q.1
  let cached := d.cache z
  let v0 := Channel.posteriorMean prior s z
  let y := exactElapsed prior hD hmom sh z
  let v := exactElapsedVelocity prior hD hmom sh z
  let f := exactCenteredVelocity prior hD hmom sh z
  let O := maskedFiniteNodal d.mesh s d.tilt cached d.learned q.2
  have hMiss : ‖cached-v0‖ ≤ cacheCut := hCached
  have hCacheAt (u : ℝ) (hu : u ∈ Icc 0 h) : ‖Real.exp u • (cached-v0)‖ ≤ cacheBudget := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul (Real.exp_le_exp.mpr hu.2) hMiss (norm_nonneg _) (Real.exp_nonneg _)).trans hCache
  have hStartTime : elapsedTime h m J m ≤ h := by
    have hstep := strictMono_nat_of_lt_succ (elapsedTime_lt_succ hh hm J)
    have hm' : m ≤ (J+1)*m := by nlinarith
    exact (hstep.monotone hm').trans_eq (elapsedTime_terminal h J hm)
  have hStartup (u : ℝ) (hu : u ∈ Ioc 0 (elapsedTime h m J m)) :
      ‖Real.exp u • cached-v u‖ ≤ startup := by
    have hU : u ∈ Icc 0 h := ⟨hu.1.le,hu.2.trans hStartTime⟩
    have hi := norm_anchor_sub_exact_mean_le u cached v0 (v u) (hCacheAt u hU)
      (show ‖v u-Real.exp u • v0‖ ≤ ‖f u‖ from le_rfl)
    have hSmooth₂ : ContDiffOn ℝ 2
        (exactCenteredDisplacement prior (s := s) hD hmom hh.le z) (Icc 0 h) :=
      hSmooth.of_le (by exact_mod_cast (show 2 ≤ r+2 by omega))
    have hv := norm_exactCenteredVelocity_le_startup prior hD hmom hh z hγ hτ hA hp2 hSmooth₂ hU
    have hb : ‖f u‖ ≤ (A/(γ*τ))*elapsedTime h m J m :=
      hv.trans (mul_le_mul_of_nonneg_left hu.2 (by positivity))
    exact hi.trans (by linarith only [hb,hStart])
  have hTubeAt := exactElapsed_posterior_tube_of_p2 prior hD hmom hh z hp2 hSource hcStart hK hA hTime hTube
  have hNear (t : ℝ) (ht : t ∈ Icc 0 h) (x : V) (hx : ‖x-y t‖ ≤ radius) :
      ‖Channel.posteriorMean prior (s+t) x-v t‖ ≤ (3*F)*‖x-y t‖ := by
    obtain ⟨hi,hM,hC⟩ := hTubeAt t ht
    exact (posterior_neighborhood_from_exact prior (s+t) (forwardMomentsExp cStart) Ktube R₀ F radius
      (forwardMomentsExp_pos hcStart) hKtube hR₀ hKR hF hSmall hQuad hTail (y t) hi hM hC x hx).2.2.2
  have hNodal (k : ℕ) (hk0 : 0 < k) (hk : k < (J+1)*m) :
      let M := squareMesh h m J r hm hr
      let x := position M z cached O k
      ‖O k x-Channel.posteriorMean prior (s+M.time k) x‖ ≤ locCut+σ := by
    by_cases hlive : m ≤ k
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
      have hj : j < fullHorizonPaidCount m J := by
        unfold fullHorizonPaidCount
        omega
      exact MaskedPredictorData.nodal_error_le_of_tests_pass d prior ⟨j,hj⟩ q hσ
        (mul_nonneg (mul_nonneg hc hη) hh.le) hlive (hPaid ⟨j,hj⟩ hlive)
    · let t := elapsedTime h m J k
      let τ₀ := elapsedTime h m J m
      have hmono := strictMono_nat_of_lt_succ (elapsedTime_lt_succ hh hm J)
      have ht0 : 0 < t := by
        have hk' := hmono hk0
        rw [elapsedTime_zero] at hk'
        exact hk'
      have htτ : t ≤ τ₀ := hmono.monotone (Nat.le_of_not_ge hlive)
      have ht : t ∈ Icc 0 h := ⟨ht0.le,htτ.trans hStartTime⟩
      have hI := exactElapsed_integral prior hD hmom sh z
        (show t ∈ Icc 0 (s+h-s) from ⟨ht.1,by linarith only [ht.2]⟩)
      have hV : IntervalIntegrable v MeasureTheory.volume 0 t := hI.1
      have hE : IntervalIntegrable (fun u => Real.exp u • cached) MeasureTheory.volume 0 t :=
        (Real.continuous_exp.smul continuous_const).intervalIntegrable _ _
      have hEquation : euler z cached t-y t =
          ∫ u in 0..t, Real.exp u • cached-v u := by
        rw [intervalIntegral.integral_sub hE hV,intervalIntegral.integral_smul_const,integral_exp,
          Real.exp_zero,hI.2]
        unfold euler
        abel
      have hBudget₀ : τ₀*startup ≤ radius := by
        have h₁ : 0 ≤ h*(locCut+σ+cacheBudget+A*(1/2:ℝ)^r+cacheBudget) := by positivity
        have h₂ : 0 ≤ τ₀*startup := mul_nonneg (ht0.le.trans htτ) hStartup₀
        nlinarith only [hBudget,h₁,h₂]
      have hMasked := masked_startup_local_oracle_error cached (euler z cached) y v
        (fun u => Channel.posteriorMean prior (s+u) (euler z cached u))
        ht0.le htτ hStartup₀ (by positivity) hBudget₀ hEquation hStartup
        (hNear t ht (euler z cached t)) (hStartup t ⟨ht0,htτ⟩)
      have hBudget₁ : (1+(3*F)*τ₀)*startup ≤ locCut+σ := by
        calc
          _ ≤ (1+(3*F)*h)*startup := by
            gcongr
          _ ≤ _ := hStartup'
      change ‖O k (position d.mesh z cached O k) -
        Channel.posteriorMean prior (s+t) (position d.mesh z cached O k)‖ ≤ _
      have heuler := position_eq_euler_of_pos_le_startup d.mesh z cached O hk0
        (show k ≤ d.mesh.startup from Nat.le_of_not_ge hlive)
      rw [heuler]
      change ‖maskedFiniteNodal d.mesh s d.tilt cached d.learned q.2 k
        (euler z cached t) - Channel.posteriorMean prior (s+t) (euler z cached t)‖ ≤ _
      rw [maskedFiniteNodal,ite_eq_left (show k < d.mesh.startup from Nat.lt_of_not_ge hlive)]
      exact hMasked.trans hBudget₁
  have hFit (j : ℕ) (hj : j < (J+1)*m) (hj0 : m ≤ j) :=
    causal_cell_fit_of_exactFlowP2 prior hD hmom hh z hγ hτ hA hp2
      hm hr0 hr hj0 hj hStencil hSmooth
  exact causal_full_accuracy_from_neighborhood hh hm hr z cached v0 O y v f
    (fun t => Channel.posteriorMean prior (s+t))
    (by linarith) hStartup₀ (add_nonneg hLocCut hσ) (by positivity) hCB hRad hShort hBudget
    (fun t ht => exactElapsed_integral prior hD hmom sh z ⟨ht.1,by linarith [ht.2]⟩)
    (fun t => by change v t = Real.exp t • v0 + (v t - Real.exp t • v0); abel) (exactCenteredVelocity_zero prior hD hmom sh z)
    hCacheAt hStartup hNodal hNear hFit

end SqrtDiffusion.Algorithm.Digestion
