import SqrtDiffusion.Predictor.NovemberCausalFullVelocity
import SqrtDiffusion.Predictor.NovemberCausalP2Taylor
import SqrtDiffusion.Predictor.NovemberCausalExactFlowMoment
import SqrtDiffusion.Predictor.NovemberCausalPrefixGaussianGeometry

/-! Accuracy of the whole actual paid tape. -/
open MeasureTheory Set SqrtDiffusion.Posterior
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

/-- The data tolerances are chosen on the velocity scale; the position
loss is then at most one extra factor of the full horizon. -/
theorem square_paid_velocity_budget {h t₀ F tol A v D fit : ℝ}
    (hh : 0 ≤ h) (ht₀ : t₀ ≤ h) (hTol : 0 ≤ tol)
    (hA : 0 ≤ A) (hShort : 21*(3*F)*h ≤ 1/2)
    (hAδ : A ≤ tol/256) (hv : v ≤ tol/256)
    (hD : D ≤ tol/256) (hFit : fit ≤ tol/256) :
    42*(t₀*A+h*(v+D+fit+D)) ≤ h*tol ∧
      max A (21*(3*F*(h*tol)+v+D+fit+D)) ≤ tol := by
  constructor
  · have h1 := (mul_le_mul_of_nonneg_right ht₀ hA).trans
      (mul_le_mul_of_nonneg_left hAδ hh)
    have h2 : v+D+fit+D ≤ tol/64 := by linarith
    nlinarith only [h1,mul_le_mul_of_nonneg_left h2 hh,mul_nonneg hh hTol]
  · apply max_le (hAδ.trans (by linarith))
    have hs := mul_le_mul_of_nonneg_right hShort hTol
    linarith only [show (21:ℝ)*(3*F*(h*tol)) = (21*(3*F)*h)*tol by ring,
      hs,hv,hD,hFit,hTol]

section Actual
variable {ι : Type} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

/-- The startup interval uses the Cauchy bound on the first derivative of
the centered velocity, which vanishes at zero. -/
theorem norm_exactCenteredVelocity_le_startup
    (prior : Measure V) [IsProbabilityMeasure prior]
    {D s H : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hH : 0 < H) (z : V) {γ τ A F : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) (hA : 0 ≤ A)
    (p2 : ExactFlowP2 prior (s := s) hD hm hH z γ τ A F)
    (hSmooth : ContDiffOn ℝ 2 (exactCenteredDisplacement prior (s := s) hD hm hH.le z) (Icc 0 H))
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    ‖exactCenteredVelocity prior hD hm (le_add_of_nonneg_right (a := s) hH.le) z t‖ ≤
      (A/(γ*τ))*t := by
  let sh : s ≤ s+H := le_add_of_nonneg_right hH.le
  let f := exactCenteredVelocity prior hD hm sh z
  let Δ := exactCenteredDisplacement prior (s := s) hD hm hH.le z
  have heq : EqOn f (derivWithin Δ (Icc 0 H)) (Icc 0 H) :=
    fun u hu => exactCenteredVelocity_eq_derivWithin prior hD hm hH z hu
  have hf : ContDiffOn ℝ 1 f (Icc 0 H) :=
    (hSmooth.derivWithin (m := 1) (uniqueDiffOn_Icc hH) (by norm_num)).congr heq
  have hDer (u : ℝ) (hu : u ∈ Icc 0 H) : ‖derivWithin f (Icc 0 H) u‖ ≤ A/(γ*τ) := by
    have h2 := p2.derivWithin u hu 1
    rw [← iteratedDerivWithin_one,iteratedDerivWithin_congr (n := 1) heq hu,
      ← iteratedDerivWithin_succ']
    simp only [Nat.one_add, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h2
    exact h2.trans (div_le_div_of_nonneg_left hA (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith [hu.1] : τ ≤ u+τ) hγ.le))
  have hz : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,hH.le⟩
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hf.differentiableOn (by norm_num) u hu).hasDerivWithinAt)
    hDer (convex_Icc 0 H) hz ht
  rw [show f 0 = 0 from exactCenteredVelocity_zero prior hD hm sh z, sub_zero,
    sub_zero, Real.norm_of_nonneg ht.1] at H
  exact H

/-- On success of the actual complete tape, every paid datum used by the
terminal square mesh is accurate. There is no call at the terminal time. -/
theorem fullHorizon_accuracy_of_paid_tests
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
    let oracle := finiteNodalValue d.mesh s d.tilt (d.cache q.1) d.learned q.2
    let mesh := squareMesh h m J r hm hr
    let weights := squareWeights h m J r hm hr
    let cells := (J+1)*m
    let Y := glue mesh.time (causalPoint mesh weights q.1 (d.cache q.1) oracle) q.1 cells
    let Vpay := glue mesh.time (causalVelocity mesh weights q.1 (d.cache q.1) oracle) 0 cells
    let sh : s ≤ s+h := le_add_of_nonneg_right hh.le
    q.1 ∈ d.cacheStart prior cacheCut →
    (∀ i : Fin (fullHorizonPaidCount m J),
      tapeNode i q ∉ d.bad prior locCut (ENNReal.ofReal (σ^2)) i.val) →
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
  let O := finiteNodalValue d.mesh s d.tilt cached d.learned q.2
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
  have hNodal (k : ℕ) (hk0 : 0 < k) (hk : k < (J+1)*m) :
      let M := squareMesh h m J r hm hr
      let x := position M z cached O k
      ‖O k x-Channel.posteriorMean prior (s+M.time k) x‖ ≤ locCut+σ := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
    have hj : j < fullHorizonPaidCount m J := by
      unfold fullHorizonPaidCount
      omega
    exact d.nodal_error_le_of_tests_pass prior ⟨j,hj⟩ q hσ
      (mul_nonneg (mul_nonneg hc hη) hh.le) (hPaid ⟨j,hj⟩)
  have hTubeAt := exactElapsed_posterior_tube_of_p2 prior hD hmom hh z hp2 hSource hcStart hK hA hTime hTube
  have hNear (t : ℝ) (ht : t ∈ Icc 0 h) (x : V) (hx : ‖x-y t‖ ≤ radius) :
      ‖Channel.posteriorMean prior (s+t) x-v t‖ ≤ (3*F)*‖x-y t‖ := by
    obtain ⟨hi,hM,hC⟩ := hTubeAt t ht
    exact (posterior_neighborhood_from_exact prior (s+t) (forwardMomentsExp cStart) Ktube R₀ F radius
      (forwardMomentsExp_pos hcStart) hKtube hR₀ hKR hF hSmall hQuad hTail (y t) hi hM hC x hx).2.2.2
  have hFit (j : ℕ) (hj : j < (J+1)*m) (hj0 : m ≤ j) :=
    causal_cell_fit_of_exactFlowP2 prior hD hmom hh z hγ hτ hA hp2
      hm hr0 hr hj0 hj hStencil hSmooth
  exact causal_full_accuracy_from_neighborhood hh hm hr z cached v0 O y v f
    (fun t => Channel.posteriorMean prior (s+t))
    (by linarith) hStartup₀ (add_nonneg hLocCut hσ) (by positivity) hCB hRad hShort hBudget
    (fun t ht => exactElapsed_integral prior hD hmom sh z ⟨ht.1,by linarith [ht.2]⟩)
    (fun t => by change v t = Real.exp t • v0 + (v t - Real.exp t • v0); abel) (exactCenteredVelocity_zero prior hD hmom sh z)
    hCacheAt hStartup hNodal hNear hFit

end Actual
end SqrtDiffusion.Predictor.NovemberCausal
