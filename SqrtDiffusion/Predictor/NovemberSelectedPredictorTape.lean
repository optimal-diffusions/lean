import SqrtDiffusion.Predictor.NovemberCausalP2Prefix

/-! The actual chronological predictor tape: combine the carried analytic
P1/P2 start certificate with the conditional Gaussian error estimates.
All restrictions precede the current draw, and each MSE is evaluated at
the actual shifted time of that paid call. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Posterior
open SqrtDiffusion.Oracle SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 2400000 in
/-- On retained starts the literal paid predictor has one cache term and
one localization, Gaussian comparison and learned MSE term per paid
interior node. No per-query stochastic hypothesis is supplied. -/
theorem learnedTapeBad_measure_le_of_retained_p2
    (prior : Measure E) [IsProbabilityMeasure prior] (learned : ℝ × E → E)
    (hLearned : Measurable learned)
    {D s h η c : ℝ} (hD : 0 ≤ D)
    (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hh : 0 < h) (hη : 0 ≤ η) (hc : 0 ≤ c) (hTilt : 0 < c*η*h)
    {m J r : ℕ} (hm : 0 < m) (hr0 : 0 < r) (hr : 2*r^2 ≤ m)
    {γ τ A F cStart K FStart W Ktube R₀ radius cacheCut cacheBudget σ p Lq cq T R Kloc B κ : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hA : 0 ≤ A) (hcStart : 0 < cStart) (hK : 0 ≤ K)
    (hKtube : 1 ≤ Ktube) (hR₀ : 0 ≤ R₀) (hKR : Ktube ≤ R₀^2) (hF : 1 ≤ F)
    (hRad : 0 ≤ radius) (hCB : 0 ≤ cacheBudget) (hσ : 0 ≤ σ)
    (hTime : h ≤ forwardMomentsTauStar cStart)
    (hTube : forwardMomentsConst cStart*(K+(h*A)^2) ≤ Ktube)
    (hSmall : radius*R₀ ≤ min (Real.log 2) (eulerTiltCommonRadius (forwardMomentsExp cStart)))
    (hQuad : radius^2/(forwardMomentsExp cStart) ≤ 1)
    (hTail : Ktube+1+Real.log (4/(forwardMomentsExp cStart)) ≤ (forwardMomentsExp cStart)*R₀^2/2)
    (hShort : 21*(3*F)*h ≤ 1/2)
    (hBudget : 42*(elapsedTime h m J m*(A+cacheBudget)+
      h*(κ*B+σ+cacheBudget+A*(1/2:ℝ)^r+cacheBudget)) ≤ radius)
    (hCache : Real.exp h*cacheCut ≤ cacheBudget)
    (hStencil : 8*(r:ℝ)^2 ≤ γ*(m:ℝ))
    (hShift : 2*(radius^2/(c*η*h))+2*(c*η*h)*(cacheBudget+A)^2 ≤ cq/Lq)
    (hTrace : c*η*h*(Ktube/(forwardMomentsExp cStart)) ≤ T)
    (hAnchor : cacheBudget+A+3*F*radius ≤ R)
    (hKLoc : (17+forwardMomentsExp cStart)*Ktube ≤ Kloc)
    (hLoc : 32*(1+1/(forwardMomentsExp cStart/6))*Real.sqrt (c*η*h*p)*
      (3*F+Real.exp (-(forwardMomentsExp cStart/6)*R^2/8)) ≤ B)
    (hCache0 : 0 < cacheCut) (hσ₀ : 0 < σ)
    (hp : 2 ≤ p) (hKloc₀ : 1 ≤ Kloc) (hR : 0 ≤ R)
    (hSmallLoc : c*η*h*p*R^2 ≤ 1/4)
    (hCutLoc : 8*Kloc/(forwardMomentsExp cStart/6) ≤ R^2)
    (hκ : 1 < κ) (hLq : 0 < Lq) (hcq : 0 < cq) (hT : 0 ≤ T)
    (retained : Set E) (hMeas : MeasurableSet retained)
    (hRet : ∀ z ∈ retained,
      PicardStartingCaps prior s z cStart K FStart W ∧
      ExactFlowP2 prior (s := s) hD hmom hh z γ τ A F ∧
      ContDiffOn ℝ ((r+2:ℕ):WithTop ℕ∞)
        (exactCenteredDisplacement prior (s := s) hD hmom hh.le z) (Icc 0 h)) :
    let M := (Channel.outputLaw prior s).restrict retained
    let d := learnedTapeData (J := J) s h η c hm hr learned
    let N := fullHorizonPaidCount m J
    (M.prod (predictorTapeLaw m J))
      (d.badRun prior cacheCut (κ*B) (ENNReal.ofReal (σ^2)) N) ≤
      ((∫⁻ z, learnedErrorSq prior learned s z ∂Channel.outputLaw prior s) /
        ENNReal.ofReal (cacheCut^2)) +
      ∑ i : Fin N, (ENNReal.ofReal κ ^ (-p) + ENNReal.ofReal (Real.exp (-Lq/(2*cq))) +
        ENNReal.ofReal (Real.exp (1+cq/(2*Lq)+T/2)) *
          ((∫⁻ z, learnedErrorSq prior learned (d.queriedLevel i.val) z
            ∂Channel.outputLaw prior (d.queriedLevel i.val))/ENNReal.ofReal (σ^2))) := by
  dsimp only
  let M := (Channel.outputLaw prior s).restrict retained
  let d := learnedTapeData (J := J) s h η c hm hr learned
  let N := fullHorizonPaidCount m J
  let scoreCut := ENNReal.ofReal (σ^2)
  have hc₁ : 0 < forwardMomentsExp cStart/6 := by
    have := forwardMomentsExp_pos hcStart
    positivity
  have hLocCut : 0 ≤ κ*B := by
    have hB : 0 ≤ B := le_trans (by positivity) hLoc
    exact mul_nonneg (by linarith) hB
  have hcacheMeas : Measurable d.cache := hLearned.comp (measurable_const.prodMk measurable_id)
  have hq (u : ℝ) : Measurable (d.learned u) :=
    hLearned.comp (measurable_const.prodMk measurable_id)
  let pre (i : Fin N) := tapePreceding (d.cacheStart prior cacheCut)
    (fun j : Fin N => d.bad prior (κ*B) scoreCut j.val) i
  have hPreMeas (i : Fin N) : MeasurableSet (pre i) :=
    measurableSet_tapePreceding M (stdGaussian E)
      (d.measurableSet_cacheStart prior measurable_id hcacheMeas cacheCut)
      (fun j => d.measurableSet_bad prior measurable_id hcacheMeas hq (κ*B) scoreCut j.val) i
  have hBoth (i : Fin N) :
      ∀ᵐ q ∂d.prefixLaw prior M cacheCut (κ*B) scoreCut i, q ∈ pre i ∧ q.1 ∈ retained := by
    have hInside : ∀ᵐ q ∂M.prod (Measure.pi fun _ : Fin i.val => stdGaussian E),
        q.1 ∈ retained :=
      (Measure.ae_prod_iff_ae_ae (hMeas.preimage measurable_fst)).mpr
        ((ae_restrict_mem hMeas).mono fun _ hx => Filter.Eventually.of_forall fun _ => hx)
    exact (ae_restrict_mem (hPreMeas i)).and (ae_mono Measure.restrict_le_self hInside)
  have hGeom (i : Fin N) := (hBoth i).mono (fun q hq' => by
    obtain ⟨hSrc,hP2,hSmooth⟩ := hRet q.1 hq'.2
    exact fullHorizon_prefix_query_geometry_of_p2 prior learned hD hmom hh hη hc hTilt hm hr0 hr
      hγ hτ hA hcStart hK hKtube hR₀ hKR hF hRad hCB hσ hLocCut
      hTime hTube hSmall hQuad hTail hShort hBudget hCache hStencil hShift hTrace hAnchor
      hKLoc hLoc i q hq'.1 hSrc hP2 hSmooth)
  exact learnedTapeBad_measure_le_actual_MSE prior learned hLearned hD hmom hh hm hr
    retained cacheCut p (forwardMomentsExp cStart/6) Kloc R κ B Lq cq T hCache0
    hTilt hp hc₁ hKloc₀ hR hSmallLoc hCutLoc hκ hLq hcq hT scoreCut
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hσ₀)).ne' ENNReal.ofReal_ne_top
    (fun i => (hGeom i).mono fun _ h => h.1)
    (fun i => (hGeom i).mono fun _ h => h.2.1)
    (fun i => (hGeom i).mono fun _ h => h.2.2)

/-- Collapse the exact shifted-time sum only after all queried clocks
have been shown to lie in the range of the uniform oracle MSE. -/
theorem finite_cache_and_paid_MSE_budget
    {N : ℕ} (cacheMSE : ℝ≥0∞) (nodeMSE : Fin N → ℝ≥0∞)
    (errSq invCut factor ξLoc ξShift : ℝ≥0∞)
    (hCache : cacheMSE ≤ errSq) (hNode : ∀ i, nodeMSE i ≤ errSq) :
    cacheMSE*invCut + ∑ i : Fin N, (ξLoc+ξShift+factor*(nodeMSE i*invCut)) ≤
      ((1+(N:ℝ≥0∞)*factor)*invCut)*errSq+(N:ℝ≥0∞)*(ξLoc+ξShift) := by
  calc
    _ ≤ errSq*invCut + ∑ _ : Fin N, (ξLoc+ξShift+factor*(errSq*invCut)) :=
      add_le_add (mul_le_mul' hCache le_rfl) (Finset.sum_le_sum fun i _ =>
        add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' (hNode i) le_rfl)))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [mul_add,add_mul,one_mul]
      ring

end SqrtDiffusion.Predictor.NovemberCausal
