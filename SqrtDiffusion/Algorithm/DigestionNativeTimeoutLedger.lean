import SqrtDiffusion.Algorithm.DigestionNativeHistoryCharges
import SqrtDiffusion.Algorithm.DigestionNativeCap
import SqrtDiffusion.Algorithm.NovemberPaperSelectorExceptionLedger

/-! Native true-path cap joined to the exact history used by terminal H².
The short branch timeout is impossible, the long branch uses the literal
fixed-selector bank and the physical covariance occupation tail. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.UniformDyadicSelector SqrtDiffusion.November
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem ProgramConfig.nativeHistory_timeout_bound (c : ProgramConfig) {d N : ℕ}
    (hab : c.a < c.b) (hN : 0 < N) (J q A : ℕ) (pad : Draw J (RetainedVisitData d))
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (prior : Measure (V[d])) [IsProbabilityMeasure prior]
    {Dmom δ C eTwo exc : ℝ} (hDmom : 0 ≤ Dmom)
    (hMom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal Dmom)
    (hη : 0 < c.eta) (hη1 : c.eta ≤ 1) (hδ : 0 < δ) (hEnd : c.b ≤ -Real.log δ/2)
    (hIntr : Channel.intrinsicDimension (Fintype.card (Fin d)) δ prior.support ≤ c.ds)
    (hσ : 0 < c.sigma) (hC : 1 ≤ C) (hA : 16*C < A) (heTwo : 0 ≤ eTwo) (hExc : 0 ≤ exc)
    (hEll : c.b-c.a ≤ c.ell) (hD : c.ds ≤ c.D) (hCO : 2*48640000000000 ≤ 5*c.CO)
    (hCK : 2*(2*(A:ℝ)+3) ≤ c.CK)
    (hCoarse : c.hc N J ≤ c.b-c.a)
    (hTwo : TwoTimePersistence (analyticPanelBase prior hab.le)
      (visitCovariance prior hDmom hMom hη.le hab.le) c.a c.b (c.hf N) (c.hc N J) c.sigma C eTwo)
    (B : Site N → ℝ≥0∞)
    (hLocal : ∀ s : Site N, s.val < N →
      ((Channel.outputLaw prior (uniformClock c.a c.b s)).prod (probeLaw (ι := Fin d) q))
        (fixedBankBad (J := J) prior c.a c.b c.precision c.sigma (Function.uncurry (Oracle.normalizedField score)) s) ≤ B s)
    (hSum : (∑ s : Site N, if s.val < N then B s else 0) ≤ ENNReal.ofReal exc) :
    let B₀ := c.nativeSelector (N := N) (J := J) (q := q) score
    let R := c.nativeRecorder (N := N) (J := J) score
    let S := seededReadout (probeLaw (ι := Fin d) q) B₀ (c.nativeSelector_measurable hab hN score hs)
    let P := seededReadout (nativeNodalLaw d) R (c.nativeRecorder_measurable score hs)
    let m := c.cap N J
    let X := analyticPanelGridLaw prior hDmom hMom hη.le hab.le N
    let exactRows := pairRows (J := J) (analyticPanelGridKernel prior (a := c.a) (b := c.b)
      hDmom hMom hη.le N)
    let exactHistory := exactLaw S P pad exactRows (initialMarginal X) m
    exactHistory.real {w | (stateAt m w).1 ≠ terminal N} ≤
      exc+((N*(J+1):ℕ):ℝ)*(2*eTwo)+Real.exp (-(4*(c.b-c.a))) := by
  intro B₀ R S P m X exactRows exactHistory
  let τ := Measure.infinitePi (fun _ : ℕ => (probeLaw (ι := Fin d) q).prod (nativeNodalLaw d))
  let dr := c.draw (N := N) (J := J) (q := q) score
  have hEq := (c.nativeHistoryCharges_eq_sharedTape hab hN score hs J q pad prior hDmom hη.le
    hMom (fun _ _ => univ) (fun _ _ => MeasurableSet.univ)).2
  change exactHistory.real {w | (stateAt m w).1 ≠ terminal N} =
    (X.prod τ).real {v | siteRun dr pad v m ≠ terminal N} at hEq
  rw [hEq]
  by_cases hLong : 1 ≤ c.b-c.a ∧ 8*(c.b-c.a)^2 ≤ c.ds
  · have hMeas := c.draw_measurable (J := J) (q := q) hab hN score hs
    let bad := fixedBankBad (N := N) (J := J) (q := q) prior c.a c.b c.precision c.sigma
      (Function.uncurry (Oracle.normalizedField score))
    have hExcB := analyticPanel_selector_exception_real_le_history prior hDmom hMom hη.le
      hab.le hN (nativeNodalLaw d) dr pad hMeas bad
      (measurableSet_fixedBankBad prior c.a c.b c.precision c.sigma
        (Function.uncurry (Oracle.normalizedField score)) (Oracle.measurable_normalizedField hs)) B (fun _ => 0)
      hLocal (by simpa only [add_zero] using hSum) hExc
    have H := analyticPanel_fixed_longCap_timeout (N := N) (J := J) (q := q) (A := A) (prec := c.precision) prior
      hDmom hMom hη hη1 hab hδ hEnd hIntr hN hσ hC hA heTwo hLong.1 hLong.2 hEll hD
      hCO hCK (Function.uncurry (Oracle.normalizedField score)) (Oracle.measurable_normalizedField hs)
      (nativeNodalLaw d) R (c.nativeRecorder_measurable score hs) pad hCoarse hTwo
    change (X.prod τ).real {v | siteRun dr pad v (min m N) ≠ terminal N} ≤
      (X.prod τ).real (anyRawSelectorFail dr pad N (fun s => (Prod.map id Prod.fst) ⁻¹' bad s))+
        ((N*(J+1):ℕ):ℝ)*(2*eTwo)+Real.exp (-(4*(c.b-c.a))) at H
    have hClipEvents :
        {v | siteRun dr pad v m ≠ terminal N} =
        {v | siteRun dr pad v (min m N) ≠ terminal N} := by
      by_cases hm₀ : m ≤ N
      · rw [min_eq_left hm₀]
      · have hm₁ : N ≤ m := Nat.le_of_not_ge hm₀
        ext v
        simp only [Set.mem_ofPred_eq,min_eq_right hm₁,siteRun_terminal dr pad v hm₁,
          siteRun_terminal dr pad v (le_rfl : N ≤ N)]
    rw [hClipEvents]
    linarith only [H,hExcB]
  · have hm : m = N :=
      visitCap_fine c.CK c.CO (c.b-c.a) (c.hc N J) c.ell c.D c.sigma c.ds J N hLong
    have hEmpty : {v | siteRun dr pad v m ≠ terminal N} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq,hm,siteRun_terminal dr pad _ (le_rfl : N ≤ N),
        ne_self_iff_false,Set.mem_empty_iff_false]
    rw [hEmpty,measureReal_empty]
    positivity

theorem Parameters.occupation_timeout_budget (p : Parameters) {d : ℕ} (hd : 1 ≤ d)
    (hε : 0 < p.epsilon) (hδ : 0 < p.delta) (hδ1 : p.delta ≤ 1) :
    Real.exp (-(4*((p.config d).b-(p.config d).a))) ≤ p.epsilon^4/16 := by
  let M := 4*(d:ℝ)/p.epsilon^2
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hM : 0 < M := by unfold M; positivity
  have hExp : Real.exp (-(4*((p.config d).b-(p.config d).a))) = (p.delta/M)^2 := by
    change Real.exp (-(4*(-Real.log p.delta/2-(-Real.log M/2)))) = _
    rw [show -(4*(-Real.log p.delta/2-(-Real.log M/2))) =
      (Real.log p.delta-Real.log M)+(Real.log p.delta-Real.log M) by ring,
      Real.exp_add, Real.exp_sub, Real.exp_log hδ, Real.exp_log hM, pow_two]
  have hRatio : p.delta/M ≤ p.epsilon^2/4 := by
    have hDen : 0 < 4*(d:ℝ) := by positivity
    calc
      _ = (p.delta*p.epsilon^2)/(4*(d:ℝ)) := by unfold M; rw [div_div_eq_mul_div]
      _ ≤ _ := (div_le_iff₀ hDen).2 (by
        have h := mul_le_mul_of_nonneg_right (hδ1.trans hD) (sq_nonneg p.epsilon)
        nlinarith only [h])
  rw [hExp]
  refine (pow_le_pow_left₀ (div_nonneg hδ.le hM.le) hRatio 2).trans_eq ?_
  ring

end SqrtDiffusion.Algorithm.Digestion
