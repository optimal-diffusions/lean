import SqrtDiffusion.Algorithm.DigestionFixedSelectorSourceGate
import SqrtDiffusion.Algorithm.DigestionFixedSelectorProbability
import SqrtDiffusion.Algorithm.DigestionFixedBankScoreBudget
import SqrtDiffusion.Algorithm.NovemberGridExpectedBad
/-! Concrete bad-count ledger for the actual Gaussian selector and Picard
regularity gate. The only unsupplied probability input is the bona fide
retained predictor-output failure on each nominal candidate product.
No local proportional score-error premise is used for the selector. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath

local instance (N J i j : ℕ) : Decidable (Allowed N J i j) := by
  unfold Allowed
  infer_instance

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

variable [DecidableEq ι]

set_option maxHeartbeats 1100000 in
/-- At the exact Hellinger history, the source contribution is already
discharged for the true selector and P1/Frobenius gate. The retained mass
and its measurability are discharged by the paper schedule. The final
hypothesis is precisely the learned predictor accuracy on the retained
nominal start × fresh seed law, not a pointwise selected-row accuracy. -/
theorem analyticPanel_fixed_exactLaw_badCount_le_source_picard_predictor
    {N J q : ℕ} {V A : Type} [MeasurableSpace V] [MeasurableSpace A] (hq : 0 < q)
    (prior : Measure E) [IsProbabilityMeasure prior]
    {C₀ eta a b δ tail κ D k rate L c bOrd floor prec σh : ℝ} (hC : 0 ≤ C₀)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal C₀)
    (heta : 0 ≤ eta) (hab : a < b) (hN : 0 < N)
    (hδ : 0 < δ) (hb : b ≤ -Real.log δ/2) (hPrec : 0 < prec) (hσh : 0 < σh)
    (hκ : 1 ≤ κ) (hD : 1 ≤ D) (hk : 2 ≤ k) (hrate : 0 ≤ rate)
    (hbOrd : 0 < bOrd) (hkD : k ≤ bOrd*D) (hFloor₀ : 0 ≤ floor)
    (hL : 0 < L) (hc : 0 < c)
    (hΘ : 16*Channel.intrinsicDimension (Fintype.card ι) δ prior.support+tail ≤ κ*D)
    {f γ L₀ conf amp bLog Csp kbar : ℝ} (KPic : ℕ)
    (Psch : SelectedMargins.PaperSchedule f (160*κ) (1/32) (32*κ) amp bLog Csp)
    (hf : 1 ≤ f) (hγ : 0 < γ) (hγₛ : γ ≤ 1/16) (ha : 0 ≤ amp) (haf : amp ≤ 1/360)
    (hconf : 1 ≤ conf) (hL₀ : 1 ≤ L₀)
    (hlog : Real.log (2+D) ≤ bLog*(Csp*(conf*L₀)))
    (hbar : 0 ≤ kbar) (hKconf : 32*κ ≤ kbar*conf)
    (hsp : 2*((5/4)*SelectedMargins.meshCoeff (1/32)*kbar+22) ≤ Csp)
    (hF0 : 32*(κ*D) ≤ f*(4*σh/((b-a)/(N:ℝ))))
    (hStep : (conf*L₀)*(4*σh) = Psch.step)
    (hLevels : ∀ (s : Site N) (j : Level J), Allowed N J s.val j.val →
      let h := step ((b-a)/(N:ℝ)) j.val
      let lev := 4*σh/h
      1 ≤ lev ∧ lev ≤ 2*D ∧ (conf*L₀)*h*Real.sqrt D ≤ Psch.step)
    (hProbe : ∀ (s : Site N) (hs : s.val < N),
      let H := step ((b-a)/(N:ℝ)) (capacity J s.val hs)
      let u := prec
      let TOL := σh/(8*H)
      let r := Real.sqrt u*(TOL/3)
      let CBank := (Real.log 5+1)/(Real.log 2/4)
      let CRadius := conditioningRadiusCoefficient (1/32) κ rate*(1+floor)*(1+bOrd)
      u ≤ 1 ∧ Real.exp (-floor*k) ≤ u ∧
      u*k*D ≤ min (1/(32*conditioningRadiusCoefficient (1/32) κ rate*(1+floor)*(1+bOrd)))
        ((1/32)/(8*bOrd)) ∧ u*k*D ≤ (1/8:ℝ)^2/(72^2*2*CBank*CRadius) ∧
      r^2 ≤ D ∧ Real.exp (-rate*k)*Real.sqrt (2*k*CBank) ≤ TOL/3 ∧ u*r^2*L ≤ c)
    (oracle : ℝ × E → E) (hOracle : Measurable oracle)
    (ν : Measure V) [IsProbabilityMeasure ν]
    (predict : (State N E × Level J) × V → A) (hPredict : Measurable predict)
    (pad : Draw J A) (n : ℕ)
    (PredGood : Site N → Level J → Set (E × A)) (hPredGood : ∀ s j, MeasurableSet (PredGood s j))
    (BPred : Site N → Level J → ℝ≥0∞) :
    let ℓ := Csp*(conf*L₀)
    let p := Psch.amp*ℓ
    let Rt := candidateRetainedSet (N := N) (J := J) prior a b D κ f σh γ p ℓ KPic
    let PG := fun s j => if Allowed N J s.val j.val then PredGood s j else univ
    let Good := retainedPredictorGood Rt PG
    (∀ (s : Site N) (j : Level J), Allowed N J s.val j.val →
      (((Channel.outputLaw prior (uniformClock a b s)).restrict (Rt s j)).prod ν)
        (predictorBad predict PredGood s j) ≤ BPred s j) →
    let hfine := (b-a)/(N:ℝ)
    let S := fixedSelector (N := N) (J := J) (q := q) (uniformClock a b) hfine prec σh oracle
    let hS := measurable_fixedSelector (N := N) (J := J) (q := q) (uniformClock a b)
      (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)) prec σh oracle hOracle
    let P := analyticPanelGridLaw prior hC hm heta hab.le N
    let K := analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N
    (∫⁻ h, ∑ i : Fin n, badVisitFlag i (rowGood Good i) (recordedAugmentation i n i.isLt h)
      ∂exactLaw (seededReadout (probeLaw q) S hS) (seededReadout ν predict hPredict) pad
        (pairRows K) (initialMarginal P) n) ≤
      ∑ s : Site N, if s.val < N then
        (ENNReal.ofReal (Real.exp (-tail))+
          gaussianSiteSourceBudget J q prior oracle a b (siteCoefficient (J := J) hfine prec s)
            σh D κ tail k L c s)+
        ∑ j : Level J, if Allowed N J s.val j.val then
          ((KPic+1:ℕ):ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (Real.exp (-ℓ/2))+BPred s j
          else 0
      else 0 := by
  dsimp only
  intro hMSEPred
  let hfine := (b-a)/(N:ℝ)
  let S := fixedSelector (N := N) (J := J) (q := q) (uniformClock a b) hfine prec σh oracle
  have hhfine : 0 < hfine := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hS : Measurable S := measurable_fixedSelector (uniformClock a b) hhfine prec σh oracle hOracle
  let ℓ := Csp*(conf*L₀)
  let p := Psch.amp*ℓ
  let init := candidateSourceSet (N := N) (J := J) prior a b D κ f σh
  let Rt := candidateRetainedSet (N := N) (J := J) prior a b D κ f σh γ p ℓ KPic
  let PG := fun (s : Site N) (j : Level J) =>
    if Allowed N J s.val j.val then PredGood s j else univ
  let BR : ℝ≥0∞ := ((KPic+1:ℕ):ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (Real.exp (-ℓ/2))
  let bR := fun (s : Site N) (j : Level J) => if Allowed N J s.val j.val then BR else 0
  let bP := fun (s : Site N) (j : Level J) => if Allowed N J s.val j.val then BPred s j else 0
  have hRg (s : Site N) (j : Level J) : MeasurableSet (Rt s j) ∧
      (Channel.outputLaw prior (uniformClock a b s)) (init s j \ Rt s j) ≤ bR s j := by
    by_cases hAllowed : Allowed N J s.val j.val
    · let h := step hfine j.val
      let lev := 4*σh/h
      have hh : 0 < h := step_pos hhfine _
      have hStep' : (conf*L₀)*h*lev = Psch.step := by
        calc
          _ = (conf*L₀)*(4*σh) := by unfold lev; field_simp
          _ = _ := hStep
      obtain ⟨hl,hld,hdr⟩ := hLevels s j hAllowed
      have ht := confidence_source_retained_nominal prior (uniformClock a b s) h γ L₀ conf KPic
        (memLp_prior_of_nn_moment prior hm) Psch hh hγ hγₛ hl hld hD hκ hf ha haf
        hconf hL₀ hStep' hdr hlog hbar hKconf hsp
      simpa only [Rt,candidateRetainedSet,ite_eq_left hAllowed,bR,init,candidateSourceSet,BR] using ht
    · have hI : MeasurableSet (init s j) := measurableSet_picardSourceStartingSet prior _ _ _
      simp only [Rt,candidateRetainedSet,ite_eq_right hAllowed,bR,init,sdiff_self,measure_empty,le_refl,and_true]
      exact hI
  have hPG (s : Site N) (j : Level J) : MeasurableSet (PG s j) := by
    by_cases hj : Allowed N J s.val j.val <;> simp [PG,hj,hPredGood]
  have h := analyticPanel_exactLaw_badCount_le_source_retain_seed prior hC hm heta hab.le hN n
    (probeLaw q) ν S hS predict hPredict pad init Rt (fun s j => (hRg s j).1)
    PG hPG (fun s => ENNReal.ofReal (Real.exp (-tail))+
      gaussianSiteSourceBudget J q prior oracle a b (siteCoefficient (J := J) hfine prec s)
        σh D κ tail k L c s) bR bP
    ?_ (fun s _ j => (hRg s j).2) ?_
  · refine h.trans (Finset.sum_le_sum ?_)
    intro s _
    by_cases hs : s.val < N
    · simp only [hs,ite_true]
      refine add_le_add le_rfl (Finset.sum_le_sum ?_)
      intro j _
      by_cases hj : Allowed N J s.val j.val <;> simp [bR,bP,hj,BR,ℓ]
    · simp [hs]
  · intro s hs
    obtain ⟨hu,hFloor,hprec,hScale,hAnchor,hExp,hShift⟩ := hProbe s hs
    have hF (j : Level J) (_ : 0 < j.val) : 4*σh/step hfine j.val ≤ f*(4*σh/step hfine j.val) :=
      le_mul_of_one_le_left (div_nonneg (by positivity) (step_pos hhfine _).le) hf
    have hF0' : 32*(κ*D) ≤ f*(4*σh/step hfine (0:Level J).val) := by simpa using hF0
    have hP1 := analyticPanel_fixedSelector_sourceGate_exception (m := q) (prec := prec) prior hC hm heta hab.le hN
      hδ hb hab hσh (one_le_mul_of_one_le_of_one_le hκ hD) hΘ oracle hOracle
      ν predict hPredict pad n s hs (fun j => f*(4*σh/step hfine j.val)) hF0' hF
    have hBank := fixedBankBad_le_of_log_precision (J := J) (q := q) prior oracle hOracle
      hab hPrec hσh hq hδ hb hκ hD hk hrate hbOrd hkD hFloor₀ hL hc hΘ s hs
      hu hFloor (by simpa only [mul_assoc] using hprec) hScale hAnchor hExp hShift
    exact (by
      simpa only [selectedVisitTape,init,candidateSourceSet,S,seededRound] using hP1 :
        _ ≤ ENNReal.ofReal (Real.exp (-tail))+_).trans (add_le_add le_rfl hBank)
  · intro s hs j
    by_cases hj : Allowed N J s.val j.val
    · simpa only [PG,bP,ite_eq_left hj,predictorBad] using hMSEPred s j hj
    · simp [PG,bP,hj,predictorBad]

end SqrtDiffusion.Algorithm.Digestion
