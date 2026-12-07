import SqrtDiffusion.Algorithm.DigestionPaidRows
import SqrtDiffusion.Algorithm.NovemberPhysicalSelectorVisitPremise
import SqrtDiffusion.November.RunReserves

/-!
# The actual fixed-precision selector on the original reference history

The same bank is read by the typed fixed-a row and by the chronological
exact comparison. The old pointwise source event can be used at a single
site after changing its coefficient to a/H; no probability of an event
on the old globally scaled history is asserted equal to the new history.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Channel SqrtDiffusion.November
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.Digestion

variable {ι : Type} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

theorem fixedSelectAt_eq_siteScaled {N J i q : ℕ} (hi : i < N) {hf : ℝ}
    (hhf : 0 < hf) (prec σ s : ℝ) (oracle : ℝ × V → V) (z : V) (g : Fin q → V) :
    fixedSelectAt (J:=J) hi hf prec σ s oracle z g =
      selectAt (J:=J) hi hf (prec / step hf (capacity J i hi)) σ s oracle z g := by
  simp only [fixedSelectAt,selectAt,div_mul_cancel₀ _ (step_pos hhf _).ne']

def fixedSelector {N J q : ℕ} (clock : Site N → ℝ) (hf prec σ : ℝ)
    (oracle : ℝ × V → V) (x : State N V × (Fin q → V)) : Level J :=
  if hx : x.1.1.val < N then
    fixedSelectAt (J:=J) hx hf prec σ (clock x.1.1) oracle x.1.2 x.2
  else 0

def fixedSelectorScalar {N J q : ℕ} {U : Type}
    (clock : Site N → ℝ) (prec : ℝ) (oracle : ℝ × V → V)
    (x : State N V × ((Fin q → V) × U)) : ℝ :=
  if hx : x.1.1.val < N then
    if capacity J x.1.1.val hx = 0 then 0
    else estimate oracle (clock x.1.1) prec x.1.2 x.2.1
  else 0

theorem fixedSelector_admissible {N J q : ℕ} (clock : Site N → ℝ) (hf prec σ : ℝ)
    (oracle : ℝ × V → V) (x : State N V) (g : Fin q → V) (hx : x.1.val < N) :
    admissible x.1 (fixedSelector (J:=J) clock hf prec σ oracle (x,g)) := by
  simpa only [fixedSelector,dite_eq_left hx] using
    fixedSelectAt_admissible (J:=J) hx hf prec σ (clock x.1) oracle x.2 g

theorem fixedSeeded_selector_level {N J q : ℕ} {U A : Type}
    (clock : Site N → ℝ) (hf prec σ : ℝ) (oracle : ℝ × V → V)
    (predict : (State N V × Level J) × U → A)
    (x : State N V) (w : (Fin q → V) × U) (hx : x.1.val < N) :
    (seededRound (fixedSelector (J:=J) clock hf prec σ oracle) predict (x,w)).1.val =
      chooseLevel J x.1.val hx hf σ (fixedSelectorScalar (J:=J) clock prec oracle (x,w)) := by
  simp only [seededRound,fixedSelector,fixedSelectorScalar,dite_eq_left hx,fixedSelectAt]
  by_cases hc : capacity J x.1.val hx = 0
  · simp only [hc,ite_true,chooseLevel_forced hx hf σ _ hc]
    rfl
  · simp only [ite_eq_right hc]

theorem measurable_fixedSelector {N J q : ℕ} (clock : Site N → ℝ) {hf : ℝ}
    (hhf : 0 < hf) (prec σ : ℝ) (oracle : ℝ × V → V) (ho : Measurable oracle) :
    Measurable (fixedSelector (J:=J) (q:=q) clock hf prec σ oracle) := by
  have hslice (i : Site N) :
      Measurable (fun y : V × (Fin q → V) =>
        fixedSelector (J:=J) clock hf prec σ oracle ((i,y.1),y.2)) := by
    by_cases hi : i.val < N
    · simpa only [fixedSelector,dite_eq_left hi,fixedSelectAt_eq_siteScaled hi hhf] using
        measurable_selectAt (J:=J) (q:=q) hi hf (prec/step hf (capacity J i.val hi)) σ
          (clock i) oracle ho
    · simp only [fixedSelector,dite_eq_right hi]
      exact measurable_const
  apply measurable_to_countable'
  intro j
  rw [show fixedSelector (J:=J) (q:=q) clock hf prec σ oracle ⁻¹' {j} =
      ⋃ i : Site N, ({x : State N V × (Fin q → V) | x.1.1 = i} ∩
      {x : State N V × (Fin q → V) |
        fixedSelector (J:=J) clock hf prec σ oracle ((i,x.1.2),x.2) = j}) by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    rcases x with ⟨⟨i,z⟩,g⟩
    exact ⟨fun h => ⟨i,rfl,h⟩,fun ⟨_,rfl,h⟩ => h⟩]
  apply MeasurableSet.iUnion
  intro i
  exact ((measurable_fst.comp measurable_fst) (measurableSet_singleton i)).inter
    (((hslice i).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      (measurableSet_singleton j))

/-- A pointwise change of units for the existing covariance source gate.
This coefficient is never used by the actual fixed-a scoring program. -/
def siteCoefficient {N J : ℕ} (hf prec : ℝ) (s : Site N) : ℝ :=
  if hs : s.val < N then prec/step hf (capacity J s.val hs) else 0

def fixedBankBad {N J q : ℕ} (prior : Measure V) [IsProbabilityMeasure prior]
    (a b prec σ : ℝ) (oracle : ℝ × V → V) (s : Site N) : Set (V × (Fin q → V)) :=
  selectorBankBad (J:=J) prior a b (siteCoefficient (J:=J) ((b-a)/(N:ℝ)) prec s) σ oracle s

theorem measurableSet_fixedBankBad {N J q : ℕ}
    (prior : Measure V) [IsProbabilityMeasure prior] (a b prec σ : ℝ)
    (oracle : ℝ × V → V) (ho : Measurable oracle) (s : Site N) :
    MeasurableSet (fixedBankBad (J:=J) (q:=q) prior a b prec σ oracle s) :=
  measurableSet_selectorBankBad prior a b _ σ oracle ho s

/-- Eq. (6.3) on the real fixed probe bank. No estimate is asserted if
the program did not draw a bank because there is only one permissible step. -/
theorem notMem_fixedBankBad_sandwich {N J q : ℕ} (prior : Measure V) [IsProbabilityMeasure prior]
    (a b prec σ : ℝ) (oracle : ℝ × V → V) (s : Site N)
    (hs : s.val < N) (hc : capacity J s.val hs ≠ 0)
    (hhf : 0 < (b-a)/(N:ℝ)) (z : V) (g : Fin q → V)
    (hgood : (z,g) ∉ fixedBankBad (J:=J) prior a b prec σ oracle s) :
    let clock := uniformClock a b s
    let H := step ((b-a)/(N:ℝ)) (capacity J s.val hs)
    let F := Real.sqrt (covarianceEnergy prior clock z)
    let f := estimate oracle clock prec z g
    (3/4:ℝ)*F-σ/(8*H) ≤ f ∧ f ≤ (5/4:ℝ)*F+σ/(8*H) := by
  unfold fixedBankBad selectorBankBad at hgood
  simp only [dite_eq_left hs,mem_ofPred_eq,not_not] at hgood
  have hp := hgood hc
  simp only [siteCoefficient,dite_eq_left hs,div_mul_cancel₀ _ (step_pos hhf _).ne',
    selector_frobeniusSq_eq_covarianceEnergy] at hp
  exact hp

/-- The common bad event under the original analytic grid law is charged
once per deterministic physical site for the actual new selector. -/
theorem analyticPanel_fixedSelectorException_le {N J q : ℕ} {U A : Type}
    [MeasurableSpace U] [MeasurableSpace A]
    (prior : Measure V) [IsProbabilityMeasure prior]
    {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a < b) (hN : 0 < N)
    (ν : Measure U) [IsProbabilityMeasure ν]
    (prec σ : ℝ) (oracle : ℝ × V → V) (ho : Measurable oracle)
    (predict : (State N V × Level J) × U → A) (hPredict : Measurable predict)
    (pad : Draw J A) (n : ℕ) :
    let pick := fixedSelector (J:=J) (q:=q) (uniformClock a b) ((b-a)/(N:ℝ)) prec σ oracle
    let draw := seededRound pick predict
    let μ := probeLaw (ι:=ι) q
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let P := analyticPanelGridLaw prior hC hm heta hab.le N
    let bad := fixedBankBad (J:=J) (q:=q) prior a b prec σ oracle
    (P.prod T) (anyRawSelectorFail draw pad n (fun s => (Prod.map id Prod.fst) ⁻¹' bad s)) ≤
      ∑ s : Fin N, ((Channel.outputLaw prior (uniformClock a b s.castSucc)).prod μ) (bad s.castSucc) := by
  intro pick draw μ T P bad
  have hhf : 0 < (b-a)/(N:ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hp : Measurable pick := measurable_fixedSelector (uniformClock a b) hhf prec σ oracle ho
  exact analyticPanel_commonSelectorException_le prior hC hm heta hab.le hN ν draw pad
    (measurable_seededRound pick predict hp hPredict) n bad
    (measurableSet_fixedBankBad prior a b prec σ oracle ho)

set_option maxHeartbeats 1500000 in
/-- Actual same-tape lower step-size premise for the native dyadic count.
The path observable is linked at every grid address, not just in law. -/
theorem fixedSelector_lowerStepsize_of_good
    {N J q : ℕ} {U A : Type} {a b prec σ : ℝ}
    (hab : a < b) (hN : 0 < N) (hσ : 0 < σ)
    (prior : Measure V) [IsProbabilityMeasure prior] (oracle : ℝ × V → V)
    (predict : (State N V × Level J) × U → A) (pad : Draw J A)
    (v : Sample N V ((Fin q → V) × U)) (F : ℝ → ℝ) :
    let hf := (b-a)/(N:ℝ)
    let clock := uniformClock (N:=N) a b
    let pick := fixedSelector (J:=J) (q:=q) clock hf prec σ oracle
    let draw := seededRound pick predict
    let scalar := fixedSelectorScalar (J:=J) (q:=q) (U:=U) clock prec oracle
    let est := fun t => scalar (current draw pad v t,v.2 t)
    let bad := fun s => (Prod.map id Prod.fst) ⁻¹'
      fixedBankBad (J:=J) (q:=q) prior a b prec σ oracle s
    (∀ s : Site N, F (site a hf s.val) =
      Real.sqrt (covarianceEnergy prior (clock s) (v.1 s))) →
    v ∉ anyRawSelectorFail draw pad N bad →
    LowerStepsize N J a hf σ est F := by
  intro hf clock pick draw scalar est bad hF hgood t ht hrejected
  let s := siteRun draw pad v t
  let idx := SqrtDiffusion.Algorithm.UniformDyadicSelector.run N J hf σ est t
  have hsidx : s.val = idx := siteRun_val_eq_selectorRun draw pad hf σ scalar
    (fixedSeeded_selector_level clock hf prec σ oracle predict) v t
  have hidx : idx < N := run_lt_before_full ht
  have hs : s.val < N := hsidx.trans_lt hidx
  have htN : t < N := ht.trans_le (Nat.find_min' (p:=fun t =>
    SqrtDiffusion.Algorithm.UniformDyadicSelector.run N J hf σ est t = N) _
    (SqrtDiffusion.Algorithm.UniformDyadicSelector.run_terminal ..))
  have hcapEq : capacity J s.val hs = capacity J idx hidx := by congr 1
  have hc : capacity J s.val hs ≠ 0 := by
    intro hzero
    rw [← hcapEq,hzero] at hrejected
    exact Nat.not_lt_zero _ hrejected
  have hcase := rawSelector_pass_of_notMem_anyRawSelectorFail draw pad htN bad v hgood hs
  have hbank : (v.1 s,(v.2 t).1) ∉ fixedBankBad (J:=J) prior a b prec σ oracle s := hcase
  have hfp : 0 < hf := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  obtain ⟨hl,hu⟩ := notMem_fixedBankBad_sandwich prior a b prec σ oracle s
    hs hc hfp (v.1 s) (v.2 t).1 hbank
  let f := estimate oracle (clock s) prec (v.1 s) (v.2 t).1
  let C := Real.sqrt (covarianceEnergy prior (clock s) (v.1 s))
  have he : est t = f := by
    change fixedSelectorScalar (J:=J) clock prec oracle ((s,v.1 s),v.2 t) = f
    simp [fixedSelectorScalar,hs,hc,f]
  have hj : runLevel N J hf σ est t = chooseLevel J s.val hs hf σ f := by
    change (if h : idx < N then chooseLevel J idx h hf σ (est t) else 0) = _
    rw [dite_eq_left hidx,he]
    congr 1
    exact hsidx.symm
  have hr : chooseLevel J s.val hs hf σ f < capacity J s.val hs := by
    rw [← hj,hcapEq]
    exact hrejected
  have hlow := (covariance_bounds hs hfp hσ hl hu).2 hr
  change σ/(4*step hf (runLevel N J hf σ est t)) < F (site a hf idx)
  rw [hj,← hsidx,hF]
  exact hlow

end SqrtDiffusion.Algorithm.Digestion
