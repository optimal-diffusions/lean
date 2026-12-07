import SqrtDiffusion.Algorithm.NovemberGridRawSelectorEvent
import SqrtDiffusion.Algorithm.NovemberGridExpectedBad
import SqrtDiffusion.Algorithm.NovemberGridGaussianSourceGate
import SqrtDiffusion.Algorithm.NovemberSelectorSimultaneousMargins

/-! The actual Gaussian estimator and the exact same-path selector exception. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector
variable {ι : Type} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

/-- At a forced finest site there is no paid probe. The dummy estimate
zero is used only to express equality to the counting recurrence. -/
def selectorEstimateAt {N J i q : ℕ} (hi : i < N)
    (hf σa s : ℝ) (oracle : ℝ × V → V) (z : V) (g : Fin q → V) : ℝ :=
  if capacity J i hi = 0 then 0
  else estimate oracle s (σa*step hf (capacity J i hi)) z g

theorem literalSelector_agrees_chooseLevel {N J i q : ℕ} (hi : i < N)
    (hf σa σh s : ℝ) (oracle : ℝ × V → V) (z : V) (g : Fin q → V) :
    (selectAt (J := J) hi hf σa σh s oracle z g).val =
      chooseLevel J i hi hf σh (selectorEstimateAt (J := J) hi hf σa s oracle z g) := by
  by_cases hc : capacity J i hi = 0
  · rw [selectAt_forced hi hf σa σh s oracle z g hc, chooseLevel_forced hi hf σh _ hc]
    rfl
  · simp only [selectorEstimateAt,selectAt,ite_eq_right hc]

theorem literalSelector_agrees_and_all_rejected {N J i q : ℕ} (hi : i < N)
    {hf σa σh s F : ℝ} (hhf : 0 < hf) (hσ : 0 ≤ σh)
    (oracle : ℝ × V → V) (z : V) (g : Fin q → V)
    (hPass : covarianceProbePass (J := J) hi hf σa σh s oracle z g F) :
    let f := selectorEstimateAt (J := J) hi hf σa s oracle z g
    let selected := (selectAt (J := J) hi hf σa σh s oracle z g).val
    selected = chooseLevel J i hi hf σh f ∧
      ∀ j, Allowed N J i j → selected < j →
        f ≤ (5/4:ℝ)*F+3*σh/(16*step hf j) := by
  dsimp only
  let f := selectorEstimateAt (J := J) hi hf σa s oracle z g
  let selected := (selectAt (J := J) hi hf σa σh s oracle z g).val
  have hAgree : selected = chooseLevel J i hi hf σh f :=
    literalSelector_agrees_chooseLevel hi hf σa σh s oracle z g
  refine ⟨hAgree,?_⟩
  change ∀ j, Allowed N J i j → selected < j →
    f ≤ (5/4:ℝ)*F+3*σh/(16*step hf j)
  rw [hAgree]
  refine all_rejected_estimates_of_capacity_pass hi hhf hσ ?_
  intro hc
  simpa only [f,selectorEstimateAt,ite_eq_right hc] using (hPass hc).2

open SinglePath SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal in
/-- The sole exceptional probe event for a site is defined before selection
and depends on no predictor, chosen level, or corrector sample. -/
def selectorBankBad {N J q : ℕ} (prior : Measure V) [IsProbabilityMeasure prior]
    (a b σa σh : ℝ) (oracle : ℝ × V → V) (s : Site N) : Set (V × (Fin q → V)) :=
  if hs : s.val < N then {p | ¬ covarianceProbePass (J := J) hs ((b-a)/(N:ℝ)) σa σh
    (uniformClock a b s) oracle p.1 p.2
    (Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (uniformClock a b s) p.1)))}
  else ∅

open SinglePath SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal in
theorem measurableSet_selectorBankBad {N J q : ℕ} (prior : Measure V) [IsProbabilityMeasure prior]
    (a b σa σh : ℝ) (oracle : ℝ × V → V) (ho : Measurable oracle) (s : Site N) :
    MeasurableSet (selectorBankBad (J := J) (q := q) prior a b σa σh oracle s) := by
  classical
  unfold selectorBankBad
  split
  · rename_i hs
    let T := V × (Fin q → V)
    let hf := (b-a)/(N:ℝ)
    let H := step hf (capacity J s.val hs)
    let clock := uniformClock a b s
    let F := fun p : T => Real.sqrt (frobeniusSq (channelCovarianceMatrix prior clock p.1))
    let f := fun p : T => estimate oracle clock (σa*H) p.1 p.2
    by_cases hc : capacity J s.val hs = 0
    · simp [covarianceProbePass,hc]
    · have hGate (p : T) :
          covarianceProbePass (J := J) hs hf σa σh clock oracle p.1 p.2 (F p) ↔
            (3/4:ℝ)*F p-σh/(8*H) ≤ f p ∧ f p ≤ (5/4:ℝ)*F p+σh/(8*H) :=
        ⟨fun h => h hc, fun h _ => h⟩
      change MeasurableSet {p : T | ¬ covarianceProbePass (J := J) hs hf σa σh clock oracle p.1 p.2 (F p)}
      simp_rw [hGate]
      have hF₀ : Measurable (fun z : V => Real.sqrt (frobeniusSq (channelCovarianceMatrix prior clock z))) := by
        unfold frobeniusSq
        exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
          Finset.measurable_sum _ fun j _ => (measurable_channelCovariance_entries prior clock i j).pow_const 2)
      have hF : Measurable F := hF₀.comp measurable_fst
      have hf' : Measurable f := measurable_estimate oracle ho clock (σa*H)
      change MeasurableSet ({p : T | (3/4:ℝ)*F p-σh/(8*H) ≤ f p ∧
        f p ≤ (5/4:ℝ)*F p+σh/(8*H)}ᶜ)
      exact ((measurableSet_le ((measurable_const.mul hF).sub measurable_const) hf').inter
        (measurableSet_le hf' ((measurable_const.mul hF).add measurable_const))).compl
  · exact MeasurableSet.empty

open SinglePath SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal in
theorem selectorBankBad_le_of_log_precision {N J q : ℕ}
    (prior : Measure V) [IsProbabilityMeasure prior] (oracle : ℝ × V → V) (ho : Measurable oracle)
    {a b σa σh δ tail κ D k rate L c bOrd floor : ℝ}
    (hab : a < b) (hσa : 0 < σa) (hσh : 0 < σh) (hq : 0 < q)
    (hδ : 0 < δ) (hb : b ≤ -Real.log δ/2) (hκ : 1 ≤ κ) (hD : 1 ≤ D)
    (hk : 2 ≤ k) (hrate : 0 ≤ rate) (hbOrd : 0 < bOrd) (hkD : k ≤ bOrd*D)
    (hFloor₀ : 0 ≤ floor) (hL : 0 < L) (hc : 0 < c)
    (hΘ : 16*Channel.intrinsicDimension (Fintype.card ι) δ prior.support+tail ≤ κ*D)
    (s : Site N) (hs : s.val < N) :
    let hf := (b-a)/(N:ℝ)
    let H := step hf (capacity J s.val hs)
    let u := σa*H
    let tol := σh/(8*H)
    let r := Real.sqrt u*(tol/3)
    let CBank := (Real.log 5+1)/(Real.log 2/4)
    let CRadius := conditioningRadiusCoefficient (1/32) κ rate*(1+floor)*(1+bOrd)
    u ≤ 1 → Real.exp (-floor*k) ≤ u →
    u*k*D ≤ min (1/(32*CRadius)) ((1/32)/(8*bOrd)) →
    u*k*D ≤ (1/8:ℝ)^2/(72^2*2*CBank*CRadius) →
    r^2 ≤ D → Real.exp (-rate*k)*Real.sqrt (2*k*CBank) ≤ tol/3 →
    u*r^2*L ≤ c →
    ((Channel.outputLaw prior (uniformClock a b s)).prod (probeLaw q))
      (selectorBankBad (J := J) prior a b σa σh oracle s) ≤
        gaussianSiteSourceBudget J q prior oracle a b σa σh D κ tail k L c s := by
  classical
  dsimp only
  intro hu hFloor hprec hScale hAnchor hExp hShift
  have hN : 0 < N := Nat.zero_lt_of_lt hs
  have hhf : 0 < (b-a)/(N:ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hClock := (uniformClock_mem hN hab.le s).2.trans hb
  have H := covarianceProbePass_bad_le_of_log_precision (J := J) hs hq prior oracle ho
    hhf hσa hσh hδ hClock hκ hD hk hrate hbOrd hkD hFloor₀ hL hc hΘ
    hu hFloor (by simpa only [mul_assoc] using hprec) hScale hAnchor hExp hShift
  simp only [selectorBankBad,dite_eq_left hs,gaussianSiteSourceBudget]
  exact H.trans (le_add_of_nonneg_left bot_le)

open SinglePath SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal in
/-- On the exact tape and path, absence of the one common event supplies
the selector agreement and every rejected-level estimate at every
realized live visit. The forced case executes no probe. -/
theorem samePath_literalSelector_all_rejected
    {N J q : ℕ} {U A : Type} {a b σa σh : ℝ} (hab : a < b) (hN : 0 < N) (hσ : 0 ≤ σh)
    (prior : Measure V) [IsProbabilityMeasure prior] (oracle : ℝ × V → V)
    (predict : (State N V × Level J) × U → A) (pad : Draw J A)
    (v : Sample N V ((Fin q → V) × U)) {n i : ℕ} (hi : i < n) :
    let hf := (b-a)/(N:ℝ)
    let pick := select (N := N) (J := J) (q := q) (uniformClock a b) hf σa σh oracle
    let draw := seededRound pick predict
    let s := siteRun draw pad v i
    let z := v.1 s
    let g := (v.2 i).1
    let F := Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (uniformClock a b s) z))
    let bad := fun s => (Prod.map id Prod.fst) ⁻¹' selectorBankBad (J := J) (q := q) prior a b σa σh oracle s
    v ∉ anyRawSelectorFail draw pad n bad →
    ∀ hs : s.val < N,
      let f := selectorEstimateAt (J := J) hs hf σa (uniformClock a b s) oracle z g
      let j := (pick ((s,z),g)).val
      j = chooseLevel J s.val hs hf σh f ∧
      ∀ k, Allowed N J s.val k → j < k → f ≤ (5/4:ℝ)*F+3*σh/(16*step hf k) := by
  classical
  intro hf pick draw s z g F bad hv hs
  have hf' : 0 < hf := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have H := rawSelector_pass_of_notMem_anyRawSelectorFail draw pad hi bad v hv hs
  have hPass : covarianceProbePass (J := J) hs hf σa σh (uniformClock a b s) oracle z g F := by
    change (v.1 s,(v.2 i).1) ∉ selectorBankBad (J := J) prior a b σa σh oracle s at H
    simpa only [selectorBankBad,dite_eq_left hs,mem_ofPred_eq,not_not] using H
  have he : pick ((s,z),g) = selectAt (J := J) hs hf σa σh (uniformClock a b s) oracle z g := by
    simp only [pick,select,dite_eq_left hs]
  dsimp only
  rw [he]
  exact literalSelector_agrees_and_all_rejected hs hf' hσ oracle z g hPass

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
