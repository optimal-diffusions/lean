import SqrtDiffusion.Algorithm.NovemberGridPredictorRetention
import SqrtDiffusion.Predictor.NovemberSourceRetention

/-! Source-cap retention at an actual selected grid visit. In contrast to the
earlier fixed-time moment interface, the second theorem uses the source-cap
transport theorem at the actual nominal clock. Its explicit scalar schedule
obligations are unchanged. Both conclusions concern the unnormalized
selected law; no conditional probability or spurious visit factor occurs. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Any nominal exceptional-mass budget transfers to a realized selected
visit. A gate depending only on the start cannot bias the predictor tape. -/
theorem analyticPanel_selected_gate_of_nominal_bound
    {N J : ℕ} {SelectorSeed PredictorSeed Out : Type}
    [MeasurableSpace SelectorSeed] [MeasurableSpace PredictorSeed] [MeasurableSpace Out]
    (prior : Measure E) [IsProbabilityMeasure prior]
    {C₀ eta a b : ℝ} (hC : 0 ≤ C₀)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C₀)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N)
    (μ : Measure SelectorSeed) [IsProbabilityMeasure μ] (ν : Measure PredictorSeed) [IsProbabilityMeasure ν]
    (draw : State N E × (SelectorSeed × PredictorSeed) → Draw J Out) (pad : Draw J Out) (hD : Measurable draw)
    (S : State N E × SelectorSeed → Level J) (hS : Measurable S)
    (n : ℕ) (s : Site N) (hs : s.val < N) (j : Level J)
    (initial retained : Set E) (budget : ℝ≥0∞)
    (hNom : Channel.outputLaw prior (uniformClock a b s) (initial \ retained) ≤ budget) :
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let P := analyticPanelGridLaw prior hC hm heta hab N
    let M := selectedStart (liveStart draw pad P T n s) (seededReadout μ S hS) s j
    let Lvisit := ((rawVisitLaw draw pad P T n s).restrict
      {v : E × (SelectorSeed × PredictorSeed) | S ((s,v.1),v.2.1) = j}).map (fun v => (v.1,v.2.2))
    Lvisit.restrict (retained ×ˢ univ) = (M.restrict retained).prod ν ∧
      Lvisit ((initial \ retained) ×ˢ univ) ≤ budget := by
  dsimp only
  rw [rawVisit_selected_predSeed μ ν draw pad hD _ S hS n s hs j]
  let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
  let P := analyticPanelGridLaw prior hC hm heta hab N
  let M := selectedStart (liveStart draw pad P T n s) (seededReadout μ S hS) s j
  have hM : M ≤ Channel.outputLaw prior (uniformClock a b s) := by
    simpa only [selectedStart_prod_map_fst] using
      (analyticPanel_selectedStart_le_channel prior hC hm heta hab hN draw pad T
        (seededReadout μ S hS) n s j ν)
  change (M.prod ν).restrict (retained ×ˢ univ) = (M.restrict retained).prod ν ∧
    (M.prod ν) ((initial \ retained) ×ˢ univ) ≤ budget
  let _ : IsFiniteMeasure M := isFiniteMeasure_of_le _ hM
  constructor
  · exact (Measure.restrict_prod_eq_prod_univ retained).symm
  · rw [Measure.prod_prod, measure_univ, mul_one]
    exact (Measure.le_iff'.1 hM _).trans hNom

/-- Source-cap bridge, including the zeroth Picard test, hence `KPic+1` tests.
The net count is the square of the one-dimensional grid size. -/
theorem analyticPanel_selected_picardGate_of_source_caps [DecidableEq ι]
    {N J : ℕ} {SelectorSeed PredictorSeed Out : Type}
    [MeasurableSpace SelectorSeed] [MeasurableSpace PredictorSeed] [MeasurableSpace Out]
    (prior : Measure E) [IsProbabilityMeasure prior]
    {C₀ eta a b : ℝ} (hC : 0 ≤ C₀)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C₀)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N)
    (μ : Measure SelectorSeed) [IsProbabilityMeasure μ] (ν : Measure PredictorSeed) [IsProbabilityMeasure ν]
    (draw : State N E × (SelectorSeed × PredictorSeed) → Draw J Out) (pad : Draw J Out) (hD : Measurable draw)
    (S : State N E × SelectorSeed → Level J) (hS : Measurable S)
    (n : ℕ) (s : Site N) (hs : s.val < N) (j : Level J)
    (initial : Set E) (hInitial : MeasurableSet initial)
    (H γ τ p ℓ : ℝ) (KPic : ℕ) (hp : 4 ≤ p) (hℓ : 0 ≤ ℓ)
    (hH : 0 ≤ H) (hγ : 0 < γ) (hγ₀ : γ ≤ 1/16) (hτ : 0 < τ)
    {A Bv Labs F W k ε c K mesh : ℝ}
    (hA : 0 ≤ A) (hBv : 0 ≤ Bv) (hLabs : 0 ≤ Labs) (hF : 0 ≤ F) (hk : 0 ≤ k)
    (hε₀ : 0 ≤ ε) (hε : ε < 1) (hc : 0 < c) (hK : 0 ≤ K) (hmesh : 0 < mesh)
    (hAr : A ≤ Real.sqrt K)
    (hInitCaps : ∀ z ∈ initial, PicardStartingCaps prior (uniformClock a b s) z c K F W)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16) :
    let R := picardRetainedStart prior initial (uniformClock a b s) H γ τ p ℓ
    let H' := H+2*γ*(H+τ)
    let scale := 4*p
    let e := Real.exp 1
    let Tail := Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ))
    let J₀ := 4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2))
    let Bpair := 2*2*(2*Labs+2*2*k^2)*e^2
    let m := 4*F+4*k^2
    let L := 2*(Bpair*(1+(2*H')*m)+e*m)
    let D := 2*(Bv*(1+(2*H')*F)+e*F)
    let M := (12/c+12)*p*K*(2*e+e^2)
    let J := scale*H'*(4*F+2*e*D)
    let w := (4*scale+16*scale^2)*H'^2
    let B := 4*scale*H'^2*K+scale^2*(2*e*(A*H'))^2+6*J^2+w*K/c
    let C := max (ENNReal.ofReal (Real.exp (M*((1+4*γ)*τ)))) (2*ENNReal.ofReal (Real.exp (B/2)))
    let Jnet := Nat.ceil (4*H'/mesh)+1
    H' ≤ 1/4 →
    2*p*(e+e^2)*H' ≤ c/4 →
    Real.sqrt (e^2*(F*J₀)) ≤ A →
    e^2*((e+J₀)*F+W*Tail) ≤ Bv →
    e*F+W*Tail ≤ Labs →
    Bv*H' ≤ 1/2 → Bpair*H' ≤ 1/2 →
    M*mesh ≤ 1 →
    scale*(2*e)*(L*H') ≤ ε → 4*e*A ≤ ε*k/15 →
    J ≤ 1/5 → w ≤ c →
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let P := analyticPanelGridLaw prior hC hm heta hab N
    let M := selectedStart (liveStart draw pad P T n s) (seededReadout μ S hS) s j
    let Lvisit := ((rawVisitLaw draw pad P T n s).restrict
      {v : E × (SelectorSeed × PredictorSeed) | S ((s,v.1),v.2.1) = j}).map (fun v => (v.1,v.2.2))
    Lvisit.restrict ((R (KPic+1)) ×ˢ univ) = (M.restrict (R (KPic+1))).prod ν ∧
      Lvisit ((initial \ (R (KPic+1))) ×ˢ univ) ≤
        ((KPic+1:ℕ):ℝ≥0∞)*((Jnet*Jnet:ℕ):ℝ≥0∞)*(C/ENNReal.ofReal (Real.exp (ℓ-3))) := by
  dsimp only
  intro hShort hMom hVel hJac hAbs hDsmall hPairSmall hMargin hNear hFar hJ hW
  apply analyticPanel_selected_gate_of_nominal_bound prior hC hm heta hab hN μ ν draw pad hD
    S hS n s hs j initial _ _
  exact measure_picardRetainedStart_exception_of_source_caps prior initial hInitial
    (uniformClock a b s) H γ τ p ℓ (KPic+1) hp hℓ (memLp_prior_of_nn_moment prior hm) hH hγ hγ₀ hτ hA hBv
    hLabs hF hk hε₀ hε hc hK hmesh hAr hInitCaps hSmall hShort hMom hVel hJac hAbs
    hDsmall hPairSmall hMargin hNear hFar hJ hW

/-- From the two preceding conclusions and a seed-failure bound on retained
starts, the total selected failure has an additive nominal rejection budget.
The actual retained-visit mass only multiplies the fresh-seed failure. -/
theorem selected_failure_le_of_retained_seed {X V : Type*} [MeasurableSpace X]
    [MeasurableSpace V] (M : Measure X) (ν : Measure V) [SFinite ν]
    (L : Measure (X × V)) (initial retained : Set X) (budget δ : ℝ≥0∞)
    (hGate : L.restrict (retained ×ˢ univ) = (M.restrict retained).prod ν)
    (hReject : L ((initial \ retained) ×ˢ univ) ≤ budget)
    (bad : Set (X × V)) (hBad : MeasurableSet bad)
    (hSeed : ∀ᵐ z ∂M.restrict retained, ν (Prod.mk z ⁻¹' bad) ≤ δ) :
    L ((initial ×ˢ univ) ∩ bad) ≤ budget + δ * M retained := by
  have hSub : (initial ×ˢ (univ : Set V)) ∩ bad ⊆
      ((initial \ retained) ×ˢ univ) ∪ (bad ∩ (retained ×ˢ univ)) := by
    rintro ⟨z, v⟩ ⟨⟨hz, hv⟩, hb⟩
    by_cases hr : z ∈ retained
    · exact Or.inr ⟨hb, hr, hv⟩
    · exact Or.inl ⟨⟨hz, hr⟩, hv⟩
  apply (measure_mono hSub).trans
  apply (measure_union_le _ _).trans
  apply add_le_add hReject
  rw [← Measure.restrict_apply hBad, hGate, Measure.prod_apply hBad]
  exact (lintegral_mono_ae hSeed).trans_eq (by simp)

/-- End-to-end one-visit use of the nominal bound. The event now reads the
level from the sampler's own draw, rather than a possibly unrelated label;
the selector uses only its own seed by definition of `seededRound`. -/
theorem analyticPanel_seededRound_bad_le_of_nominal_bound
    {N J : ℕ} {SelectorSeed PredictorSeed Out : Type}
    [MeasurableSpace SelectorSeed] [MeasurableSpace PredictorSeed] [MeasurableSpace Out]
    (prior : Measure E) [IsProbabilityMeasure prior]
    {C₀ eta a b : ℝ} (hC : 0 ≤ C₀)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C₀)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N)
    (μ : Measure SelectorSeed) [IsProbabilityMeasure μ]
    (ν : Measure PredictorSeed) [IsProbabilityMeasure ν]
    (S : State N E × SelectorSeed → Level J) (hS : Measurable S)
    (predict : (State N E × Level J) × PredictorSeed → Out) (hPredict : Measurable predict)
    (pad : Draw J Out) (n : ℕ) (s : Site N) (hs : s.val < N) (j : Level J)
    (initial retained : Set E) (hRetained : MeasurableSet retained)
    (budget δ : ℝ≥0∞)
    (hNom : Channel.outputLaw prior (uniformClock a b s) (initial \ retained) ≤ budget)
    (bad : Set (E × PredictorSeed)) (hBad : MeasurableSet bad)
    (hSeed : ∀ z ∈ retained, ν (Prod.mk z ⁻¹' bad) ≤ δ) :
    let D := seededRound S predict
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let P := analyticPanelGridLaw prior hC hm heta hab N
    let M := selectedStart (liveStart D pad P T n s) (seededReadout μ S hS) s j
    let Lvisit := ((rawVisitLaw D pad P T n s).restrict
      {v : E × (SelectorSeed × PredictorSeed) | (D ((s,v.1),v.2)).1 = j}).map (fun v => (v.1,v.2.2))
    Lvisit ((initial ×ˢ univ) ∩ bad) ≤ budget + δ * M retained := by
  dsimp only
  obtain ⟨hGate, hReject⟩ := analyticPanel_selected_gate_of_nominal_bound prior hC hm
    heta hab hN μ ν (seededRound S predict) pad (measurable_seededRound S predict hS hPredict)
    S hS n s hs j initial retained budget hNom
  exact selected_failure_le_of_retained_seed _ ν _ initial retained budget δ
    hGate hReject bad hBad ((ae_restrict_mem hRetained).mono hSeed)

end SqrtDiffusion.NovemberGridPadding.SinglePath
