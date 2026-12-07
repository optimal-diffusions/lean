import SqrtDiffusion.Algorithm.NovemberGridScheduledSourceRetention

/-! Measurability and decomposition of the complete exceptional mass on a
selected Frobenius gate. Separate the initial P1 failure, the chronological
Picard tests, and any additional predictor-seed failure. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Posterior
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The deterministic source-set continuity needed to interpret all retained
starts as a Borel event. Compact time-grid transport is not a hypothesis. -/
theorem measurableSet_picardRetainedStart_of_selected_caps
    (prior : Measure E) [IsProbabilityMeasure prior]
    (initial : Set E) (hInitial : MeasurableSet initial)
    (s h γ τ p ℓ : ℝ) (N : ℕ)
    {lev D f w k₀ a ρ c : ℝ}
    (hp : 4 ≤ p) (hh : 0 ≤ h) (hγ : 0 < γ) (hγₛ : γ ≤ 1/16)
    (hτ : 0 < τ) (hτh : τ ≤ h)
    (hlev : 1 ≤ lev) (hlevD : lev ≤ 2*D) (hD : 1 ≤ D)
    (hf : 1 ≤ f) (hw : 0 ≤ w) (hk₀ : 0 < k₀) (ha : 0 ≤ a) (haf : a ≤ 1/360)
    (haK : 2*a^2 ≤ k₀) (hc : 0 < c) (hρ : SelectedMargins.StepSmall f w c ρ)
    (hbud : p*h*lev ≤ (4/5)*ρ)
    (hℓ : 0 ≤ ℓ) (hmoment : 6*(ℓ+1+Real.log (2+D)) ≤ p)
    (hx : ℓ/p ≤ 1/5120) (hxa : ℓ/p ≤ a^2/(11520*f))
    (hInitCaps : ∀ z ∈ initial, PicardStartingCaps prior s z c (k₀*D) (f*lev) (w*D)) :
    MeasurableSet (picardRetainedStart prior initial s h γ τ p ℓ N) := by
  obtain ⟨hSmall,hAr,hG⟩ := SelectedMargins.gates_of_selected_schedule hp hh hγ.le hγₛ hτ.le hτh
    hlev hlevD hD hf hw hk₀ ha haf haK hc hρ hbud hℓ hmoment hx hxa
  let T := centeredPicardTimeDomain h γ τ
  let H' := h+2*γ*(h+τ)
  let A := a*Real.sqrt lev
  let K := k₀*D
  let e := Real.exp 1
  let M := (12/c+12)*p*K*(2*e+e^2)
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hK0 : 0 ≤ K := by unfold K; positivity
  have hA0 : 0 ≤ A := by unfold A; positivity
  have hM0 : 0 ≤ M := by unfold M e; positivity
  have hzero : (0:ℂ) ∈ T :=
    interior_subset (centeredPicardTimeDomain_radial h γ τ hh hγ hτ).1
  apply measurableSet_picardRetainedStart prior initial s h γ τ p ℓ N hInitial ⟨0,hzero⟩
  intro j _ z hz
  have hc0 := hInitCaps z (retainedStart_subset_initial initial T (picardStartScore prior s p)
    (ℓ-2) j hz)
  have hInputs := retainedPicard_geometry_inputs prior initial s z hh hγ hτ hp hℓ hc hK0 hA0 hAr
    hc0 hSmall j hz hG.short hG.moment hG.amp hG.vel hG.abs
  have hZ (t : ℂ) (ht : t ∈ T) (Δ : EuclideanSpace ℂ ι)
      (hΔ : Δ ∈ centeredPicardSlice prior s z t p ℓ (H'*Real.sqrt K)) :
      channelComplexTiltPartition prior s z (t,Δ) ≠ 0 ∧ ‖centeredVelocity prior s z (t,Δ)‖ ≤ A := by
    have hNorm : ‖t‖ ≤ 1 := (norm_le_of_mem_centeredPicardTimeDomain hγ.le ht).trans
      (hG.short.trans (by norm_num))
    have h0 := centeredPicardSlice_velocity_jacobian_caps prior s z hp hℓ hc0.frob hc0.fourth
      hSmall hNorm (centeredPicardTimeDomain_posDamping hγ.le hG.short ht) hΔ
    exact ⟨h0.1,h0.2.1.trans hG.amp⟩
  have hMod := picardRetained_timeMod_of_inputs prior s z hh hγ hτ hp0 hc hK0 hA0 hAr
    hc0 j hG.short hG.moment (fun i hi v hv => (hInputs.2 i hi v hv).1) hZ
  have hLips : LipschitzOnWith ⟨M,hM0⟩ (fun t => picardStartScore prior s p j t z) T := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro t ht u hu
    rw [Real.dist_eq, dist_eq_norm]
    exact hMod t ht u hu
  exact hLips.continuousOn

/-- The probability of failing P1 while passing the level's actual
Frobenius threshold, in the same ENNReal units as the transport loss. -/
theorem measure_frobeniusGate_diff_sourceStartingSet_le_of_threshold
    (prior : Measure E) [IsProbabilityMeasure prior] {s δ K q : ℝ}
    (hδ : 0 < δ) (hs : s ≤ -Real.log δ/2)
    (hK : 16*Channel.intrinsicDimension (Fintype.card ι) δ prior.support+q ≤ K)
    (F : ℝ) :
    (Channel.outputLaw prior s)
      ({z | Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F} \
        picardSourceStartingSet prior s K F) ≤ ENNReal.ofReal (Real.exp (-q)) := by
  have h := measure_frobeniusGate_diff_sourceStartingSet_le prior hδ hs q F
  dsimp only at h
  have hSub : {z | Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F} \
      picardSourceStartingSet prior s K F ⊆
    {z | Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F} \
      picardSourceStartingSet prior s
        (16*Channel.intrinsicDimension (Fintype.card ι) δ prior.support+q) F := by
    intro z hz
    refine ⟨hz.1, fun hm => hz.2 ?_⟩
    exact ⟨hm.1.trans (Real.exp_le_exp.mpr hK), hm.2⟩
  refine (measure_mono hSub).trans ?_
  have h' := ENNReal.ofReal_le_ofReal h
  rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'

end SqrtDiffusion.Predictor.NovemberCausal

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

open SqrtDiffusion.Predictor.NovemberCausal

/-- The rejection event and retained seed failure are additive. The seed
term is integrated against the selected retained measure, not a restart. -/
theorem selected_rejection_or_retained_seed_failure_le
    {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    (M : Measure X) (ν : Measure V) [SFinite ν] (L : Measure (X × V))
    (initial retained : Set X) (budget δ : ℝ≥0∞)
    (hGate : L.restrict (retained ×ˢ univ) = (M.restrict retained).prod ν)
    (hReject : L ((initial \ retained) ×ˢ univ) ≤ budget)
    (bad : Set (X × V)) (hBad : MeasurableSet bad)
    (hSeed : ∀ᵐ z ∂M.restrict retained, ν (Prod.mk z ⁻¹' bad) ≤ δ) :
    L (((initial \ retained) ×ˢ univ) ∪ ((retained ×ˢ univ) ∩ bad)) ≤
      budget + δ*M retained := by
  apply (measure_union_le _ _).trans (add_le_add hReject ?_)
  rw [inter_comm, ← Measure.restrict_apply hBad, hGate, Measure.prod_apply hBad]
  exact (lintegral_mono_ae hSeed).trans_eq (by simp)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- On the selected Frobenius gate, the actual visit's full failure budget
is the sum of the intrinsic-channel P1 exception, the finite Picard
confidence estimate and the retained predictor-seed tail. The
retention event is Borel, and the visited level is read from the actual
seeded draw. No bound outside the Frobenius gate is asserted. -/
theorem analyticPanel_seededRound_failure_le_of_confidence_source
    {N J : ℕ} {SelectorSeed PredictorSeed Out : Type}
    [MeasurableSpace SelectorSeed] [MeasurableSpace PredictorSeed] [MeasurableSpace Out]
    (prior : Measure E) [IsProbabilityMeasure prior]
    {C₀ eta a b δ q : ℝ} (hC : 0 ≤ C₀)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C₀)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N)
    (hδ : 0 < δ) (hb : b ≤ -Real.log δ/2)
    (μ : Measure SelectorSeed) [IsProbabilityMeasure μ]
    (ν : Measure PredictorSeed) [IsProbabilityMeasure ν]
    (S : State N E × SelectorSeed → Level J) (hS : Measurable S)
    (predict : (State N E × Level J) × PredictorSeed → Out) (hPredict : Measurable predict)
    (pad : Draw J Out) (n : ℕ) (s : Site N) (hs : s.val < N) (j : Level J)
    (h γ L₀ conf : ℝ) (KPic : ℕ)
    {lev D κ f amp bLog Csp kbar : ℝ}
    (Psch : SelectedMargins.PaperSchedule f (160*κ) (1/32) (32*κ) amp bLog Csp)
    (hh : 0 < h) (hγ : 0 < γ) (hγₛ : γ ≤ 1/16)
    (hlev : 1 ≤ lev) (hlevD : lev ≤ 2*D) (hD : 1 ≤ D)
    (hκ : 1 ≤ κ) (hf : 1 ≤ f) (ha : 0 ≤ amp) (haf : amp ≤ 1/360)
    (hconf : 1 ≤ conf) (hL₀ : 1 ≤ L₀)
    (hl : (conf*L₀)*h*lev = Psch.step) (hd : (conf*L₀)*h*Real.sqrt D ≤ Psch.step)
    (hlog : Real.log (2+D) ≤ bLog*(Csp*(conf*L₀)))
    (hbar : 0 ≤ kbar) (hk : 32*κ ≤ kbar*conf)
    (hsp : 2*((5/4)*SelectedMargins.meshCoeff (1/32)*kbar+22) ≤ Csp)
    (hΘ : 16*Channel.intrinsicDimension (Fintype.card ι) δ prior.support+q ≤ κ*D)
    (bad : Set (E × PredictorSeed)) (hBad : MeasurableSet bad) (seedBudget : ℝ≥0∞) :
    let clock := uniformClock a b s
    let frobGate := {z | Real.sqrt (frobeniusSq (channelCovarianceMatrix prior clock z)) ≤ f*lev}
    let initial := picardSourceStartingSet prior clock (κ*D) (f*lev)
    let ℓ := Csp*(conf*L₀)
    let p := Psch.amp*ℓ
    let τ := min h (1/(p*D))
    let R := picardRetainedStart prior initial clock h γ τ p ℓ (KPic+1)
    let draw := seededRound S predict
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let P := analyticPanelGridLaw prior hC hm heta hab N
    let M := selectedStart (liveStart draw pad P T n s) (seededReadout μ S hS) s j
    let Lvisit := ((rawVisitLaw draw pad P T n s).restrict
      {v : E × (SelectorSeed × PredictorSeed) | (draw ((s,v.1),v.2)).1 = j}).map
      (fun v => (v.1,v.2.2))
    (∀ z ∈ R, ν (Prod.mk z ⁻¹' bad) ≤ seedBudget) →
    MeasurableSet R ∧ Lvisit.restrict (R ×ˢ univ) = (M.restrict R).prod ν ∧
      Lvisit (((frobGate \ R) ×ˢ univ) ∪ ((R ×ˢ univ) ∩ bad)) ≤
        ENNReal.ofReal (Real.exp (-q))+
          ((KPic+1:ℕ):ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (Real.exp (-ℓ/2))+
          seedBudget*M R := by
  dsimp only
  intro hSeed
  let clock := uniformClock a b s
  let frobGate : Set E :=
    {z | Real.sqrt (frobeniusSq (channelCovarianceMatrix prior clock z)) ≤ f*lev}
  let initial := picardSourceStartingSet prior clock (κ*D) (f*lev)
  let ℓ := Csp*(conf*L₀)
  let p := Psch.amp*ℓ
  let τ := min h (1/(p*D))
  let R := picardRetainedStart prior initial clock h γ τ p ℓ (KPic+1)
  let draw := seededRound S predict
  let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
  let P := analyticPanelGridLaw prior hC hm heta hab N
  let M := selectedStart (liveStart draw pad P T n s) (seededReadout μ S hS) s j
  let Lvisit := ((rawVisitLaw draw pad P T n s).restrict
    {v : E × (SelectorSeed × PredictorSeed) | (draw ((s,v.1),v.2)).1 = j}).map
    (fun v => (v.1,v.2.2))
  let Bp1 := ENNReal.ofReal (Real.exp (-q))
  let Bpic := ((KPic+1:ℕ):ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (Real.exp (-ℓ/2))
  change MeasurableSet R ∧ Lvisit.restrict (R ×ˢ univ) = (M.restrict R).prod ν ∧
    Lvisit (((frobGate \ R) ×ˢ univ) ∪ ((R ×ˢ univ) ∩ bad)) ≤
      Bp1+Bpic+seedBudget*M R
  have hDraw : Measurable draw := measurable_seededRound S predict hS hPredict
  have hκD : 1 ≤ κ*D := one_le_mul_of_one_le_of_one_le hκ hD
  have haK : 2*amp^2 ≤ 32*κ := by
    have ha2 : amp^2 ≤ (1/360 : ℝ)^2 := (sq_le_sq₀ ha (by norm_num)).2 haf
    linarith only [ha2,hκ]
  have hCsp1 : 1 ≤ Csp := by
    have hz : 0 ≤ (5/4)*SelectedMargins.meshCoeff (1/32)*kbar := by
      unfold SelectedMargins.meshCoeff; positivity
    linarith only [hz,hsp]
  have hL₁ : 1 ≤ conf*L₀ := one_le_mul_of_one_le_of_one_le hconf hL₀
  have hℓ : 1 ≤ ℓ := one_le_mul_of_one_le_of_one_le hCsp1 hL₁
  obtain ⟨hp,hmoment,hx,hxa⟩ := Psch.high_moment hℓ hlog
  obtain ⟨hStep,_,hτ,hτh,_⟩ := SelectedMargins.paper_schedules hh
    (show 0 < D by linarith only [hD]) (show 0 < conf*L₀ by positivity)
    (show 0 < Csp by linarith only [hCsp1]) Psch.amp_pos Psch.step_bound hl hd
  have hR : MeasurableSet R := by
    apply measurableSet_picardRetainedStart_of_selected_caps prior initial
      (measurableSet_picardSourceStartingSet prior clock (κ*D) (f*lev))
      clock h γ τ p ℓ (KPic+1) hp hh.le hγ hγₛ hτ hτh hlev hlevD hD hf
      (by positivity) (by positivity) ha haf haK (by norm_num) Psch.small hStep
      (by linarith only [hℓ]) hmoment hx hxa
    simpa only [mul_assoc] using
      picardStartingCaps_on_sourceStartingSet prior clock (F := f*lev) hκD
  have hGatePic : Lvisit.restrict (R ×ˢ univ) = (M.restrict R).prod ν ∧
      Lvisit ((initial \ R) ×ˢ univ) ≤ Bpic :=
    analyticPanel_selected_picardGate_of_confidence_source prior hC hm heta hab hN
      μ ν draw pad hDraw S hS n s hs j h γ L₀ conf KPic Psch hh hγ hγₛ hlev hlevD hD
      hκ hf ha haf hconf hL₀ hl hd hlog hbar hk hsp
  have hP1Nom : Channel.outputLaw prior clock (frobGate \ initial) ≤ Bp1 :=
    measure_frobeniusGate_diff_sourceStartingSet_le_of_threshold prior hδ
      ((uniformClock_mem hN hab s).2.trans hb) hΘ (f*lev)
  have hP1 : Lvisit ((frobGate \ initial) ×ˢ univ) ≤ Bp1 :=
    (analyticPanel_selected_gate_of_nominal_bound prior hC hm heta hab hN
      μ ν draw pad hDraw S hS n s hs j frobGate initial Bp1 hP1Nom).2
  have hReject : Lvisit ((frobGate \ R) ×ˢ univ) ≤ Bp1+Bpic := by
    have hSub : (frobGate \ R) ×ˢ (univ : Set PredictorSeed) ⊆
        ((frobGate \ initial) ×ˢ univ) ∪ ((initial \ R) ×ˢ univ) := by
      rintro ⟨z, v⟩ ⟨⟨hz, hr⟩, hv⟩
      by_cases hi : z ∈ initial
      · exact Or.inr ⟨⟨hi,hr⟩,hv⟩
      · exact Or.inl ⟨⟨hz,hi⟩,hv⟩
    exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add hP1 hGatePic.2))
  exact ⟨hR, hGatePic.1, selected_rejection_or_retained_seed_failure_le
    M ν Lvisit frobGate R (Bp1+Bpic) seedBudget hGatePic.1 hReject bad hBad
    (ae_restrict_of_forall_mem hR hSeed)⟩

end SqrtDiffusion.NovemberGridPadding.SinglePath
