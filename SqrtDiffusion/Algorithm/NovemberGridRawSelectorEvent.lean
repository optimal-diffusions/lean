import SqrtDiffusion.Algorithm.NovemberGridRawVisit

/-! One exceptional event on the exact path and shared tape, not separate
bad events for each candidate depth. The raw-visit law used to bound it
has the selector's actual pre-query seed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

variable {N J : ℕ} {Z A Ξ : Type} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]

def anyRawSelectorFail (draw : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (n : ℕ) (bad : Site N → Set (Z × Ξ)) : Set (Sample N Z Ξ) :=
  ⋃ s : Fin N, ⋃ i : Fin n, arrivedAt draw pad i.val s.castSucc ∩
    (fun v : Sample N Z Ξ => (v.1 s.castSucc,v.2 i.val)) ⁻¹' (bad s.castSucc)

theorem measurableSet_anyRawSelectorFail
    (draw : State N Z × Ξ → Draw J A) (pad : Draw J A) (hDraw : Measurable draw)
    (n : ℕ) (bad : Site N → Set (Z × Ξ)) (hBad : ∀ s, MeasurableSet (bad s)) :
    MeasurableSet (anyRawSelectorFail draw pad n bad) := by
  unfold anyRawSelectorFail
  apply MeasurableSet.iUnion
  intro s
  apply MeasurableSet.iUnion
  intro i
  have hf : Measurable (fun v : Sample N Z Ξ => (v.1 s.castSucc,v.2 i.val)) :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd)
  exact (measurableSet_arrivedAt draw pad hDraw _ _).inter (hf (hBad _))

omit [MeasurableSpace A] in
theorem measure_anyRawSelectorFail_le
    (draw : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (P : Measure (Path N Z)) (T : Measure (ℕ → Ξ)) (n : ℕ)
    (bad : Site N → Set (Z × Ξ)) (hBad : ∀ s, MeasurableSet (bad s)) :
    (P.prod T) (anyRawSelectorFail draw pad n bad) ≤
      ∑ s : Fin N, rawVisitLaw draw pad P T n s.castSucc (bad s.castSucc) := by
  unfold anyRawSelectorFail
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro s _
  apply (measure_iUnion_le _).trans
  unfold rawVisitLaw
  rw [Measure.sum_apply _ (hBad _)]
  apply ENNReal.tsum_le_tsum
  intro i
  have hf : Measurable (fun v : Sample N Z Ξ => (v.1 s.castSucc,v.2 i.val)) :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd)
  rw [Measure.map_apply hf (hBad _),Measure.restrict_apply (hf (hBad _)),inter_comm]

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ] in
theorem rawSelector_pass_of_notMem_anyRawSelectorFail
    (draw : State N Z × Ξ → Draw J A) (pad : Draw J A)
    {n i : ℕ} (hi : i < n) (bad : Site N → Set (Z × Ξ))
    (v : Sample N Z Ξ) (h : v ∉ anyRawSelectorFail draw pad n bad)
    (hLive : (siteRun draw pad v i).val < N) :
    (v.1 (siteRun draw pad v i),v.2 i) ∉ bad (siteRun draw pad v i) := by
  intro hBad
  apply h
  let s : Fin N := ⟨(siteRun draw pad v i).val,hLive⟩
  have hs : s.castSucc = siteRun draw pad v i := Fin.ext rfl
  apply mem_iUnion.mpr
  refine ⟨s,mem_iUnion.mpr ⟨⟨i,hi⟩,⟨?_,?_⟩⟩⟩
  · exact hs.symm
  · simpa only [mem_preimage,hs] using hBad

/-- The one-event probability is the sum over deterministic sites, not
over candidates, even though arrival itself is adaptive. -/
theorem analyticPanel_commonSelectorException_le
    {ι U : Type} [Fintype ι] [MeasurableSpace U] {q : ℕ}
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N)
    (ν : Measure U) [IsProbabilityMeasure ν]
    (draw : State N (EuclideanSpace ℝ ι) × ((Fin q → EuclideanSpace ℝ ι) × U) → Draw J A)
    (pad : Draw J A) (hDraw : Measurable draw) (n : ℕ)
    (bad : Site N → Set ((EuclideanSpace ℝ ι) × (Fin q → EuclideanSpace ℝ ι)))
    (hBad : ∀ s, MeasurableSet (bad s)) :
    let μ := GaussianSelector.probeLaw (ι := ι) q
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let P := analyticPanelGridLaw prior hC hm heta hab N
    (P.prod T) (anyRawSelectorFail draw pad n (fun s => (Prod.map id Prod.fst) ⁻¹' bad s)) ≤
      ∑ s : Fin N, ((Channel.outputLaw prior (uniformClock a b s.castSucc)).prod μ) (bad s.castSucc) := by
  dsimp only
  let μ := GaussianSelector.probeLaw (ι := ι) q
  let P := analyticPanelGridLaw prior hC hm heta hab N
  let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
  let gate : Site N → Set ((EuclideanSpace ℝ ι) × ((Fin q → EuclideanSpace ℝ ι) × U)) := fun s => (Prod.map id Prod.fst) ⁻¹' bad s
  have hGate : ∀ s, MeasurableSet (gate s) := fun s =>
    (hBad s).preimage (measurable_id.prodMap measurable_fst)
  refine (measure_anyRawSelectorFail_le draw pad P T n gate hGate).trans (Finset.sum_le_sum ?_)
  intro s _
  have hDom := analyticPanel_preSelectorBank_le_channel_prod prior hC hm heta hab hN ν
    draw pad hDraw n s.castSucc s.isLt
  change (rawVisitLaw draw pad P T n s.castSucc) ((Prod.map id Prod.fst) ⁻¹' bad s.castSucc) ≤ _
  rw [← Measure.map_apply (measurable_id.prodMap measurable_fst) (hBad s.castSucc)]
  exact hDom _

end SqrtDiffusion.NovemberGridPadding.SinglePath

