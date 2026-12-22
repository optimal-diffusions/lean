import DiffusionLower.Revision20261203.PreprocessingAmbientCommonRisk

/-! The exact two-phase program on the actual ambient pair. A common
complete field leads to exactly the same stored state and fresh kernel
on matched data. The measured accuracy is TV or ordinary Hellinger. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 5500000

variable {d N : ℕ} {δ esc β h : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

def ambientConditionalOutputKernel
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) S)
    (F : Algorithm ((PairData d N × S) × Λ) (PositiveQuery d) (Euc d) (Euc d))
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (s : Field d)
    (hs : Measurable (Function.uncurry s)) : Kernel (PairData d N × Ω) (Euc d) := by
  let o := fun q : PositiveQuery d => s q.val.1 q.val.2
  have ho : Measurable o := hs.comp measurable_subtype_coe
  let g : (PairData d N × Ω) × Λ → Euc d :=
    fun x => F.result o ((x.1.1,A.result o x.1),x.2)
  have hA : Measurable (fun x : PairData d N × Ω => A.result o x) := A.measurable_result' ho
  have hF : Measurable (fun x : (PairData d N × S) × Λ => F.result o x) := F.measurable_result' ho
  have hg : Measurable g := hF.comp (((measurable_fst.prodMk hA).comp measurable_fst).prodMk measurable_snd)
  refine ⟨ambientConditionalOutput A F fresh s,Measure.measurable_of_measurable_coe _ ?_⟩
  intro T hT
  have hG := measurable_measure_prodMk_left (ν:=fresh) (hg hT)
  have he (x : PairData d N × Ω) :
      ambientConditionalOutput A F fresh s x T = fresh (Prod.mk x ⁻¹' (g ⁻¹' T)) :=
    Measure.map_apply (hg.comp measurable_prodMk_left) hT
  simp_rw [he]
  exact hG

instance ambientConditionalOutputKernel_markov
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) S)
    (F : Algorithm ((PairData d N × S) × Λ) (PositiveQuery d) (Euc d) (Euc d))
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (s : Field d)
    (hs : Measurable (Function.uncurry s)) : IsMarkovKernel (ambientConditionalOutputKernel A F fresh s hs) :=
  ⟨ambientConditionalOutput_probability A F fresh s hs⟩

def ambientConditionalLoss (useH : Bool)
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) S)
    (F : Algorithm ((PairData d N × S) × Λ) (PositiveQuery d) (Euc d) (Euc d))
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (I : Input d d δ esc)
    (x : PairData d N × Ω) : ℝ :=
  let K := ambientConditionalOutputKernel A F fresh I.field I.field_ok.1
  let _ : IsMarkovKernel K := ambientConditionalOutputKernel_markov A F fresh I.field I.field_ok.1
  if useH then sqrt (squaredHellinger I.target (K x)) else totalVariationDistance I.target (K x)

theorem ambientConditionalLoss_integrable (useH : Bool)
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) S)
    (F : Algorithm ((PairData d N × S) × Λ) (PositiveQuery d) (Euc d) (Euc d))
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (I : Input d d δ esc)
    (μ : Measure (PairData d N × Ω)) [IsFiniteMeasure μ] :
    Integrable (ambientConditionalLoss useH A F fresh I) μ := by
  let P : Kernel (PairData d N × Ω) (Euc d) := Kernel.const _ I.target
  let Q := ambientConditionalOutputKernel A F fresh I.field I.field_ok.1
  let _ : IsMarkovKernel Q := ambientConditionalOutputKernel_markov A F fresh I.field I.field_ok.1
  cases useH
  · exact integrable_conditional_TV_kernel μ P Q
  · exact integrable_conditional_ordinary_Hellinger_kernel μ P Q

theorem actual_ambient_tiny_conditional_accuracy_incompatible
    (useH : Bool)
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) S)
    (F : Algorithm ((PairData d N × S) × Λ) (PositiveQuery d) (Euc d) (Euc d))
    (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1)
    (hβ0 : 0<β) (hβ : β≤exp (-64)) (hβ1 : β≤1/4)
    (hh : 0≤h) (hh1 : h≤1)
    (hErr : 5*h^2*(β/log (sqrt (d/(2*β))/(4*sqrt δ*log (1/β))))≤esc^2)
    (kind : TrainingKind) (hSmall : (N:ℝ)*(h*β)≤1/2) {α : ℝ} (hα : 0≤α)
    (hSep : 4*α<(if useH then h*sqrt β/(6*sqrt 3) else h*β/3))
    (hAcc : ∀ I : Input d d δ esc, I∈revisedBothScoresClass d d δ esc 3072 →
      (∫ x, ambientConditionalLoss useH A F fresh I x
        ∂((Measure.pi (fun _ : Fin N => diffusionObservation kind δ I.prior)).prod offline))≤α) :
    False := by
  let W := ambient_manuscript_input_pair hd hδ hδ1 hβ0 hβ hβ1 hh hh1 hErr
  let u := ambientConditionalLoss useH A F fresh W.P
  let v := ambientConditionalLoss useH A F fresh W.Q
  have hNonneg (I : Input d d δ esc) (x : PairData d N × Ω) :
      0≤ambientConditionalLoss useH A F fresh I x := by
    let P := ambientConditionalOutputKernel A F fresh I.field I.field_ok.1
    let _ : IsMarkovKernel P := ambientConditionalOutputKernel_markov A F fresh I.field I.field_ok.1
    cases useH
    · change 0≤totalVariationDistance I.target (P x)
      exact totalVariationDistance_nonneg _ _
    · change 0≤sqrt (squaredHellinger I.target (P x))
      exact sqrt_nonneg _
  have hMatch (x : PairData d N × Ω) :
      (if useH then h*sqrt β/(6*sqrt 3) else h*β/3)≤u x+v x := by
    let P := ambientConditionalOutputKernel A F fresh W.P.field W.P.field_ok.1
    let Q := ambientConditionalOutputKernel A F fresh W.Q.field W.Q.field_ok.1
    let _ : IsMarkovKernel P := ambientConditionalOutputKernel_markov A F fresh W.P.field W.P.field_ok.1
    let _ : IsMarkovKernel Q := ambientConditionalOutputKernel_markov A F fresh W.Q.field W.Q.field_ok.1
    have hEq : (Q x : Measure (Euc d))=P x := by
      change ambientConditionalOutput A F fresh W.Q.field x=ambientConditionalOutput A F fresh W.P.field x
      rw [W.same]
    have switch (R T : Measure (Euc d)) [IsProbabilityMeasure R] [IsProbabilityMeasure T]
        (he : T=R) (I : Input d d δ esc) :
        (if useH then sqrt (squaredHellinger I.target T) else totalVariationDistance I.target T)=
        (if useH then sqrt (squaredHellinger I.target R) else totalVariationDistance I.target R) := by
      subst T
      rfl
    change _ ≤ (if useH then sqrt (squaredHellinger W.P.target (P x)) else totalVariationDistance W.P.target (P x))+
      (if useH then sqrt (squaredHellinger W.Q.target (Q x)) else totalVariationDistance W.Q.target (Q x))
    rw [switch (P x) (Q x) hEq W.Q]
    cases useH
    · exact ambient_pair_event_TV_common_lower W (P x)
    · exact ambient_pair_event_H_common_lower W hβ0 hh (P x)
  exact checked_ambient_pair_tiny_conditional_incompatible hd hδ hδ1 hβ0 hβ hβ1 hh hh1 hErr kind offline
    hSmall u v (hNonneg W.P) (hNonneg W.Q) hα hSep hMatch
    (ambientConditionalLoss_integrable useH A F fresh W.P _)
    (ambientConditionalLoss_integrable useH A F fresh W.Q _)
    (hAcc W.P W.bothP) (hAcc W.Q W.bothQ)

end
end DiffusionLower.Revision20261203
