import DiffusionLower.Revision20261203.PreprocessingCappedProgram
import DiffusionLower.Model.Measurability

/-! The manuscript's exact-score fresh-query obstruction. The lower
bound on the signed family is compared with the true original sampler's
conditional TV, paying only the genuine cap and fresh-request costs. -/

open MeasureTheory ProbabilityTheory SqrtDiffusion InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

variable {Ω T Ωf : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace Ωf]
  {N M d : ℕ}
local notation "S" => TrainingRunSeed N M d Ω
local notation "R" => TrainingRunState N M d Ω
local notation "Offline" => (Algorithm S (PositiveQuery d) (Euc d) T)
local notation "Online" => (Algorithm ((S × T) × Ωf) (PositiveQuery d) (Euc d) (Euc d))

theorem trueSignedScore_measurable (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (zPlus zMinus : Fin M → Euc d) (u : Euc M) (hu : ∀ i, |u i| ≤ B) :
    Measurable (trueSignedScore zPlus zMinus B u) := by
  let f := fun q : PositiveQuery d => (q.val,
    fun i => ⟪signedPairScoreRow zPlus zMinus B q.val i,u⟫)
  have hf : Measurable f := by
    apply measurable_subtype_coe.prodMk
    apply Measurable.of_eval
    intro i
    have hInner : Continuous (fun x : Euc M => ⟪x,u⟫) := by fun_prop
    exact hInner.measurable.comp ((signedPairScoreRow_measurable _ _ _ _).comp measurable_subtype_coe)
  have he : trueSignedScore zPlus zMinus B u =
      (fun p : Query d × (Option (Fin d) → ℝ) => signedPairScorePostprocess zPlus zMinus p.1 p.2) ∘ f := by
    funext q
    exact (signedPairScoreRows_exact hM zPlus zMinus hB q.val q.2 u hu).symm
  rw [he]
  exact (signedPairScorePostprocess_measurable _ _).comp hf

def trueTrainingSeed (zPlus zMinus : Fin M → Euc d) (B δ : ℝ) (noised : Bool)
    (u : Euc M) (s : R) : S :=
  (s.1.1.1,fun i => sampledPhysicalTraining zPlus zMinus B δ noised u (trainingRunTape s i))

theorem trueTrainingSeed_measurable (zPlus zMinus : Fin M → Euc d) (B δ : ℝ) (noised : Bool)
    (u : Euc M) : Measurable (trueTrainingSeed (N:=N) (Ω:=Ω) zPlus zMinus B δ noised u) := by
  apply (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
  apply Measurable.of_eval
  intro i
  have ht : Measurable (fun s : R => trainingRunTape s i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp
      (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  exact (sampledPhysicalTraining_measurable _ _ _ _ _ _).comp ht

private theorem fixedScore_count_measurable {Ψ Q Y O : Type*} [MeasurableSpace Ψ]
    [MeasurableSpace Q] [MeasurableSpace Y] [MeasurableSpace O]
    (A : Algorithm Ψ Q Y O) {f : Q → Y} (hf : Measurable f) :
    Measurable (A.queryCount f) := by
  classical
  apply Measurable.tsum
  intro i
  exact Measurable.ite (A.measurableSet_active' hf i) measurable_const measurable_const

def uncappedSignedOutput (A : Offline) (C : Online) (zPlus zMinus : Fin M → Euc d)
    (B δ : ℝ) (noised : Bool) (u : Euc M) (p : R × Ωf) : Euc d :=
  let s := trueTrainingSeed zPlus zMinus B δ noised u p.1
  let f := trueSignedScore zPlus zMinus B u
  C.result f ((s,A.result f s),p.2)

theorem uncappedSignedOutput_measurable (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (A : Offline) (C : Online) (zPlus zMinus : Fin M → Euc d)
    (δ : ℝ) (noised : Bool) (u : Euc M) (hu : ∀ i, |u i| ≤ B) :
    Measurable (uncappedSignedOutput A C zPlus zMinus B δ noised u) := by
  let s := trueTrainingSeed (N:=N) (Ω:=Ω) zPlus zMinus B δ noised u
  let hs := trueTrainingSeed_measurable (N:=N) (Ω:=Ω) zPlus zMinus B δ noised u
  let f := trueSignedScore zPlus zMinus B u
  let hf := trueSignedScore_measurable hM hB zPlus zMinus u hu
  exact (C.measurable_result' hf).comp ((hs.comp measurable_fst).prodMk
    ((A.measurable_result' hf).comp (hs.comp measurable_fst)) |>.prodMk measurable_snd)

def exactFamilySavedKernel (A : Offline) (C : Online) (zPlus zMinus : Fin M → Euc d)
    (B δ : ℝ) (noised : Bool) (u : Euc M) (μ : Measure Ωf) : Kernel R (Euc d) :=
  (Kernel.id ×ₖ Kernel.const R μ).map (uncappedSignedOutput A C zPlus zMinus B δ noised u)

theorem exactFamilySavedKernel_markov (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (A : Offline) (C : Online) (zPlus zMinus : Fin M → Euc d)
    (δ : ℝ) (noised : Bool) (u : Euc M) (hu : ∀ i, |u i| ≤ B)
    (μ : Measure Ωf) [IsProbabilityMeasure μ] :
    IsMarkovKernel (exactFamilySavedKernel A C zPlus zMinus B δ noised u μ) :=
  Kernel.IsMarkovKernel.map _ (uncappedSignedOutput_measurable hM hB A C zPlus zMinus δ noised u hu)

def exactFamilyOfflineCost (A : Offline) (zPlus zMinus : Fin M → Euc d)
    (B δ : ℝ) (noised : Bool) (u : Euc M) (p : R) : ℝ≥0∞ :=
  A.queryCount (trueSignedScore zPlus zMinus B u) (trueTrainingSeed zPlus zMinus B δ noised u p)

def exactFamilyFreshCost (A : Offline) (C : Online) (zPlus zMinus : Fin M → Euc d)
    (B δ : ℝ) (noised : Bool) (u : Euc M) (p : R × Ωf) : ℝ≥0∞ :=
  let s := trueTrainingSeed zPlus zMinus B δ noised u p.1
  let f := trueSignedScore zPlus zMinus B u
  C.queryCount f ((s,A.result f s),p.2)

theorem exactFamilyOfflineCost_measurable (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (A : Offline) (zPlus zMinus : Fin M → Euc d) (δ : ℝ) (noised : Bool) (u : Euc M)
    (hu : ∀ i, |u i| ≤ B) :
    Measurable (exactFamilyOfflineCost A zPlus zMinus B δ noised u) :=
  (fixedScore_count_measurable A (trueSignedScore_measurable hM hB zPlus zMinus u hu)).comp
    (trueTrainingSeed_measurable zPlus zMinus B δ noised u)

theorem exactFamilyFreshCost_measurable (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (A : Offline) (C : Online) (zPlus zMinus : Fin M → Euc d)
    (δ : ℝ) (noised : Bool) (u : Euc M) (hu : ∀ i, |u i| ≤ B) :
    Measurable (exactFamilyFreshCost A C zPlus zMinus B δ noised u) := by
  let hs := trueTrainingSeed_measurable (N:=N) (Ω:=Ω) zPlus zMinus B δ noised u
  let hf := trueSignedScore_measurable hM hB zPlus zMinus u hu
  exact (fixedScore_count_measurable C hf).comp ((hs.comp measurable_fst).prodMk
    ((A.measurable_result' hf).comp (hs.comp measurable_fst)) |>.prodMk measurable_snd)

/-- Precise capped comparison with the actual two-stage original score
sampler. The TV loss is evaluated with the realized data and saved information
fixed, before averaging. The actual fresh count—not a reference count—appears
on the right. The small decoder term is kept explicit. -/
theorem exact_score_fresh_query_floor (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (hBox : ENNReal.ofReal (Real.exp (-(M:ℝ)/32)) ≤ (stdGaussian (Euc M)) (gaussianCoordinateBox B))
    (A : Offline) (C : Online) (zPlus zMinus : Fin M → Euc d) (j₀ : Fin M × Bool)
    {δ : ℝ} (hδ : 0 < δ) (noised : Bool)
    (hSep : ∀ i j, i ≠ j → δ*d ≤ ‖signedLabeledCenter zPlus zMinus i -
      signedLabeledCenter zPlus zMinus j‖^2)
    (ν : Measure R) [IsProbabilityMeasure ν] (μ : Measure Ωf) [IsProbabilityMeasure μ]
    (hN : 8*N ≤ M) (hJ : 8*(d+1) ≤ M)
    {P q τ : ℝ≥0∞}
    (hP : ∀ u : Euc M, (∀ i, |u i| ≤ B) →
      (∫⁻ s, exactFamilyOfflineCost A zPlus zMinus B δ noised u s ∂ν) ≤ P)
    (hq : ∀ u : Euc M, (∀ i, |u i| ≤ B) →
      (∫⁻ p, exactFamilyFreshCost A C zPlus zMinus B δ noised u p ∂ν.prod μ) ≤ q)
    (hTV : ∀ u : Euc M, ∀ hu : ∀ i, |u i| ≤ B,
      let _ := signedPair_probability hM zPlus zMinus hB u.ofLp hu
      let _ := isProbabilityMeasure_smoothed (signedPairPrior zPlus zMinus B u.ofLp) δ
      let _ := exactFamilySavedKernel_markov hM hB A C zPlus zMinus δ noised u hu μ
      (∫⁻ s, ENNReal.ofReal (totalVariationDistance (smoothed (signedPairPrior zPlus zMinus B u.ofLp) δ)
        (exactFamilySavedKernel A C zPlus zMinus B δ noised u μ s)) ∂ν) ≤ τ) :
    ENNReal.ofReal (1/(128*B) - (2*M:ℝ)*Real.exp (-(d:ℝ)/8)) *
      (1-ENNReal.ofReal (Real.exp (-(M:ℝ)/32))) ≤ τ+P/(exactScoreOfflineCap M d:ℝ≥0∞)+q := by
  classical
  let J := exactScoreOfflineCap M d
  let steps := actualCappedSchedule A zPlus zMinus B δ noised J
  let n := steps.length
  let L := scalarScheduleProgram steps
  let K := actualCappedKernel (M:=M) A C 0 J n μ
  let _ := actualCappedKernel_markov (M:=M) A C 0 J n μ
  have hN' : 4*n ≤ M := by
    change 4*(actualCappedSchedule A zPlus zMinus B δ noised J).length ≤ M
    rw [actualCappedSchedule_length]
    exact exactScoreCap_measurement_budget M N d hN
  have hJp : 0 < J := exactScoreOfflineCap_positive hJ
  apply signedFamily_uniform_capped_TV_necessary hM hN' L ν hB hBox zPlus zMinus j₀ hδ hSep K
  intro u hu
  let _ := signedPair_probability hM zPlus zMinus hB u.ofLp hu
  let target := smoothed (signedPairPrior zPlus zMinus B u.ofLp) δ
  let _ := isProbabilityMeasure_smoothed (signedPairPrior zPlus zMinus B u.ofLp) δ
  let old := uncappedSignedOutput A C zPlus zMinus B δ noised u
  let capped := fun p : R × Ωf => cappedFirstFresh A C 0 (L.runStage p.1 u n).val.1.1 p.2 J
  have hOld := uncappedSignedOutput_measurable hM hB A C zPlus zMinus δ noised u hu
  have hRun : Measurable (fun p : R × Ωf => (L.runStage p.1 u n).val.1.1) := by
    have hh : Measurable (fun p : R × Ωf => L.runStage p.1 u n) :=
      (L.measurable_runStage n).comp (measurable_fst.prodMk measurable_const)
    exact measurable_fst.comp (measurable_fst.comp hh.subtype_coe)
  have hCapped : Measurable capped :=
    (cappedFirstFresh_measurable A C 0 J).comp (hRun.prodMk measurable_snd)
  let off := exactFamilyOfflineCost A zPlus zMinus B δ noised u
  let online := exactFamilyFreshCost A C zPlus zMinus B δ noised u
  have hAgree : ∀ s ω, off s < (J:ℝ≥0∞) → online (s,ω)<1 → old (s,ω)=capped (s,ω) := by
    intro s ω ho hf
    let seed := trueTrainingSeed zPlus zMinus B δ noised u s
    let f := trueSignedScore zPlus zMinus B u
    have hOff : A.Halts f seed := by
      by_contra! h
      change A.queryCount f seed < _ at ho
      rw [A.queryCount_eq_top_of_not_halts h] at ho
      exact (not_lt_of_ge le_top) ho
    have hJ' : A.haltTime f seed ≤ J := by
      change A.queryCount f seed < _ at ho
      rw [A.queryCount_eq_haltTime hOff] at ho
      exact Nat.le_of_lt (by exact_mod_cast ho)
    let r := (L.runStage s u n).val.1
    have hr : r = steps.foldl (fun s t => t.run u s) s := by
      change (L.runStage s u n).val.1 = _
      rw [AdaptiveLinearProgram.runStage_public_state]
      exact scalarScheduleProgram_final steps u s
    have hTr : r.1.1=seed ∧ offlineTranscriptAt r.1 J=A.transcript f seed J := by
      rw [hr]
      exact actualCappedSchedule_exact_data_transcript hM hB A zPlus zMinus δ noised u hu J s
    change C.result f ((seed,A.result f seed),ω) = cappedFirstFresh A C 0 r.1 ω J
    have h0 : A.Halts f r.1.1 := hTr.1.symm ▸ hOff
    have h1 : A.haltTime f r.1.1 ≤ J := hTr.1.symm ▸ hJ'
    have h2 : offlineTranscriptAt r.1 J = A.transcript f r.1.1 J := hTr.1.symm ▸ hTr.2
    have h3 : C.queryCount f ((r.1.1,A.result f r.1.1),ω)<1 := hTr.1.symm ▸ hf
    rw [cappedFirstFresh_agrees_if_no_fresh_request A C 0 r.1 ω J f h0 h1 h2 h3,hTr.1]
  let capKernel := (Kernel.id ×ₖ Kernel.const R μ).map capped
  let _ := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ Kernel.const R μ) hCapped
  have hUpper := capped_preprocessing_conditional_tv ν μ target old capped hOld hCapped off
    (exactFamilyOfflineCost_measurable hM hB A zPlus zMinus δ noised u hu) online
    (exactFamilyFreshCost_measurable hM hB A C zPlus zMinus δ noised u hu)
    (by exact_mod_cast hJp.ne') (ENNReal.natCast_ne_top J) (hP u hu) (hq u hu) hAgree (hTV u hu)
  have hk (s : R) : K (L.runStage s u n)=capKernel s := by
    rw [actualCappedKernel_apply]
    rw [Kernel.map_apply _ hCapped,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
      Measure.dirac_prod,Measure.map_map hCapped measurable_prodMk_left]
    rfl
  have hTVTrust (s : R) :
      signedFamilyConditionalTV hM hB zPlus zMinus δ K (L.runStage s u n,u) =
        ENNReal.ofReal (totalVariationDistance target (capKernel s)) := by
    rw [signedFamilyConditionalTV,dite_eq_left hu]
    have h (μ₀ μ₁ : Measure (Euc d)) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (he : μ₀=μ₁) :
        totalVariationDistance target μ₀=totalVariationDistance target μ₁ := by subst μ₁; rfl
    exact congrArg ENNReal.ofReal (h _ _ (hk s))
  simp_rw [hTVTrust]
  exact hUpper

end
end DiffusionLower.Revision20261203
