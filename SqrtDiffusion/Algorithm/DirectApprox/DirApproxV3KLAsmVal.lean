import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropNodeSlot
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLCertGood

/-!
# End-to-end assembly (v3, forward KL): the validation stage as a false acceptance event (defect D2/D5 of the v2 review)

`docs/implementation/T5-v3-assembly.md`, field `valFlag`.  In the v2 assembly the accuracy of the validation estimates was a field
`val_acc` outside a free event `valExc` of free mass `δval`.  Here the validation stage is treated exactly like the Picard node
stage (`DirApproxV3KLPropNodeSlot.lean`): the estimate at the validation node `(i, j)` is
`covarianceProbeEstimate field u a x (e^{u-s} m̂^cache) g` with `u = dirApproxValNode i j`, `x` the stored candidate `Z^P(u)`
(`dirApproxValPoint`) and the slot's own Gaussian `g`; its error is at most `dirKLNodeBound` (constants `kv`) outside the likelihood tail
event of probability `κ_p^{-p}`, under the localization and anchor conditions and the returned-error bound.

* `dirKLValFlag`: the false acceptance event at a validation slot (empty off the validation slots), `dirKL_slice_val_flag`: slice bound
  `κ_p^{-p}` at every history, `dirKL_union_valFlag_le`: union bound `μ(univ)·|validation slots|·κ_p^{-p}`;
* `dirKL_valNode_owner`, `dirKL_val_accuracy`: on a history with no validation flag and the side conditions, the estimate values
  `dirApproxV3GridValues` at *all* validation nodes (shared endpoints included, through the owner slot) are within
  `dirKLNodeBound` of the posterior mean at the validation point.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Defs

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (kv : DirKLNodeConsts)

/-- **The nominal point of the validation node `(i, j)`**: the stored candidate `Z^{[K_Pic]}` at the validation time (reads all the
Picard rounds). -/
def dirKLValNominal (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι) (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    EuclideanSpace ℝ ι :=
  dirApproxValPoint hJ hNv s h z (dirApproxV3Cache score s z)
    (dirApproxV3VStoredBefore P hJ s h score z sd.toV3 P.K) i j

/-- The anchor of the validation estimate: the rescaled cache `e^{u-s} m̂_s^cache`. -/
def dirKLValAnchor (z : EuclideanSpace ℝ ι) (i : Fin P.J) (j : Fin (P.Nval + 1)) : EuclideanSpace ℝ ι :=
  Real.exp (dirApproxValNode hNv s h i j - s) • dirApproxV3Cache score s z

/-- **The posterior mean estimate at the validation node `(i, j)` with the slot's own draw `g`.** -/
def dirKLValEst (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι) (i : Fin P.J) (j : Fin (P.Nval + 1))
    (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Tests.covarianceProbeEstimate (Oracle.normalizedField score) (dirApproxValNode hNv s h i j) P.a
    (dirKLValNominal P hJ hNv s h score z sd i j) (dirKLValAnchor P hNv s h score z i j) g

/-- The conclusion at the validation node: the estimate error is at most `dirKLNodeBound` (constants `kv`). -/
def dirKLValConclSet (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :=
  {q | ‖dirKLValEst P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j (q.2 (.validation i j)) -
      Channel.posteriorMean prior (dirApproxValNode hNv s h i j)
        (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)‖ ≤
    dirKLNodeBound prior P kv (dirApproxValNode hNv s h i j)
      (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)}

/-- The side condition at the validation node `(i, j)` (the localization, the anchor accuracy and the returned-error bound). -/
def dirKLValSideSet (i : Fin P.J) (j : Fin (P.Nval + 1)) : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :=
  {q | DirKLNodeSide prior P kv (Oracle.normalizedField score) (dirApproxValNode hNv s h i j)
    (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)
    (dirKLValAnchor P hNv s h score q.1 i j) (q.2 (.validation i j))}

/-- **The false acceptance events of the validation stage** (empty off the validation slots). -/
def dirKLValFlag : DirApproxV3KLSlot P → Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
  | .validation i j => dirKLValSideSet prior P hJ hNv s h score kv i j ∩ (dirKLValConclSet prior P hJ hNv s h score kv i j)ᶜ
  | _ => ∅

variable {P}

theorem dirKL_node_lt_validation (k : Fin P.K) (a b : Fin P.J) (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    (.node k a b : DirApproxV3KLSlot P) < .validation i j := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

/-- Two flat seed families that agree strictly before the validation slot give the same stored candidate. -/
theorem dirKLValNominal_flat_congr {f f' : DirApproxV3KLFlat P ι} (z : EuclideanSpace ℝ ι) (i : Fin P.J)
    (j : Fin (P.Nval + 1)) (hff : ∀ u, u < (.validation i j : DirApproxV3KLSlot P) → f u = f' u) :
    dirKLValNominal P hJ hNv s h score z (dirApproxV3KLToSeeds f) i j =
      dirKLValNominal P hJ hNv s h score z (dirApproxV3KLToSeeds f') i j := by
  unfold dirKLValNominal
  rw [dirApproxV3VStoredBefore_congr P hJ s h score z _ _ P.K]
  intro j' hj'
  have hjk : j' < P.K := hj'
  exact dirApproxV3KL_toSeeds_rounds_congr P f f' ⟨j', hjk⟩
    (fun a b => hff _ (dirKL_node_lt_validation ⟨j', hjk⟩ a b i j))

variable (P)

/-- A false acceptance at the validation node `(i, i')`, with the draw of the slot replaced by `g`, lies in the tail event. -/
theorem dirKL_val_flag_subset' (i : Fin P.J) (i' : Fin (P.Nval + 1))
    (f : DirApproxV3KLFlat P ι) (z : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι)
    (hmem : (z, Function.update f (.validation i i' : DirApproxV3KLSlot P) g) ∈
      dirKLValFlag prior P hJ hNv s h score kv (.validation i i')) :
    g ∈ dirKLNodeBadOrEmpty prior P kv (dirApproxValNode hNv s h i i')
      (dirKLValNominal P hJ hNv s h score z (dirApproxV3KLToSeeds f) i i')
      (dirKLValAnchor P hNv s h score z i i') := by
  obtain ⟨hside, hncl⟩ := hmem
  set f' := Function.update f (.validation i i' : DirApproxV3KLSlot P) g with hf'
  have hbefore : ∀ u, u < (.validation i i' : DirApproxV3KLSlot P) → f u = f' u := fun u hu => by
    simp [hf', Function.update_of_ne hu.ne]
  have hx := dirKLValNominal_flat_congr hJ hNv s h score z i i' hbefore
  have hg : f' (.validation i i') = g := by simp [hf']
  have hside' : DirKLNodeSide prior P kv (Oracle.normalizedField score) (dirApproxValNode hNv s h i i')
      (dirKLValNominal P hJ hNv s h score z (dirApproxV3KLToSeeds f') i i')
      (dirKLValAnchor P hNv s h score z i i') g := by
    have h1 := hside
    change DirKLNodeSide prior P kv (Oracle.normalizedField score) (dirApproxValNode hNv s h i i')
      (dirKLValNominal P hJ hNv s h score z (dirApproxV3KLToSeeds f') i i')
      (dirKLValAnchor P hNv s h score z i i') (f' (.validation i i')) at h1
    rwa [hg] at h1
  have hncl' : ¬ ‖Tests.covarianceProbeEstimate (Oracle.normalizedField score) (dirApproxValNode hNv s h i i') P.a
      (dirKLValNominal P hJ hNv s h score z (dirApproxV3KLToSeeds f') i i')
      (dirKLValAnchor P hNv s h score z i i') g -
      Channel.posteriorMean prior (dirApproxValNode hNv s h i i')
        (dirKLValNominal P hJ hNv s h score z (dirApproxV3KLToSeeds f') i i')‖ ≤
      dirKLNodeBound prior P kv (dirApproxValNode hNv s h i i')
        (dirKLValNominal P hJ hNv s h score z (dirApproxV3KLToSeeds f') i i') := by
    intro hc
    apply hncl
    simp only [dirKLValConclSet, Set.mem_ofPred_eq, dirKLValEst, hg]
    exact hc
  generalize dirKLValNominal P hJ hNv s h score z (dirApproxV3KLToSeeds f') i i' = x' at hside' hncl' hx
  subst hx
  exact dirKLNodeBadOrEmpty_of_mem hside'.1 hside'.2.1 (dirKL_node_flag_subset _ _ _ g hside' hncl')

/-- Slice at a validation slot: at most `κ_p^{-p}` at every history. -/
theorem dirKL_slice_val_flag (hG : DirKLNodeGuards P kv) (i : Fin P.J) (i' : Fin (P.Nval + 1))
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    approxAsmSlice (dirApproxV3KLLaw P ι) (.validation i i')
      (dirKLValFlag prior P hJ hNv s h score kv (.validation i i')) q ≤ ENNReal.ofReal kv.κp ^ (-kv.p) :=
  dirKL_slice_le_of_sound' P (.validation i i') _ q
    (dirKLNodeBadOrEmpty prior P kv (dirApproxValNode hNv s h i i')
      (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i i')
      (dirKLValAnchor P hNv s h score q.1 i i')) _
    (dirKLNodeBadOrEmpty_measure_le (prior := prior) hG _ _ _)
    (fun g hg => dirKL_val_flag_subset' prior P hJ hNv s h score kv i i' q.2 q.1 g hg)

end Defs

section ValUnion

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (kv : DirKLNodeConsts)

theorem dirKL_measurable_valNominal (hscore : Measurable (Function.uncurry score)) (i : Fin P.J)
    (j : Fin (P.Nval + 1)) :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
      dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j) := by
  have hsd := dirApproxV3KL_seedsMeasurable_prod (P := P) (ι := ι)
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  unfold dirKLValNominal dirApproxValPoint
  exact measurable_coarseStoredEval hJ s h (dirApproxValNode hNv s h i j) measurable_fst hc
    (dirApproxV3Measurable_storedRecurrence score hscore hJ s h P.a measurable_fst hc
      (g := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => (dirApproxV3KLToSeeds q.2).toV3.rounds)
      (fun k i j => hsd.rounds k i j) P.K)

theorem dirKL_measurable_valAnchor (hscore : Measurable (Function.uncurry score)) (i : Fin P.J)
    (j : Fin (P.Nval + 1)) :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => dirKLValAnchor P hNv s h score q.1 i j) :=
  (dirKL_measurable_cache P s score hscore).const_smul (Real.exp (dirApproxValNode hNv s h i j - s))

theorem dirKL_measurableSet_valFlag (hscore : Measurable (Function.uncurry score)) (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLValFlag prior P hJ hNv s h score kv σ) := by
  cases σ with
  | validation i j =>
    have hx := dirKL_measurable_valNominal P hJ hNv s h score hscore i j
    have hβ := dirKL_measurable_valAnchor P hNv s h score hscore i j
    have hg : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => q.2 (.validation i j)) :=
      (measurable_pi_apply (.validation i j : DirApproxV3KLSlot P)).comp measurable_snd
    have hf : Measurable (Oracle.normalizedField score (dirApproxValNode hNv s h i j + Real.log (Oracle.queryScale P.a))) :=
      (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk measurable_id)
    have hm : Measurable (Channel.posteriorMean prior (dirApproxValNode hNv s h i j + Real.log (Oracle.queryScale P.a))) :=
      (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
    have hest := Tests.measurable_covarianceHistoryProbeEstimate (Oracle.normalizedField score)
      (dirApproxValNode hNv s h i j) P.a _ _ _ hx hβ hg hf
    have hmean := RetainedComparison.approxAsm_measurable_posteriorMean prior (dirApproxValNode hNv s h i j) hx
    have hcov := RetainedComparison.approxAsm_measurable_covFrob prior (dirApproxValNode hNv s h i j) hx
    have hside : MeasurableSet (dirKLValSideSet prior P hJ hNv s h score kv i j) := by
      have : dirKLValSideSet prior P hJ hNv s h score kv i j =
          {q | PosteriorExpMoment prior (dirApproxValNode hNv s h i j)
              (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j) kv.c kv.K} ∩
          ({q | ‖dirKLValAnchor P hNv s h score q.1 i j - Channel.posteriorMean prior (dirApproxValNode hNv s h i j)
              (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)‖ ≤ kv.R} ∩
          {q | ‖Tests.covarianceProbeEstimate (Oracle.normalizedField score) (dirApproxValNode hNv s h i j) P.a
              (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)
              (dirKLValAnchor P hNv s h score q.1 i j) (q.2 (.validation i j)) -
            Tests.covarianceProbeEstimate (Channel.posteriorMean prior) (dirApproxValNode hNv s h i j) P.a
              (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)
              (dirKLValAnchor P hNv s h score q.1 i j) (q.2 (.validation i j))‖ ≤
                kv.cCov * Real.sqrt P.a * P.L}) := by
        ext q; rfl
      rw [this]
      exact (measurableSet_posteriorExpMoment_general prior _ kv.c kv.K hx).inter
        ((measurableSet_le (hβ.sub hmean).norm measurable_const).inter
          (measurableSet_le (hest.sub (Tests.measurable_covarianceHistoryProbeEstimate
            (Channel.posteriorMean prior) (dirApproxValNode hNv s h i j) P.a _ _ _ hx hβ hg hm)).norm
            measurable_const))
    have hconcl : MeasurableSet (dirKLValConclSet prior P hJ hNv s h score kv i j) := by
      unfold dirKLValConclSet dirKLNodeBound
      exact measurableSet_le (hest.sub hmean).norm
        (measurable_const.add (measurable_const.mul hcov))
    exact hside.inter hconcl.compl
  | cache => exact MeasurableSet.empty
  | startCov => exact MeasurableSet.empty
  | eulerCov l => exact MeasurableSet.empty
  | node k i j => exact MeasurableSet.empty
  | auxCov k p => exact MeasurableSet.empty

theorem dirKL_dependsThrough_valFlag (σ : DirApproxV3KLSlot P) :
    ApproxAsmDependsThrough σ (dirKLValFlag prior P hJ hNv s h score kv σ) := by
  intro z f f' hff
  cases σ with
  | validation i j =>
    have hg : f (.validation i j) = f' (.validation i j) := hff _ le_rfl
    have hx := dirKLValNominal_flat_congr hJ hNv s h score z i j (f := f) (f' := f') (fun u hu => hff u hu.le)
    have hest : ∀ g, dirKLValEst P hJ hNv s h score z (dirApproxV3KLToSeeds f) i j g =
        dirKLValEst P hJ hNv s h score z (dirApproxV3KLToSeeds f') i j g := fun g => by
      unfold dirKLValEst; rw [hx]
    simp only [dirKLValFlag, dirKLValSideSet, dirKLValConclSet, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, hg, hx,
      hest]
  | cache => simp [dirKLValFlag]
  | startCov => simp [dirKLValFlag]
  | eulerCov l => simp [dirKLValFlag]
  | node k i j => simp [dirKLValFlag]
  | auxCov k p => simp [dirKLValFlag]

/-- **Union bound over the validation slots.** -/
theorem dirKL_union_valFlag_le (hG : DirKLNodeGuards P kv) (hscore : Measurable (Function.uncurry score))
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    (μ.prod (dirApproxV3KLSeedLaw P ι))
        (⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLValFlag prior P hJ hNv s h score kv σ) ≤
      μ univ * ∑ σ : DirApproxV3KLSlot P, (match σ with
        | .validation _ _ => ENNReal.ofReal kv.κp ^ (-kv.p)
        | _ => 0) := by
  have hmain := approxAsm_union_fail_le (G := DirApproxV3KLFiber P ι) (dirApproxV3KLLaw P ι) μ (dirKLZeroFlat P)
    (dirApproxV3KLReach P hJ s h score) (dirKLValFlag prior P hJ hNv s h score kv)
    (fun σ => dirApproxV3KL_measurableSet_reach score hscore P hJ s h σ)
    (fun σ => dirKL_measurableSet_valFlag prior P hJ hNv s h score kv hscore σ)
    (fun σ => dirApproxV3KL_dependsBefore_reach P hJ s h score σ)
    (fun σ => dirKL_dependsThrough_valFlag prior P hJ hNv s h score kv σ)
    (fun σ => match σ with
        | .validation _ _ => ENNReal.ofReal kv.κp ^ (-kv.p)
        | _ => 0) (by
      intro σ q _
      cases σ with
      | validation i i' => exact dirKL_slice_val_flag prior P hJ hNv s h score kv hG i i' q
      | cache => simp [dirKLValFlag, approxAsmSlice]
      | startCov => simp [dirKLValFlag, approxAsmSlice]
      | eulerCov l => simp [dirKLValFlag, approxAsmSlice]
      | node k i j => simp [dirKLValFlag, approxAsmSlice]
      | auxCov k p => simp [dirKLValFlag, approxAsmSlice])
  refine hmain.trans ?_
  have hmass : ∀ A : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι),
      (μ.prod (dirApproxV3KLSeedLaw P ι)) A ≤ μ univ := fun A => by
    refine (measure_mono (subset_univ A)).trans ?_
    have := Measure.prod_prod (μ := μ) (ν := dirApproxV3KLSeedLaw P ι) univ univ
    rw [Set.univ_prod_univ, measure_univ (μ := dirApproxV3KLSeedLaw P ι), mul_one] at this
    exact this.le
  calc _ ≤ ∑ σ : DirApproxV3KLSlot P, (match σ with
        | .validation _ _ => ENNReal.ofReal kv.κp ^ (-kv.p)
        | _ => 0) * μ univ :=
        Finset.sum_le_sum fun σ _ => mul_le_mul' le_rfl (hmass _)
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

end ValUnion

end SqrtDiffusion.Algorithm.DirectApprox
