import SqrtDiffusion.Probability.FirstStopConsistency

/-!
# Absorbing kernels and first-stop history laws

The decision at prefix n is evaluated after coordinate n is observed. Once a
decision has triggered, the next coordinate is the designated absorber. The
law is identified with truncation of the original full history, retaining the
entire prefix through the first stop and a recoverable stop flag.
-/

open MeasureTheory ProbabilityTheory Finset Preorder

namespace SqrtDiffusion

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]

noncomputable def absorbingKernel (a : ∀ i, X i)
    (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool) (hσ : ∀ i, Measurable (σ i))
    (κ : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))) (n : ℕ) :
    Kernel (Π j : Iic n, X j) (X (n + 1)) := by
  classical
  exact Kernel.piecewise
    ((measurable_firstStopFlag (prefixDecisions σ n) (fun i ↦ hσ i))
      (measurableSet_singleton true))
    (Kernel.const _ (Measure.dirac (a (n + 1)))) (κ n)

instance absorbingKernel_isMarkovKernel (a : ∀ i, X i)
    (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool) (hσ : ∀ i, Measurable (σ i))
    (κ : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1)))
    [∀ i, IsMarkovKernel (κ i)] (n : ℕ) :
    IsMarkovKernel (absorbingKernel a σ hσ κ n) := by
  unfold absorbingKernel
  infer_instance

theorem absorbingKernel_apply (a : ∀ i, X i)
    (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool) (hσ : ∀ i, Measurable (σ i))
    (κ : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))) (n : ℕ)
    (x : Π j : Iic n, X j) :
    absorbingKernel a σ hσ κ n x =
      if firstStopFlag (prefixDecisions σ n) x = true then Measure.dirac (a (n + 1))
      else κ n x := by
  classical
  simp only [absorbingKernel, Kernel.piecewise_apply, Set.mem_preimage,
    Set.mem_singleton_iff, Kernel.const_apply]

/-- The kernel that appends one new observation to its full input history. -/
noncomputable def historyStep (κ : Kernel (Π j : Iic n, X j) (X (n + 1))) :
    Kernel (Π j : Iic n, X j) (Π j : Iic (n + 1), X j) :=
  (Kernel.id ×ₖ κ).map (fun p ↦ historyAppend n p.1 p.2)

theorem historyStep_apply (κ : Kernel (Π j : Iic n, X j) (X (n + 1)))
    [IsMarkovKernel κ] (x : Π j : Iic n, X j) :
    historyStep κ x = (κ x).map (historyAppend n x) := by
  rw [historyStep, Kernel.map_apply _ (measurable_historyAppend n), Kernel.prod_apply,
    Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map (measurable_historyAppend n) measurable_prodMk_left]
  rfl

theorem finiteHistoryLaw_succ_historyStep
    (μ : Measure (Π j : Iic 0, X j)) [IsProbabilityMeasure μ]
    (κ : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1)))
    [∀ i, IsMarkovKernel (κ i)] (n : ℕ) :
    finiteHistoryLaw μ κ (n + 1) = historyStep (κ n) ∘ₘ finiteHistoryLaw μ κ n := by
  let e := MeasurableEquiv.piSingleton (X := X) n
  let : IsMarkovKernel ((κ n).map e) := Kernel.IsMarkovKernel.map _ e.measurable
  rw [finiteHistoryLaw_succ, Measure.compProd_eq_comp_prod,
    Measure.map_comp _ _ (MeasurableEquiv.IicProdIoc n.le_succ).measurable]
  congr 1
  ext x : 1
  rw [Kernel.map_apply _ (MeasurableEquiv.IicProdIoc n.le_succ).measurable,
    Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map (MeasurableEquiv.IicProdIoc n.le_succ).measurable measurable_prodMk_left,
    Kernel.map_apply _ e.measurable,
    Measure.map_map ((MeasurableEquiv.IicProdIoc n.le_succ).measurable.comp
      measurable_prodMk_left) e.measurable, historyStep_apply]
  rfl

/-- Truncating one ordinary step equals taking one absorbing step from the truncated prefix. -/
theorem historyStep_map_truncate (a : ∀ i, X i)
    (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool) (hσ : ∀ i, Measurable (σ i))
    (κ : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1)))
    [∀ i, IsMarkovKernel (κ i)] (n : ℕ) :
    (historyStep (κ n)).map (truncateAtFirstStop a (prefixDecisions σ (n + 1))) =
      (historyStep (absorbingKernel a σ hσ κ n)).comap
        (truncateAtFirstStop a (prefixDecisions σ n))
        (measurable_truncateAtFirstStop a _ (fun i ↦ hσ i)) := by
  ext x : 1
  rw [Kernel.map_apply _ (measurable_truncateAtFirstStop a _ (fun i ↦ hσ i)),
    historyStep_apply, Measure.map_map (measurable_truncateAtFirstStop a _ (fun i ↦ hσ i))
      (measurable_historyAppend_left n _),
    Kernel.comap_apply, historyStep_apply, absorbingKernel_apply,
    firstStopFlag_truncateAtFirstStop]
  have heq : (truncateAtFirstStop a (prefixDecisions σ (n + 1))) ∘ historyAppend n x =
      fun y ↦ historyAppend n (truncateAtFirstStop a (prefixDecisions σ n) x)
        (if firstStopFlag (prefixDecisions σ n) x = true then a (n + 1) else y) :=
    funext fun y ↦ truncateAtFirstStop_historyAppend a σ n x y
  rw [heq]
  by_cases hs : firstStopFlag (prefixDecisions σ n) x = true
  · simp only [hs, ite_true, Measure.map_const, measure_univ, one_smul]
    rw [Measure.map_dirac' (measurable_historyAppend_left n _)]
  · simp only [ite_eq_right hs]
    rw [truncateAtFirstStop_eq_self_of_flag_false a _ x hs]

/-- Exact equality of the absorbing partial-trajectory law and first-stop truncation. -/
theorem finiteHistoryLaw_absorbingKernel (μ : Measure (Π j : Iic 0, X j))
    [IsProbabilityMeasure μ] (a : ∀ i, X i)
    (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool) (hσ : ∀ i, Measurable (σ i))
    (κ : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1)))
    [∀ i, IsMarkovKernel (κ i)] (n : ℕ) :
    finiteHistoryLaw μ (absorbingKernel a σ hσ κ) n =
      (finiteHistoryLaw μ κ n).map (truncateAtFirstStop a (prefixDecisions σ n)) := by
  induction n with
  | zero =>
    simp only [finiteHistoryLaw_zero]
    have heq : truncateAtFirstStop a (prefixDecisions σ 0) = id :=
      funext (truncateAtFirstStop_zero a _)
    rw [heq, Measure.map_id]
  | succ n ih =>
    rw [finiteHistoryLaw_succ_historyStep, ih, finiteHistoryLaw_succ_historyStep,
      Measure.map_comp _ _ (measurable_truncateAtFirstStop a _ (fun i ↦ hσ i)),
      historyStep_map_truncate]
    rw [← Measure.deterministic_comp_eq_map
      (measurable_truncateAtFirstStop a _ (fun i ↦ hσ i)),
      Measure.comp_assoc, Kernel.comp_deterministic_eq_comap]

/-- The equality already holds as a kernel from the initial history. -/
theorem partialTraj_absorbingKernel (a : ∀ i, X i)
    (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool) (hσ : ∀ i, Measurable (σ i))
    (κ : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1)))
    [∀ i, IsMarkovKernel (κ i)] (n : ℕ) :
    Kernel.partialTraj (absorbingKernel a σ hσ κ) 0 n =
      (Kernel.partialTraj κ 0 n).map (truncateAtFirstStop a (prefixDecisions σ n)) := by
  ext x : 1
  have h := finiteHistoryLaw_absorbingKernel (Measure.dirac x) a σ hσ κ n
  simpa only [finiteHistoryLaw, Measure.dirac_bind (Kernel.measurable _) x,
    Kernel.map_apply _ (measurable_truncateAtFirstStop a _ (fun i ↦ hσ i))] using h

@[simp]
theorem absorbingKernel_never (a : ∀ i, X i)
    (κ : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))) (n : ℕ) :
    absorbingKernel a (fun _ _ ↦ false) (fun _ ↦ measurable_const) κ n = κ n := by
  ext x : 1
  simp [absorbingKernel_apply]

end SqrtDiffusion
