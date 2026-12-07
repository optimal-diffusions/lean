import SqrtDiffusion.Simulation.DriftEstimatorProperties

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace SqrtDiffusion.Simulation
attribute [local instance] Classical.propDecidable

/-- Zero extension of the source field, whose Borel hypothesis is only on `[0,h]`. -/
def driftZeroExtension (d : ℕ) (f : DriftFunction d) (h : ℝ) : DriftFunction d :=
  fun t z => if t ∈ Icc (0 : ℝ) h then f t z else 0

@[simp] lemma driftZeroExtension_eq {d : ℕ} (f : DriftFunction d) {h t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) h) (z : EuclideanSpace ℝ (Fin d)) :
    driftZeroExtension d f h t z = f t z := by simp [driftZeroExtension, ht]

lemma measurable_driftZeroExtension (d : ℕ) (f : DriftFunction d) (h : ℝ)
    (hf : Measurable (fun q : Icc (0 : ℝ) h × EuclideanSpace ℝ (Fin d) =>
      f q.1.val q.2)) : Measurable (Function.uncurry (driftZeroExtension d f h)) := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {q | q.1 ∈ Icc (0 : ℝ) h}
  apply measurable_of_restrict_of_restrict_compl (s := S)
    (measurableSet_Icc.preimage measurable_fst)
  · have hm : Measurable (fun q : S => ((⟨q.val.1, q.property⟩ : Icc (0 : ℝ) h), q.val.2)) :=
      ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    convert hf.comp hm using 1
    funext q
    exact driftZeroExtension_eq f q.property q.val.2
  · have heq : (Sᶜ).domRestrict (Function.uncurry (driftZeroExtension d f h)) =
        (fun _ : ↥(Sᶜ) => (0 : EuclideanSpace ℝ (Fin d))) := by
      funext q
      exact ite_eq_right q.property
    rw [heq]
    exact measurable_const

lemma driftZeroExtension_bound {d : ℕ} (f : DriftFunction d) {h β : ℝ}
    (hβ : 0 ≤ β) (hf : ∀ t ∈ Icc (0 : ℝ) h, ∀ z, ‖f t z‖ ≤ β) :
    ∀ t z, ‖driftZeroExtension d f h t z‖ ≤ β := by
  intro t z
  by_cases ht : t ∈ Icc (0 : ℝ) h
  · simpa only [driftZeroExtension_eq f ht] using hf t ht z
  · simpa [driftZeroExtension, ht] using hβ

lemma driftOrderFold_congr_sites {d n : ℕ} (f g : DriftFunction d)
    (q : RandomTimeBridgeOutput d n) (K : BridgeVectorSeed d (n+1))
    (hfg : ∀ j, f (q.1 j) (q.2 j) = g (q.1 j) (q.2 j)) (js : List (Fin n)) :
    driftOrderFold d n f q K js = driftOrderFold d n g q K js := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [driftOrderFold, driftQuery, hfg, ih]

lemma driftOrderEval_congr_sites {d n : ℕ} (f g : DriftFunction d) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (q : RandomTimeBridgeOutput d n)
    (hfg : ∀ j, f (q.1 j) (q.2 j) = g (q.1 j) (q.2 j)) :
    driftOrderEval d n f h x y q = driftOrderEval d n g h x y q := by
  simp only [driftOrderEval, driftOrderFold_congr_sites f g q _ hfg]

lemma driftFamilyFold_congr_sites {d r : ℕ} {ν : Fin r → ℕ} (f g : DriftFunction d)
    (h : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (q : SharedOrders d ν)
    (hfg : ∀ i j, f ((q i).1 j) ((q i).2 j) = g ((q i).1 j) ((q i).2 j))
    (is : List (Fin r)) :
    driftFamilyFold d ν f h x y q is = driftFamilyFold d ν g h x y q is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [driftFamilyFold, driftOrderEval_congr_sites f g h x y (q i) (hfg i), ih]

/-- Even the complete guarded record, including counts and traces, is unchanged. -/
theorem driftBaseEstimator_zeroExtension (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) (h : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (F : SharedOutput d ν) (s : SharedSeed d ν) :
    driftBaseEstimator d ν (driftZeroExtension d f h) h x F s =
      driftBaseEstimator d ν f h x F s := by
  by_cases hs : sharedValid d ν h s.2
  · have hfg : ∀ i j,
        driftZeroExtension d f h (((sharedBatch d ν h x F s).2 i).1 j)
          (((sharedBatch d ν h x F s).2 i).2 j) =
        f (((sharedBatch d ν h x F s).2 i).1 j) (((sharedBatch d ν h x F s).2 i).2 j) := by
      intro i j
      apply driftZeroExtension_eq
      exact Ioo_subset_Icc_self ((sharedBatch_times_mem_orderedTimes x F hs i).2 j)
    simp only [driftBaseEstimator, ite_eq_left hs,
      driftFamilyFold_congr_sites (driftZeroExtension d f h) f h x _ _ hfg]
  · simp only [driftBaseEstimator_of_invalid _ x F hs]

@[simp] theorem driftBaseTerm_zeroExtension (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) (h : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (F : SharedOutput d ν) (s : SharedSeed d ν) (i : Fin r) :
    driftBaseTerm d ν (driftZeroExtension d f h) h x F s i = driftBaseTerm d ν f h x F s i := by
  simp only [driftBaseTerm, driftBaseEstimator_zeroExtension]

/-- The actual term is Borel under precisely the source-domain hypothesis. -/
lemma measurable_driftBaseTerm_restricted (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) (h : ℝ)
    (hf : Measurable (fun q : Icc (0 : ℝ) h × EuclideanSpace ℝ (Fin d) =>
      f q.1.val q.2)) (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r) :
    Measurable (fun s => driftBaseTerm d ν f h x F s i) := by
  have hm : Measurable (fun s => driftBaseTerm d ν (driftZeroExtension d f h) h x F s i) :=
    measurable_driftBaseTerm d ν (driftZeroExtension d f h)
    (measurable_driftZeroExtension d f h hf) i measurable_const measurable_const
    measurable_const measurable_id
  simpa only [driftBaseTerm_zeroExtension] using hm

lemma measurable_driftBaseEstimator_statistic_restricted (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) (h : ℝ)
    (hf : Measurable (fun q : Icc (0 : ℝ) h × EuclideanSpace ℝ (Fin d) =>
      f q.1.val q.2)) (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) :
    Measurable (fun s => (driftBaseEstimator d ν f h x F s).2.2.1) := by
  have hm : Measurable (fun s => (driftBaseEstimator d ν (driftZeroExtension d f h) h x F s).2.2.1) :=
    measurable_driftBaseEstimator_statistic d ν (driftZeroExtension d f h)
    (measurable_driftZeroExtension d f h hf) measurable_const measurable_const
    measurable_const measurable_id
  simpa only [driftBaseEstimator_zeroExtension] using hm

end SqrtDiffusion.Simulation
