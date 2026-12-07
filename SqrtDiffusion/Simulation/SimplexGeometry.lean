import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The finite-coordinate ordered time simplex

The initial gap has exponent zero. The weight uses precisely the n forward
increments, including the final increment to the horizon.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace SqrtDiffusion.Simulation

/-- Ordinary ordered time coordinates, strictly inside the horizon. -/
def orderedTimes (n : ℕ) (h : ℝ) : Set (Fin n → ℝ) :=
  {t | StrictMono t ∧ ∀ j, 0 < t j ∧ t j < h}

/-- The next coordinate, with the horizon appended as coordinate n. -/
def nextTime (n : ℕ) (h : ℝ) (t : Fin n → ℝ) (j : Fin n) : ℝ :=
  (Fin.snoc t h : Fin (n+1) → ℝ) j.succ

/-- Source gap Delta_(j+1), in zero-based coordinates. -/
def forwardGap (n : ℕ) (h : ℝ) (t : Fin n → ℝ) (j : Fin n) : ℝ :=
  nextTime n h t j - t j

/-- No power of the initial gap is included. -/
def simplexWeight (n : ℕ) (h : ℝ) (t : Fin n → ℝ) : ℝ :=
  ∏ j, (Real.sqrt (forwardGap n h t j))⁻¹

lemma measurableSet_orderedTimes (n : ℕ) (h : ℝ) : MeasurableSet (orderedTimes n h) := by
  unfold orderedTimes StrictMono
  simp only [ofPred_and, ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i)
        (measurable_pi_apply j)
  · exact MeasurableSet.iInter fun j =>
      (measurableSet_lt measurable_const (measurable_pi_apply j)).inter
      (measurableSet_lt (measurable_pi_apply j) measurable_const)

lemma nextTime_eq (n : ℕ) (h : ℝ) (t : Fin n → ℝ) (j : Fin n) :
    nextTime n h t j = if hj : j.val + 1 < n then t ⟨j.val + 1,hj⟩ else h := by
  simp only [nextTime, Fin.snoc, Fin.val_succ]
  split_ifs <;> rfl

lemma nextTime_measurable (n : ℕ) (h : ℝ) (j : Fin n) :
    Measurable (fun t => nextTime n h t j) := by
  simp only [nextTime_eq]
  split_ifs <;> fun_prop

lemma forwardGap_measurable (n : ℕ) (h : ℝ) (j : Fin n) :
    Measurable (fun t => forwardGap n h t j) :=
  (nextTime_measurable n h j).sub (measurable_pi_apply j)

lemma simplexWeight_measurable (n : ℕ) (h : ℝ) : Measurable (simplexWeight n h) := by
  unfold simplexWeight
  exact Finset.measurable_prod _ fun j _ =>
    ((forwardGap_measurable n h j).sqrt).inv

lemma simplexWeight_nonneg (n : ℕ) (h : ℝ) (t : Fin n → ℝ) :
    0 ≤ simplexWeight n h t := by
  unfold simplexWeight
  exact Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)

lemma forwardGap_pos {n : ℕ} {h : ℝ} {t : Fin n → ℝ}
    (ht : t ∈ orderedTimes n h) (j : Fin n) : 0 < forwardGap n h t j := by
  unfold forwardGap
  rw [nextTime_eq]
  split_ifs with hj
  · exact sub_pos.mpr (ht.1 (show j < (⟨j.val + 1,hj⟩ : Fin n) from Nat.lt_succ_self _))
  · exact sub_pos.mpr (ht.2 j).2

lemma simplexWeight_pos {n : ℕ} {h : ℝ} {t : Fin n → ℝ}
    (ht : t ∈ orderedTimes n h) : 0 < simplexWeight n h t := by
  unfold simplexWeight
  exact Finset.prod_pos fun j _ => inv_pos.mpr (Real.sqrt_pos.mpr (forwardGap_pos ht j))

lemma simplexWeight_eq_rpow {n : ℕ} {h : ℝ} {t : Fin n → ℝ}
    (ht : t ∈ orderedTimes n h) :
    simplexWeight n h t = ∏ j, (forwardGap n h t j)^(-(1/2 : ℝ)) := by
  apply Finset.prod_congr rfl
  intro j _
  rw [Real.rpow_neg (forwardGap_pos ht j).le, Real.sqrt_eq_rpow]

@[simp] lemma orderedTimes_zero (h : ℝ) : orderedTimes 0 h = univ := by
  ext t
  simp [orderedTimes, StrictMono]

@[simp] lemma simplexWeight_zero (h : ℝ) (t : Fin 0 → ℝ) : simplexWeight 0 h t = 1 := by
  simp [simplexWeight]

lemma orderedTimes_snoc {n : ℕ} {h u : ℝ} {t : Fin n → ℝ} :
    Fin.snoc t u ∈ orderedTimes (n+1) h ↔ u ∈ Ioo 0 h ∧ t ∈ orderedTimes n u := by
  constructor
  · rintro ⟨hmono,hbound⟩
    refine ⟨by simpa using hbound (Fin.last n),?_,?_⟩
    · intro i j hij
      simpa using hmono (show i.castSucc < j.castSucc from hij)
    · intro j
      exact ⟨by simpa using (hbound j.castSucc).1,
        by simpa using hmono j.castSucc_lt_last⟩
  · rintro ⟨hu,hmono,hbound⟩
    constructor
    · intro i j hij
      induction i using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge (Fin.le_last _) hij)
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa using (hbound i).2
        | cast j => simpa using hmono (show i < j from hij)
    · intro j
      induction j using Fin.lastCases with
      | last => simpa using hu
      | cast j => simpa using And.intro (hbound j).1 (lt_trans (hbound j).2 hu.2)

@[simp] lemma forwardGap_snoc_castSucc (n : ℕ) (h u : ℝ) (t : Fin n → ℝ) (j : Fin n) :
    forwardGap (n+1) h (Fin.snoc t u) j.castSucc = forwardGap n u t j := by
  simp only [forwardGap, nextTime, Fin.snoc_castSucc, Fin.succ_castSucc]

@[simp] lemma forwardGap_snoc_last (n : ℕ) (h u : ℝ) (t : Fin n → ℝ) :
    forwardGap (n+1) h (Fin.snoc t u) (Fin.last n) = h-u := by
  simp [forwardGap, nextTime]

lemma simplexWeight_snoc (n : ℕ) (h u : ℝ) (t : Fin n → ℝ) :
    simplexWeight (n+1) h (Fin.snoc t u) =
      simplexWeight n u t * (Real.sqrt (h-u))⁻¹ := by
  simp [simplexWeight, Fin.prod_univ_castSucc, mul_comm]

/-- The last-coordinate split preserves the actual finite-product volume. -/
lemma volume_preserving_snoc (n : ℕ) :
    MeasurePreserving (fun z : ℝ × (Fin n → ℝ) => (Fin.snoc z.2 z.1 : Fin (n+1) → ℝ)) := by
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_last, Fin.snocEquiv, Equiv.coe_fn_mk] using
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm

/-- Tonelli recursion, before any claim of integrability or finiteness. -/
lemma lintegral_simplexWeight_succ (n : ℕ) (h : ℝ) :
    (∫⁻ t in orderedTimes (n+1) h, ENNReal.ofReal (simplexWeight (n+1) h t)) =
      ∫⁻ u in Ioo (0 : ℝ) h,
        (∫⁻ t in orderedTimes n u, ENNReal.ofReal (simplexWeight n u t)) *
          ENNReal.ofReal ((Real.sqrt (h-u))⁻¹) := by
  let f := (orderedTimes (n+1) h).indicator
    (fun t => ENNReal.ofReal (simplexWeight (n+1) h t))
  have hf : Measurable f := (simplexWeight_measurable (n+1) h).ennreal_ofReal.indicator
    (measurableSet_orderedTimes (n+1) h)
  calc
    _ = ∫⁻ t, f t := (lintegral_indicator (measurableSet_orderedTimes (n+1) h) _).symm
    _ = ∫⁻ z : ℝ × (Fin n → ℝ), f (Fin.snoc z.2 z.1) :=
      ((volume_preserving_snoc n).lintegral_comp hf).symm
    _ = ∫⁻ u : ℝ, ∫⁻ t : Fin n → ℝ, f (Fin.snoc t u) := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod _ (hf.comp (volume_preserving_snoc n).measurable).aemeasurable
    _ = _ := ?_
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ Ioo (0 : ℝ) h
  · rw [indicator_of_mem hu]
    calc
      _ = ∫⁻ t, (orderedTimes n u).indicator
          (fun t => ENNReal.ofReal (simplexWeight n u t) *
            ENNReal.ofReal ((Real.sqrt (h-u))⁻¹)) t := by
        apply lintegral_congr
        intro t
        by_cases ht : t ∈ orderedTimes n u
        · simp only [f, indicator_of_mem (orderedTimes_snoc.mpr ⟨hu,ht⟩),
            indicator_of_mem ht, simplexWeight_snoc,
            ENNReal.ofReal_mul (simplexWeight_nonneg n u t)]
        · simp only [f, indicator_of_notMem ht,
            indicator_of_notMem (fun hs => ht (orderedTimes_snoc.mp hs).2)]
      _ = _ := by
        rw [lintegral_indicator (measurableSet_orderedTimes n u),
          lintegral_mul_const _ (simplexWeight_measurable n u).ennreal_ofReal]
  · rw [indicator_of_notMem hu]
    calc
      _ = ∫⁻ _t : Fin n → ℝ, (0 : ℝ≥0∞) := by
        apply lintegral_congr
        intro t
        exact indicator_of_notMem (fun hs => hu (orderedTimes_snoc.mp hs).1) _
      _ = 0 := lintegral_zero

@[simp] lemma lintegral_simplexWeight_zero (h : ℝ) :
    (∫⁻ t in orderedTimes 0 h, ENNReal.ofReal (simplexWeight 0 h t)) = 1 := by
  simp [volume_pi, Measure.pi_empty_univ]

end SqrtDiffusion.Simulation
