import SqrtDiffusion.Diffusion.QuadraticExpectation
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Finite first-hit maxima from genuine earlier-record L2 orthogonality

The measure may be finite and unnormalized. This generic supplier makes no
claim about actual posterior kernels or their chronology.
-/
noncomputable section
namespace SqrtDiffusion
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι

/-- Only the increments strictly before the displayed finite index are summed. -/
def finitePartialSum (U : Fin N → Ω → E) (k : Fin (N+1)) (ω : Ω) : E :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k.val), U j ω

omit [Fintype ι] [MeasurableSpace Ω] in
@[simp] theorem finitePartialSum_zero (U : Fin N → Ω → E) (ω : Ω) :
    finitePartialSum U 0 ω = 0 := by simp [finitePartialSum]

omit [Fintype ι] [MeasurableSpace Ω] in
@[simp] theorem finitePartialSum_last (U : Fin N → Ω → E) (ω : Ω) :
    finitePartialSum U (Fin.last N) ω = ∑ j, U j ω := by
  simp [finitePartialSum]

omit [Fintype ι] [MeasurableSpace Ω] in
theorem finitePartialSum_succ (U : Fin N → Ω → E) (j : Fin N) (ω : Ω) :
    finitePartialSum U j.succ ω = finitePartialSum U j.castSucc ω+U j ω := by
  classical
  have he : Finset.univ.filter (fun i : Fin N => i.val < j.succ.val) =
      insert j (Finset.univ.filter (fun i : Fin N => i.val < j.castSucc.val)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.val_succ,Fin.val_castSucc]
    constructor
    · intro hi
      by_cases h : i = j
      · exact Or.inl h
      · exact Or.inr (by have hn : i.val ≠ j.val := fun e => h (Fin.ext e); omega)
    · intro hi
      rcases hi with rfl | hi <;> omega
  have hj : j ∉ Finset.univ.filter (fun i : Fin N => i.val < j.castSucc.val) := by simp
  simp only [finitePartialSum,he,Finset.sum_insert hj]
  exact add_comm _ _

omit [Fintype ι] [MeasurableSpace Ω] in
theorem finitePartialSum_tail (U : Fin N → Ω → E) (k : Fin (N+1)) (ω : Ω) :
    finitePartialSum U (Fin.last N) ω-finitePartialSum U k ω =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => k.val ≤ j.val), U j ω := by
  classical
  rw [finitePartialSum_last]
  simp only [finitePartialSum,Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val < k.val
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h]

theorem memLp_finitePartialSum {P : Measure Ω} {U : Fin N → Ω → E}
    (hU : ∀ j, MemLp (U j) 2 P) (k : Fin (N+1)) : MemLp (finitePartialSum U k) 2 P :=
  memLp_finsetSum _ (fun j _ => hU j)

omit [MeasurableSpace Ω] in
theorem measurable_finitePartialSum {U : Fin N → Ω → E}
    {F : Fin (N+1) → MeasurableSpace Ω} (hF : Monotone F)
    (hU : ∀ j, Measurable[F j.succ] (U j)) (k : Fin (N+1)) :
    Measurable[F k] (finitePartialSum U k) := by
  apply Finset.measurable_sum
  intro j hj
  have hjk : j.succ ≤ k := by
    have := (Finset.mem_filter.mp hj).2
    exact show j.val+1 ≤ k.val by omega
  exact (hU j).mono (hF hjk) le_rfl

theorem measurable_finitePartialSum_ambient {U : Fin N → Ω → E}
    {F : Fin (N+1) → MeasurableSpace Ω} (hF : Monotone F)
    (hsub : ∀ k, F k ≤ ‹MeasurableSpace Ω›)
    (hU : ∀ j, Measurable[F j.succ] (U j)) (k : Fin (N+1)) :
    Measurable (finitePartialSum U k) :=
  (measurable_finitePartialSum hF hU k).mono (hsub k) le_rfl

/-- This full multiplier contract is stronger than unweighted pairwise orthogonality. -/
def EarlierL2Orthogonal (P : Measure Ω) (F : Fin (N+1) → MeasurableSpace Ω)
    (U : Fin N → Ω → E) : Prop :=
  ∀ j (V : Ω → E), Measurable[F j.castSucc] V → MemLp V 2 P →
    (∫ ω, inner ℝ (V ω) (U j ω) ∂P) = 0

private theorem l2_inner_integrable {P : Measure Ω} {v w : Ω → E}
    (hv : MemLp v 2 P) (hw : MemLp w 2 P) : Integrable (fun ω => inner ℝ (v ω) (w ω)) P := by
  apply (hv.norm.integrable_mul hw.norm).mono' (hv.aestronglyMeasurable.inner hw.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun ω => norm_inner_le_norm _ _)

/-- A first-hit event, including both zero and terminal indices. -/
def finiteFirstHit (U : Fin N → Ω → E) (lambda : ℝ) (k : Fin (N+1)) : Set Ω :=
  {ω | lambda ≤ ‖finitePartialSum U k ω‖ ∧ ∀ l : Fin (N+1), l < k → ‖finitePartialSum U l ω‖ < lambda}

omit [MeasurableSpace Ω] in
theorem measurableSet_finiteFirstHit {U : Fin N → Ω → E}
    {F : Fin (N+1) → MeasurableSpace Ω} (hF : Monotone F)
    (hU : ∀ j, Measurable[F j.succ] (U j)) (lambda : ℝ) (k : Fin (N+1)) :
    MeasurableSet[F k] (finiteFirstHit U lambda k) := by
  let := F k
  change MeasurableSet ({ω | lambda ≤ ‖finitePartialSum U k ω‖} ∩
    {ω | ∀ l : Fin (N+1), l < k → ‖finitePartialSum U l ω‖ < lambda})
  apply MeasurableSet.inter
  · exact measurableSet_le measurable_const (measurable_finitePartialSum hF hU k).norm
  · simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro l
    apply MeasurableSet.iInter
    intro hl
    exact measurableSet_lt ((measurable_finitePartialSum hF hU l).mono (hF hl.le) le_rfl).norm measurable_const

/-- True orthogonality and finite L2 give the terminal energy identity. -/
theorem integral_norm_finitePartialSum_last_sq {P : Measure Ω} {U : Fin N → Ω → E}
    {F : Fin (N+1) → MeasurableSpace Ω} (hF : Monotone F)
    (hUm : ∀ j, Measurable[F j.succ] (U j)) (hU : ∀ j, MemLp (U j) 2 P)
    (ho : EarlierL2Orthogonal P F U) :
    (∫ ω, ‖finitePartialSum U (Fin.last N) ω‖^2 ∂P) = ∑ j, ∫ ω, ‖U j ω‖^2 ∂P := by
  classical
  have hcross (j k : Fin N) (hne : j ≠ k) : (∫ ω, inner ℝ (U j ω) (U k ω) ∂P) = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ho k (U j) ((hUm j).mono (hF (show j.succ ≤ k.castSucc by exact Nat.succ_le_of_lt h)) le_rfl) (hU j)
    · have he : (∫ ω, inner ℝ (U j ω) (U k ω) ∂P) = (∫ ω, inner ℝ (U k ω) (U j ω) ∂P) :=
        integral_congr_ae (Filter.Eventually.of_forall (fun ω => (real_inner_comm (U j ω) (U k ω)).symm))
      rw [he]
      exact ho j (U k) ((hUm k).mono (hF (show k.succ ≤ j.castSucc by exact Nat.succ_le_of_lt h)) le_rfl) (hU k)
  calc
    _ = ∫ ω, ∑ j, ∑ k, inner ℝ (U j ω) (U k ω) ∂P := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro ω
      change ‖finitePartialSum U (Fin.last N) ω‖^2 = ∑ j, ∑ k, inner ℝ (U j ω) (U k ω)
      rw [finitePartialSum_last,← real_inner_self_eq_norm_sq (∑ j, U j ω)]
      simp only [sum_inner,inner_sum]
      exact Finset.sum_comm
    _ = ∑ j, ∑ k, ∫ ω, inner ℝ (U j ω) (U k ω) ∂P := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => l2_inner_integrable (hU j) (hU k)))]
      apply Finset.sum_congr rfl
      intro j _
      exact integral_finsetSum _ (fun k _ => l2_inner_integrable (hU j) (hU k))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single j]
      · simp only [real_inner_self_eq_norm_sq]
      · intro k _ hne
        exact hcross j k (Ne.symm hne)
      · simp

omit [MeasurableSpace Ω] in
theorem finiteFirstHit_disjoint (U : Fin N → Ω → E) (lambda : ℝ)
    {k l : Fin (N+1)} (hne : k ≠ l) : Disjoint (finiteFirstHit U lambda k) (finiteFirstHit U lambda l) := by
  apply Set.disjoint_left.mpr
  intro ω hk hl
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge hk.1) (hl.2 k h)
  · exact (not_lt_of_ge hl.1) (hk.2 l h)

/-- The actual finite maximum event, including the terminal partial sum. -/
def finiteMaximumEvent (U : Fin N → Ω → E) (lambda : ℝ) : Set Ω :=
  {ω | ∃ k : Fin (N+1), lambda ≤ ‖finitePartialSum U k ω‖}

omit [MeasurableSpace Ω] in
private theorem firstHit_exists (U : Fin N → Ω → E) (lambda : ℝ) {ω : Ω}
    (h : ω ∈ finiteMaximumEvent U lambda) : ∃ k, ω ∈ finiteFirstHit U lambda k := by
  classical
  let hits := Finset.univ.filter (fun k : Fin (N+1) => lambda ≤ ‖finitePartialSum U k ω‖)
  have hne : hits.Nonempty := by
    obtain ⟨k,hk⟩ := h
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  let k := hits.min' hne
  have hk := Finset.min'_mem hits hne
  refine ⟨k,(Finset.mem_filter.mp hk).2,?_⟩
  intro l hl
  by_contra hn
  have hlm : l ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt hn⟩
  have hm : k ≤ l := Finset.min'_le hits l hlm
  exact (not_le_of_gt hl) hm

omit [MeasurableSpace Ω] in
private theorem sum_firstHit_indicator (U : Fin N → Ω → E) (lambda : ℝ)
    (g : Ω → ℝ) (ω : Ω) :
    (∑ k : Fin (N+1), (finiteFirstHit U lambda k).indicator g ω) =
      (finiteMaximumEvent U lambda).indicator g ω := by
  classical
  by_cases hb : ω ∈ finiteMaximumEvent U lambda
  · obtain ⟨k,hk⟩ := firstHit_exists U lambda hb
    rw [Set.indicator_of_mem hb,Finset.sum_eq_single k]
    · exact Set.indicator_of_mem hk g
    · intro l _ hl
      exact Set.indicator_of_notMem (fun hm => Set.disjoint_left.mp (finiteFirstHit_disjoint U lambda hl) hm hk) g
    · simp
  · rw [Set.indicator_of_notMem hb]
    apply Finset.sum_eq_zero
    intro k _
    exact Set.indicator_of_notMem (fun hk => hb ⟨k,hk.1⟩) g

private theorem integral_inner_tail_eq_zero {P : Measure Ω} {U : Fin N → Ω → E}
    {F : Fin (N+1) → MeasurableSpace Ω} (hF : Monotone F)
    (hU : ∀ j, MemLp (U j) 2 P) (ho : EarlierL2Orthogonal P F U)
    (k : Fin (N+1)) {V : Ω → E} (hVm : Measurable[F k] V) (hV : MemLp V 2 P) :
    (∫ ω, inner ℝ (V ω) (finitePartialSum U (Fin.last N) ω-finitePartialSum U k ω) ∂P) = 0 := by
  classical
  simp only [finitePartialSum_tail,inner_sum]
  rw [integral_finsetSum _ (fun j _ => l2_inner_integrable hV (hU j))]
  apply Finset.sum_eq_zero
  intro j hj
  have hkj : k ≤ j.castSucc := (Finset.mem_filter.mp hj).2
  exact ho j V (hVm.mono (hF hkj) le_rfl) hV

/-- Each genuine first-hit event contributes at least its threshold-squared mass. -/
theorem finiteFirstHit_energy_le {P : Measure Ω} [IsFiniteMeasure P] {U : Fin N → Ω → E}
    {F : Fin (N+1) → MeasurableSpace Ω} (hF : Monotone F)
    (hsub : ∀ k, F k ≤ ‹MeasurableSpace Ω›)
    (hUm : ∀ j, Measurable[F j.succ] (U j)) (hU : ∀ j, MemLp (U j) 2 P)
    (ho : EarlierL2Orthogonal P F U) {lambda : ℝ} (hlambda : 0 < lambda) (k : Fin (N+1)) :
    lambda^2*P.real (finiteFirstHit U lambda k) ≤
      ∫ ω, (finiteFirstHit U lambda k).indicator
        (fun ω => ‖finitePartialSum U (Fin.last N) ω‖^2) ω ∂P := by
  let A := finiteFirstHit U lambda k
  let M := finitePartialSum U k
  let S := finitePartialSum U (Fin.last N)
  let W := fun ω => S ω-M ω
  have hA : MeasurableSet A := hsub k _ (measurableSet_finiteFirstHit hF hUm lambda k)
  have hM := memLp_finitePartialSum hU k
  have hS := memLp_finitePartialSum hU (Fin.last N)
  have hW : MemLp W 2 P := hS.sub hM
  have hV : MemLp (A.indicator M) 2 P := MemLp.indicator hA hM
  have hVm : Measurable[F k] (A.indicator M) :=
    (measurable_finitePartialSum hF hUm k).indicator (measurableSet_finiteFirstHit hF hUm lambda k)
  have hc : (∫ ω, A.indicator (fun ω => inner ℝ (M ω) (W ω)) ω ∂P) = 0 := by
    have hz := integral_inner_tail_eq_zero hF hU ho k hVm hV
    convert hz using 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro ω
    by_cases h : ω ∈ A <;> simp [h,W,S,M]
  have hN := (hS.integrable_norm_pow (by norm_num : (2:ℕ)≠0)).indicator hA
  have hC := (l2_inner_integrable hM hW).indicator hA
  have hpoint (ω : Ω) : A.indicator (fun _ => lambda^2) ω ≤
      A.indicator (fun ω => ‖S ω‖^2) ω-2*A.indicator (fun ω => inner ℝ (M ω) (W ω)) ω := by
    by_cases h : ω ∈ A
    · simp only [Set.indicator_of_mem h]
      have hl : lambda ≤ ‖M ω‖ := h.1
      have he := norm_add_sq_real (M ω) (W ω)
      have hw : M ω+W ω = S ω := by dsimp [W]; abel
      rw [hw] at he
      nlinarith [sq_nonneg ‖W ω‖]
    · simp only [Set.indicator_of_notMem h,mul_zero,sub_zero,le_refl]
  have hi := integral_mono ((integrable_const (lambda^2)).indicator hA) (hN.sub (hC.const_mul 2)) hpoint
  have he := integral_sub hN (hC.const_mul 2)
  simp only [Pi.sub_apply] at hi
  rw [he,integral_const_mul,hc,mul_zero,sub_zero,integral_indicator_const _ hA,smul_eq_mul] at hi
  simpa only [mul_comm] using hi

theorem measurableSet_finiteMaximumEvent {U : Fin N → Ω → E}
    {F : Fin (N+1) → MeasurableSpace Ω} (hF : Monotone F)
    (hsub : ∀ k, F k ≤ ‹MeasurableSpace Ω›)
    (hUm : ∀ j, Measurable[F j.succ] (U j)) (lambda : ℝ) :
    MeasurableSet (finiteMaximumEvent U lambda) := by
  simp only [finiteMaximumEvent,Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  exact measurableSet_le measurable_const ((measurable_finitePartialSum hF hUm k).mono (hsub k) le_rfl).norm

/-- Finite weak maximal inequality, derived from first hits under the original finite measure. -/
theorem finitePartialSum_maximum_le {P : Measure Ω} [IsFiniteMeasure P] {U : Fin N → Ω → E}
    {F : Fin (N+1) → MeasurableSpace Ω} (hF : Monotone F)
    (hsub : ∀ k, F k ≤ ‹MeasurableSpace Ω›)
    (hUm : ∀ j, Measurable[F j.succ] (U j)) (hU : ∀ j, MemLp (U j) 2 P)
    (ho : EarlierL2Orthogonal P F U) {lambda : ℝ} (hlambda : 0 < lambda) :
    lambda^2*P.real (finiteMaximumEvent U lambda) ≤
      ∫ ω, ‖finitePartialSum U (Fin.last N) ω‖^2 ∂P := by
  classical
  let S := fun ω => ‖finitePartialSum U (Fin.last N) ω‖^2
  have hS : Integrable S P := (memLp_finitePartialSum hU (Fin.last N)).integrable_norm_pow (by norm_num)
  have hA (k : Fin (N+1)) : MeasurableSet (finiteFirstHit U lambda k) :=
    hsub k _ (measurableSet_finiteFirstHit hF hUm lambda k)
  have hbad := measurableSet_finiteMaximumEvent hF hsub hUm lambda
  have hmass : (∑ k : Fin (N+1), lambda^2*P.real (finiteFirstHit U lambda k)) =
      lambda^2*P.real (finiteMaximumEvent U lambda) := by
    calc
      _ = ∑ k : Fin (N+1), ∫ ω, (finiteFirstHit U lambda k).indicator (fun _ => lambda^2) ω ∂P := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [integral_indicator_const _ (hA k),smul_eq_mul,mul_comm]
      _ = ∫ ω, ∑ k : Fin (N+1), (finiteFirstHit U lambda k).indicator (fun _ => lambda^2) ω ∂P :=
        (integral_finsetSum _ (fun k _ => (integrable_const (lambda^2)).indicator (hA k))).symm
      _ = ∫ ω, (finiteMaximumEvent U lambda).indicator (fun _ => lambda^2) ω ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall (sum_firstHit_indicator U lambda (fun _ => lambda^2)))
      _ = _ := by simp only [integral_indicator_const _ hbad,smul_eq_mul,mul_comm]
  rw [← hmass]
  apply (Finset.sum_le_sum (fun k _ => finiteFirstHit_energy_le hF hsub hUm hU ho hlambda k)).trans
  rw [← integral_finsetSum _ (fun k _ => hS.indicator (hA k))]
  have he : (∫ ω, ∑ k : Fin (N+1), (finiteFirstHit U lambda k).indicator S ω ∂P) =
      ∫ ω, (finiteMaximumEvent U lambda).indicator S ω ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall (sum_firstHit_indicator U lambda S))
  rw [he]
  apply integral_mono (hS.indicator hbad) hS
  intro ω
  exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) _

end SqrtDiffusion
