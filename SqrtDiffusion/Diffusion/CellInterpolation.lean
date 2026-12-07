import SqrtDiffusion.Diffusion.DyadicMesh
import Mathlib.Topology.ContinuousMap.Algebra

/-! # Finite continuous interpolation on the original uniform cells

The weights are deterministic ramps. The posterior-noise bound uses convex
interpolation of partial sums, rather than the sum of increment norms.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open Set
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

def cellWeight (a delta : ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  max 0 (min 1 ((t-(a+(i.val:ℝ)*delta))/delta))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem continuous_cellWeight (a delta : ℝ) (i : Fin N) : Continuous (cellWeight a delta i) := by
  unfold cellWeight
  fun_prop

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cellWeight_mem (a delta t : ℝ) (i : Fin N) : cellWeight a delta i t ∈ Icc 0 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cellWeight_of_le {a delta t : ℝ} (hd : 0 < delta) (i : Fin N)
    (ht : t ≤ a+(i.val:ℝ)*delta) : cellWeight a delta i t = 0 := by
  have h : (t-(a+(i.val:ℝ)*delta))/delta ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le
  exact max_eq_left ((min_le_right _ _).trans h)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cellWeight_of_ge {a delta t : ℝ} (hd : 0 < delta) (i : Fin N)
    (ht : a+((i.val:ℝ)+1)*delta ≤ t) : cellWeight a delta i t = 1 := by
  have h : 1 ≤ (t-(a+(i.val:ℝ)*delta))/delta := (le_div_iff₀ hd).mpr (by linarith)
  simp [cellWeight,min_eq_left h]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cellWeight_of_mem {a delta t : ℝ} (hd : 0 < delta) (i : Fin N)
    (hl : a+(i.val:ℝ)*delta ≤ t) (hu : t ≤ a+((i.val:ℝ)+1)*delta) :
    cellWeight a delta i t = (t-(a+(i.val:ℝ)*delta))/delta := by
  have h0 : 0 ≤ (t-(a+(i.val:ℝ)*delta))/delta := div_nonneg (sub_nonneg.mpr hl) hd.le
  have h1 : (t-(a+(i.val:ℝ)*delta))/delta ≤ 1 := (div_le_one hd).mpr (by linarith)
  simp [cellWeight,min_eq_right h1,max_eq_right h0]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cellWeight_node {a delta : ℝ} (hd : 0 < delta) (i : Fin N) (k : Fin (N+1)) :
    cellWeight a delta i (a+(k.val:ℝ)*delta) = if i.val < k.val then 1 else 0 := by
  split_ifs with h
  · apply cellWeight_of_ge hd
    have hi : (i.val:ℝ)+1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt h
    nlinarith
  · apply cellWeight_of_le hd
    have hi : (k.val:ℝ) ≤ i.val := by exact_mod_cast le_of_not_gt h
    nlinarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem cellWeight_left {a delta : ℝ} (hd : 0 < delta) (i : Fin N) :
    cellWeight a delta i a = 0 := by simpa using cellWeight_node hd i (0 : Fin (N+1))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem cellWeight_right {a delta : ℝ} (hd : 0 < delta) (i : Fin N) :
    cellWeight a delta i (a+(N:ℝ)*delta) = 1 := by simpa using cellWeight_node hd i (Fin.last N)

def cellPartialSum (V : Fin N → E) (k : Fin (N+1)) : E :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k.val), V i

def cellInterpolationValue (a delta : ℝ) (V : Fin N → E) (t : ℝ) : E :=
  ∑ i, cellWeight a delta i t • V i

omit [NormedSpace ℝ E] in
@[simp] theorem cellPartialSum_zero (V : Fin N → E) : cellPartialSum V 0 = 0 := by simp [cellPartialSum]
omit [NormedSpace ℝ E] in
@[simp] theorem cellPartialSum_last (V : Fin N → E) : cellPartialSum V (Fin.last N) = ∑ i, V i := by simp [cellPartialSum]

omit [NormedSpace ℝ E] in
theorem cellPartialSum_succ (V : Fin N → E) (k : Fin N) :
    cellPartialSum V k.succ = cellPartialSum V k.castSucc+V k := by
  classical
  have he : Finset.univ.filter (fun i : Fin N => i.val < k.succ.val) =
      insert k (Finset.univ.filter (fun i : Fin N => i.val < k.castSucc.val)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.val_succ,Fin.val_castSucc]
    constructor
    · intro hi
      by_cases h : i = k
      · exact Or.inl h
      · exact Or.inr (by have hn : i.val ≠ k.val := fun e => h (Fin.ext e); omega)
    · intro hi
      rcases hi with rfl | hi <;> omega
  have hk : k ∉ Finset.univ.filter (fun i : Fin N => i.val < k.castSucc.val) := by simp
  simp only [cellPartialSum,he,Finset.sum_insert hk]
  exact add_comm _ _

theorem cellInterpolationValue_node {a delta : ℝ} (hd : 0 < delta) (V : Fin N → E) (k : Fin (N+1)) :
    cellInterpolationValue a delta V (a+(k.val:ℝ)*delta) = cellPartialSum V k := by
  classical
  simp only [cellInterpolationValue,cellWeight_node hd,cellPartialSum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem continuous_cellInterpolationValue (a delta : ℝ) (V : Fin N → E) :
    Continuous (cellInterpolationValue a delta V) :=
  continuous_finsetSum _ (fun i _ => (continuous_cellWeight a delta i).smul continuous_const)

theorem cellInterpolationValue_eq {a delta t : ℝ} (hd : 0 < delta) (V : Fin N → E)
    (k : Fin N) (hl : a+(k.val:ℝ)*delta ≤ t) (hu : t ≤ a+((k.val:ℝ)+1)*delta) :
    cellInterpolationValue a delta V t =
      (1-(t-(a+(k.val:ℝ)*delta))/delta) • cellPartialSum V k.castSucc+
      ((t-(a+(k.val:ℝ)*delta))/delta) • cellPartialSum V k.succ := by
  classical
  let r := (t-(a+(k.val:ℝ)*delta))/delta
  have he (i : Fin N) : cellWeight a delta i t • V i =
      (if i.val < k.val then V i else 0)+(if i = k then r • V k else 0) := by
    by_cases h : i.val < k.val
    · have hik : (i.val:ℝ)+1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt h
      have hi : i ≠ k := by intro e; subst i; omega
      rw [cellWeight_of_ge hd i (by nlinarith)]
      simp [h,hi]
    · by_cases hi : i = k
      · subst i
        rw [cellWeight_of_mem hd k hl hu]
        simp [r]
      · have hik : (k.val:ℝ)+1 ≤ i.val := by
          exact_mod_cast (show k.val+1 ≤ i.val by have hn : i.val ≠ k.val := fun e => hi (Fin.ext e); omega)
        rw [cellWeight_of_le hd i (by nlinarith)]
        simp [h,hi]
  unfold cellInterpolationValue
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [show (∑ i : Fin N, if i.val < k.val then V i else 0) = cellPartialSum V k.castSucc by
    simp only [cellPartialSum,Finset.sum_filter,Fin.val_castSucc]]
  change cellPartialSum V k.castSucc+r • V k = _
  rw [cellPartialSum_succ]
  dsimp [r]
  module

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem exists_uniform_cell {a delta t : ℝ} (_hd : 0 < delta) (hN : 0 < N)
    (ht : t ∈ Icc a (a+(N:ℝ)*delta)) :
    ∃ k : Fin N, a+(k.val:ℝ)*delta ≤ t ∧ t ≤ a+((k.val:ℝ)+1)*delta := by
  classical
  let S := Finset.univ.filter (fun k : Fin N => a+(k.val:ℝ)*delta ≤ t)
  have hne : S.Nonempty := ⟨⟨0,hN⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using ht.1⟩⟩
  let k := S.max' hne
  refine ⟨k,(Finset.mem_filter.mp (Finset.max'_mem S hne)).2,?_⟩
  by_contra hu
  have hh : a+((k.val:ℝ)+1)*delta < t := lt_of_not_ge hu
  have hkN : k.val+1 < N := by
    by_contra hn
    have he : k.val+1 = N := by omega
    have he' : (k.val:ℝ)+1 = N := by exact_mod_cast he
    rw [he'] at hh
    exact (not_lt_of_ge ht.2) hh
  let j : Fin N := ⟨k.val+1,hkN⟩
  have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    change a+((k.val+1:ℕ):ℝ)*delta ≤ t
    simpa only [Nat.cast_add,Nat.cast_one] using hh.le⟩
  have hmax : j ≤ k := Finset.le_max' S j hj
  change k.val+1 ≤ k.val at hmax
  omega

/-- The posterior term is bounded by its partial-sum maximum on the whole interval. -/
theorem norm_cellInterpolationValue_le {a delta t A : ℝ} (hd : 0 < delta) (hN : 0 < N)
    (V : Fin N → E) (hV : ∀ k : Fin (N+1), ‖cellPartialSum V k‖ ≤ A)
    (ht : t ∈ Icc a (a+(N:ℝ)*delta)) : ‖cellInterpolationValue a delta V t‖ ≤ A := by
  obtain ⟨k,hl,hu⟩ := exists_uniform_cell hd hN ht
  let r := (t-(a+(k.val:ℝ)*delta))/delta
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hr1 : r ≤ 1 := (div_le_one hd).mpr (by linarith)
  rw [cellInterpolationValue_eq hd V k hl hu]
  calc
    _ ≤ ‖(1-r) • cellPartialSum V k.castSucc‖+‖r • cellPartialSum V k.succ‖ := norm_add_le _ _
    _ = (1-r)*‖cellPartialSum V k.castSucc‖+r*‖cellPartialSum V k.succ‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr1),abs_of_nonneg hr0]
    _ ≤ (1-r)*A+r*A := add_le_add
      (mul_le_mul_of_nonneg_left (hV k.castSucc) (sub_nonneg.mpr hr1)) (mul_le_mul_of_nonneg_left (hV k.succ) hr0)
    _ = A := by ring

/-- The separate triangle bound is used for deterministic coefficient errors. -/
theorem norm_cellInterpolationValue_le_sum (a delta t : ℝ) (V : Fin N → E) :
    ‖cellInterpolationValue a delta V t‖ ≤ ∑ i, ‖V i‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (cellWeight_mem a delta t i).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (cellWeight_mem a delta t i).2

/-- The full continuous path, with an arbitrary fixed original interval as carrier. -/
def cellInterpolationPath (a delta : ℝ) (V : Fin N → E) (l r : ℝ) : C(Icc l r,E) :=
  ⟨fun t => cellInterpolationValue a delta V t.val,
    (continuous_cellInterpolationValue a delta V).comp continuous_subtype_val⟩

/-- Actual path-space continuity is proved before it is used for measurability. -/
theorem continuous_cellInterpolationPath (a delta l r : ℝ) :
    Continuous (fun V : Fin N → E => cellInterpolationPath a delta V l r) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Fin N → E) × Icc l r => ∑ i, cellWeight a delta i p.2.val • p.1 i)
  apply continuous_finsetSum
  intro i _
  exact ((continuous_cellWeight a delta i).comp (continuous_subtype_val.comp continuous_snd)).smul
    ((continuous_apply i).comp continuous_fst)

/-- This is the existing finite-interval dyadic analysis mesh, expressed using its actual width. -/
theorem cellInterpolationValue_dyadic_node {a b : ℝ} (hab : a < b) (n : ℕ)
    (V : Fin (2^n) → E) (k : Fin (2^n+1)) :
    cellInterpolationValue a (dyadicMeshWidth a b n) V (dyadicMeshPoint a b n k.val) = cellPartialSum V k := by
  have hd : 0 < dyadicMeshWidth a b n := div_pos (sub_pos.mpr hab) (by positivity)
  have he : dyadicMeshPoint a b n k.val = a+(k.val:ℝ)*dyadicMeshWidth a b n := by
    unfold dyadicMeshPoint dyadicMeshWidth
    ring
  rw [he]
  exact cellInterpolationValue_node hd V k

end SqrtDiffusion.Diffusion
