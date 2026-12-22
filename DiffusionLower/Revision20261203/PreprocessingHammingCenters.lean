import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-! Literal sign-hypercube centers for the A.4 exact-score family.
Greedy maximal packing is paid by the exact exponential Hamming-weight sum. -/

open Finset Real

namespace DiffusionLower.Revision20261203

noncomputable section

def hammingDist {d : ℕ} (x y : Fin d → Bool) : ℕ := ((univ : Finset (Fin d)).filter fun i => x i ≠ y i).card

theorem hammingDist_comm {d : ℕ} (x y : Fin d → Bool) : hammingDist x y=hammingDist y x := by
  unfold hammingDist
  congr 1
  ext i
  simp [ne_comm]

theorem exp_hamming_partition {d : ℕ} (x : Fin d → Bool) :
    (∑ y : Fin d → Bool, exp (-(hammingDist x y:ℝ))) = (1+exp (-1))^d := by
  have hk (y : Fin d → Bool) : exp (-(hammingDist x y:ℝ)) =
      ∏ i : Fin d, exp (if x i ≠ y i then (-1:ℝ) else 0) := by
    rw [← exp_sum]
    congr 1
    rw [← Finset.sum_filter]
    simp [hammingDist]
  simp_rw [hk]
  rw [← Fintype.prod_sum (fun (i : Fin d) (b : Bool) => exp (if x i ≠ b then (-1:ℝ) else 0))]
  have hb (i : Fin d) : (∑ b : Bool, exp (if x i ≠ b then (-1:ℝ) else 0))=1+exp (-1) := by
    rw [Fintype.sum_bool]
    cases x i <;> simp [add_comm]
  simp only [hb,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem hamming_small_ball_count {d : ℕ} (x : Fin d → Bool) :
    ((((univ : Finset (Fin d → Bool)).filter
      fun y => 4*hammingDist x y < d).card:ℕ):ℝ) ≤ (exp (1/4)*(1+exp (-1)))^d := by
  let B := (univ : Finset (Fin d → Bool)).filter fun y => 4*hammingDist x y < d
  have hS : (B.card:ℝ)*exp (-(d:ℝ)/4) ≤ (1+exp (-1))^d := by
    rw [← exp_hamming_partition x]
    calc
      _ = ∑ _ ∈ B, exp (-(d:ℝ)/4) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ y ∈ B, exp (-(hammingDist x y:ℝ)) := by
        apply Finset.sum_le_sum
        intro y hy
        have h := (Finset.mem_filter.mp hy).2
        have h' : 4*(hammingDist x y:ℝ) < (d:ℝ) := by exact_mod_cast h
        exact (exp_le_exp).2 (by linarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => exp_nonneg _)
  change (B.card:ℝ) ≤ _
  have hp : exp (-(d:ℝ)/4)=(exp ((d:ℝ)/4))⁻¹ := by
    rw [show -(d:ℝ)/4 = -((d:ℝ)/4) by ring,Real.exp_neg]
  rw [hp,← div_eq_mul_inv] at hS
  have H := (div_le_iff₀ (exp_pos _)).1 hS
  rw [mul_comm,← show (exp (1/4:ℝ))^d = exp ((d:ℝ)/4) by rw [← exp_nat_mul]; ring,
    ← mul_pow] at H
  exact H

theorem exists_many_hamming_centers {d : ℕ} (hd : 0 < d) :
    ∃ S : Finset (Fin d → Bool),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ 4*hammingDist x y) ∧
      ((41/40:ℝ)^d ≤ S.card) := by
  classical
  let good := fun S : Finset (Fin d → Bool) => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ 4*hammingDist x y
  let fam := (univ : Finset (Fin d → Bool)).powerset.filter good
  have hn : fam.Nonempty := ⟨∅, by simp [fam,good]⟩
  obtain ⟨S,hS,hMax⟩ := Finset.exists_max_image fam Finset.card hn
  have hGood := (Finset.mem_filter.1 hS).2
  let ball := fun x : Fin d → Bool => (univ : Finset (Fin d → Bool)).filter
    fun y => 4*hammingDist x y < d
  have hCov : S.biUnion ball = univ := by
    apply Finset.eq_univ_of_forall
    intro y
    by_cases hy : y∈S
    · refine Finset.mem_biUnion.2 ⟨y,hy,?_⟩
      simp [ball,hammingDist,hd]
    · by_contra! nh
      have hdxy (x : Fin d → Bool) (hx : x∈S) : d ≤ 4*hammingDist x y := by
        by_contra! hh
        exact nh (Finset.mem_biUnion.2 ⟨x,hx,Finset.mem_filter.2 ⟨Finset.mem_univ _,hh⟩⟩)
      have hIns : good (insert y S) := by
        intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with hya|ha'
        · subst a
          rcases Finset.mem_insert.1 hb with hyb|hb'
          · exact (hab hyb.symm).elim
          · rw [hammingDist_comm y b]; exact hdxy b hb'
        · rcases Finset.mem_insert.1 hb with hyb|hb'
          · subst b
            exact hdxy a ha'
          · exact hGood a ha' b hb' hab
      have hIF : insert y S ∈ fam := Finset.mem_filter.2 ⟨by simp,hIns⟩
      have h := hMax _ hIF
      rw [Finset.card_insert_of_notMem hy] at h
      omega
  have hC := Finset.card_biUnion_le (s:=S) (t:=ball)
  rw [hCov,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hC
  have hC' : (2:ℝ)^d ≤ ∑ x ∈ S, ((ball x).card:ℝ) := by exact_mod_cast hC
  have hBall x : ((ball x).card:ℝ) ≤ (exp (1/4)*(1+exp (-1)))^d := hamming_small_ball_count x
  have hMain := hC'.trans (Finset.sum_le_sum (s:=S) (fun x _ => hBall x))
  rw [Finset.sum_const,nsmul_eq_mul] at hMain
  have hE' : exp (1/4:ℝ) ≤ 13/10 := by
    apply (pow_le_pow_iff_left₀ (exp_nonneg _) (by norm_num) (by norm_num : 4 ≠ 0)).1
    rw [← exp_nat_mul]
    norm_num
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have hInv : exp (-1:ℝ) ≤ 1/2 := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) Real.exp_one_gt_two.le
  have hBase : (41/40:ℝ)*(exp (1/4)*(1+exp (-1))) ≤ 2 := by
    have h' : exp (1/4)*(1+exp (-1)) ≤ (13/10:ℝ)*(1+1/2) :=
      mul_le_mul hE' (by linarith) (by positivity) (by norm_num)
    linarith
  refine ⟨S,hGood,?_⟩
  apply (le_of_mul_le_mul_right ?_ (by positivity : 0 < (exp (1/4)*(1+exp (-1)))^d))
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hBase d).trans hMain

end
end DiffusionLower.Revision20261203
