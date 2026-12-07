import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open Finset

namespace SqrtDiffusion.November

/-- Equation prescribed-cap. J counts bisection levels, not the number of lengths. -/
noncomputable def prescribedCap (CM L hc : ℝ) (J : ℕ) (L₁ d : ℝ) : ℕ :=
  ⌈CM * (1 + L / hc + J + L₁ * L * (Real.sqrt d + L))⌉₊

/-- Pass from independently chosen occupation and grid constants to the integer cap. -/
theorem prescribedCap_covers (CM L hc : ℝ) (J : ℕ) (L₁ d C σ bound : ℝ)
    (hbase : 0 ≤ 1 + L / hc + J) (hC : C ≤ CM)
    (hocc : C / σ * bound ≤ CM * (L₁ * L * (Real.sqrt d + L))) :
    C * (1 + L / hc + J) + C / σ * bound ≤ (prescribedCap CM L hc J L₁ d : ℝ) := by
  refine le_trans ?_ (Nat.le_ceil _)
  exact (add_le_add (mul_le_mul_of_nonneg_right hC hbase) hocc).trans_eq (mul_add _ _ _).symm

/-- Counts the actual calls on the first min(K,M) visits; no cost is charged on the rest. -/
theorem calls_under_cap (K M localMax : ℕ) (cost : ℕ → ℕ)
    (h : ∀ i < min K M, cost i ≤ localMax) :
    ∑ i ∈ range (min K M), cost i ≤ localMax * M := by
  calc
    _ ≤ ∑ _i ∈ range (min K M), localMax :=
      sum_le_sum fun i hi ↦ h i (mem_range.mp hi)
    _ = localMax * min K M := by simp [Nat.mul_comm]
    _ ≤ localMax * M := Nat.mul_le_mul_left _ (min_le_right _ _)

/-- Explicit fifth-power bound from the three schedule estimates in the main proof.
The constants controlling grid work, occupation work and per-visit calls are independent. -/
theorem prescribedCap_work (CM L hc : ℝ) (J : ℕ) (L₁ d L₀ η A B D : ℝ)
    (localMax : ℕ) (hCM : 0 ≤ CM) (hL₀ : 1 ≤ L₀) (hd : 0 ≤ d) (hη : 0 ≤ η)
    (hraw : 0 ≤ 1 + L / hc + J + L₁ * L * (Real.sqrt d + L))
    (hgrid : 1 + L / hc + J ≤ A * (L₀ ^ 2 * (η * d + Real.sqrt d + L₀)))
    (hocc : L₁ * L * (Real.sqrt d + L) ≤ B * (L₀ ^ 2 * (η * d + Real.sqrt d + L₀)))
    (hlocal : (localMax : ℝ) ≤ D * L₀ ^ 3) :
    (localMax : ℝ) * prescribedCap CM L hc J L₁ d ≤
      D * (CM * (A + B) + 1) * L₀ ^ 5 * (η * d + Real.sqrt d + L₀) := by
  let W := L₀ ^ 2 * (η * d + Real.sqrt d + L₀)
  have hone : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL₀)
    (by linarith [mul_nonneg hη hd, Real.sqrt_nonneg d])
  have hbase : 1 + L / hc + J + L₁ * L * (Real.sqrt d + L) ≤ (A + B) * W := by
    rw [add_mul]
    exact add_le_add hgrid hocc
  have hceil := (Nat.ceil_lt_add_one (mul_nonneg hCM hraw)).le
  have hcap : (prescribedCap CM L hc J L₁ d : ℝ) ≤ (CM * (A + B) + 1) * W := by
    unfold prescribedCap
    refine hceil.trans ?_
    calc
      _ ≤ CM * ((A + B) * W) + W := add_le_add (mul_le_mul_of_nonneg_left hbase hCM) hone
      _ = _ := by ring
  calc
    _ ≤ (D * L₀ ^ 3) * ((CM * (A + B) + 1) * W) :=
      mul_le_mul hlocal hcap (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hlocal)
    _ = _ := by dsimp [W]; ring


/-- Derive the deterministic work scale from the individual schedule bounds:
L≤L₀, L₁=Cconf L₀, the coarse reciprocal bound with d₁=d+L₀, the number of
grid levels, and the per-visit bound. -/
theorem prescribedCap_work_of_schedule_unit
    (CM Cconf A B D L hc L₀ d η : ℝ) (J localMax : ℕ)
    (hCM : 0 ≤ CM) (hconf : 0 ≤ Cconf) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL₀ : 1 ≤ L₀) (hL : 0 ≤ L) (hLL : L ≤ L₀) (hhc : 0 < hc)
    (hd : 0 ≤ d) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hcoarse : 1 / hc ≤ A * (Cconf * L₀) * max (η * (d + L₀)) (Real.sqrt (d + L₀)))
    (hj : 1 + (J : ℝ) ≤ B * (Cconf * L₀)) (hloc : (localMax : ℝ) ≤ D * L₀ ^ 3) :
    (localMax : ℝ) * prescribedCap CM L hc J (Cconf * L₀) d ≤
      D * (CM * ((A + B) * Cconf + Cconf) + 1) * L₀ ^ 5 * (η * d + Real.sqrt d + L₀) := by
  let W := η * d + Real.sqrt d + L₀
  have hL0 : 0 ≤ L₀ := by linarith
  have hW : 1 ≤ W := by dsimp [W]; linarith [mul_nonneg hη hd, Real.sqrt_nonneg d]
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have sqrtBd : Real.sqrt (d + L₀) ≤ Real.sqrt d + L₀ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hd, mul_nonneg (Real.sqrt_nonneg d) hL0,
      mul_nonneg hL0 (by linarith : 0 ≤ L₀ - 1)]
  have hmax : max (η * (d + L₀)) (Real.sqrt (d + L₀)) ≤ W := by
    apply max_le
    · dsimp [W]
      nlinarith [mul_nonneg hL0 (by linarith : 0 ≤ 1 - η), Real.sqrt_nonneg d]
    · dsimp [W]
      linarith [mul_nonneg hη hd]
  have hg : L / hc ≤ (A * Cconf) * (L₀ ^ 2 * W) := by
    calc
      _ = L * (1 / hc) := by ring
      _ ≤ L₀ * (A * (Cconf * L₀) * W) := mul_le_mul hLL
        (hcoarse.trans (mul_le_mul_of_nonneg_left hmax (by positivity))) (by positivity) hL0
      _ = _ := by ring
  have hlevels : 1 + (J : ℝ) ≤ (B * Cconf) * (L₀ ^ 2 * W) := by
    refine hj.trans ?_
    have h1 : L₀ ≤ L₀ ^ 2 := by nlinarith [mul_nonneg hL0 (by linarith : 0 ≤ L₀ - 1)]
    have h2 : L₀ ^ 2 ≤ L₀ ^ 2 * W := le_mul_of_one_le_right (sq_nonneg _) hW
    calc
      _ = (B * Cconf) * L₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg hB hconf)
  apply prescribedCap_work _ _ _ _ _ _ _ _ _ _ _ _ hCM hL₀ hd hη (by positivity) _ _ hloc
  · change 1 + L / hc + ↑J ≤ (A + B) * Cconf * (L₀ ^ 2 * W)
    linarith only [hg, hlevels]
  · change Cconf * L₀ * L * (Real.sqrt d + L) ≤ Cconf * (L₀ ^ 2 * W)
    have hsum : Real.sqrt d + L ≤ W := by dsimp [W]; linarith [mul_nonneg hη hd]
    calc
      _ ≤ Cconf * L₀ * L₀ * W := by gcongr
      _ = _ := by ring

/-- The original half-range statement retains its argument list. -/
theorem prescribedCap_work_of_schedule
    (CM Cconf A B D L hc L₀ d η : ℝ) (J localMax : ℕ)
    (hCM : 0 ≤ CM) (hconf : 0 ≤ Cconf) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL₀ : 1 ≤ L₀) (hL : 0 ≤ L) (hLL : L ≤ L₀) (hhc : 0 < hc)
    (hd : 0 ≤ d) (hη : 0 ≤ η) (hη' : η ≤ 1/2)
    (hcoarse : 1 / hc ≤ A * (Cconf * L₀) * max (η * (d + L₀)) (Real.sqrt (d + L₀)))
    (hj : 1 + (J : ℝ) ≤ B * (Cconf * L₀)) (hloc : (localMax : ℝ) ≤ D * L₀ ^ 3) :
    (localMax : ℝ) * prescribedCap CM L hc J (Cconf * L₀) d ≤
      D * (CM * ((A + B) * Cconf + Cconf) + 1) * L₀ ^ 5 * (η * d + Real.sqrt d + L₀) := by
  exact prescribedCap_work_of_schedule_unit CM Cconf A B D L hc L₀ d η J localMax
    hCM hconf hA hB hL₀ hL hLL hhc hd hη (by linarith) hcoarse hj hloc

end SqrtDiffusion.November
