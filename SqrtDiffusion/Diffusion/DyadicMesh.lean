import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Uniform dyadic cells for the finite-interval expectation proof

These proof meshes are unrelated to the predictor's nonuniform panel mesh.
Zero interval length is retained; division is only by the positive dyadic count.
-/
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SqrtDiffusion.Diffusion

/-- Literal real dyadic node, with a natural index for adjacent-integral sums. -/
def dyadicMeshPoint (s t : ℝ) (n k : ℕ) : ℝ :=
  s+(t-s)*(k:ℝ)/(2:ℝ)^n

def dyadicMeshWidth (s t : ℝ) (n : ℕ) : ℝ := (t-s)/(2:ℝ)^n

@[simp] theorem dyadicMeshPoint_zero (s t : ℝ) (n : ℕ) :
    dyadicMeshPoint s t n 0 = s := by simp [dyadicMeshPoint]

@[simp] theorem dyadicMeshPoint_last (s t : ℝ) (n : ℕ) :
    dyadicMeshPoint s t n (2^n) = t := by
  have hn : (2:ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  simp [dyadicMeshPoint, Nat.cast_pow, hn]

@[simp] theorem dyadicMeshPoint_succ_sub (s t : ℝ) (n k : ℕ) :
    dyadicMeshPoint s t n (k+1)-dyadicMeshPoint s t n k = dyadicMeshWidth s t n := by
  unfold dyadicMeshPoint dyadicMeshWidth
  push_cast
  ring

theorem monotone_dyadicMeshPoint {s t : ℝ} (hst : s ≤ t) (n : ℕ) :
    Monotone (dyadicMeshPoint s t n) := by
  intro j k hjk
  unfold dyadicMeshPoint
  gcongr

theorem dyadicMeshPoint_mem {s t : ℝ} (hst : s ≤ t) (n k : ℕ) (hk : k ≤ 2^n) :
    dyadicMeshPoint s t n k ∈ Icc s t := by
  constructor
  · simpa using monotone_dyadicMeshPoint hst n (Nat.zero_le k)
  · simpa using monotone_dyadicMeshPoint hst n hk

theorem dyadicMeshWidth_nonneg {s t : ℝ} (hst : s ≤ t) (n : ℕ) :
    0 ≤ dyadicMeshWidth s t n := by unfold dyadicMeshWidth; positivity

theorem sum_dyadicMeshWidth (s t : ℝ) (n : ℕ) :
    (∑ _k : Fin (2^n), dyadicMeshWidth s t n) = t-s := by
  have hn : (2:ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold dyadicMeshWidth
  push_cast
  field_simp

theorem tendsto_dyadicMeshWidth (s t : ℝ) :
    Tendsto (dyadicMeshWidth s t) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))

/-- Actual subtype node for the original history interval. -/
def dyadicMeshTime {a b : ℝ} (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (k : Fin (2^n+1)) : Icc a b :=
  ⟨dyadicMeshPoint s.val t.val n k.val,
    s.2.1.trans (dyadicMeshPoint_mem hst n k.val (by omega)).1,
    (dyadicMeshPoint_mem hst n k.val (by omega)).2.trans t.2.2⟩

@[simp] theorem dyadicMeshTime_coe {a b : ℝ} (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (k : Fin (2^n+1)) : (dyadicMeshTime s t hst n k : ℝ) =
      dyadicMeshPoint s.val t.val n k.val := rfl

end SqrtDiffusion.Diffusion
