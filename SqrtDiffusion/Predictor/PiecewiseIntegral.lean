import SqrtDiffusion.Predictor.Mesh
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Continuous stitching of finitely many panel primitives

The clamped sum below is an explicit, globally continuous extension of the
integrated panel data. Only its restriction between the extreme mesh endpoints
is part of the numerical predictor. Endpoint derivative statements are
one-sided: no agreement of adjacent fields is assumed.
-/

noncomputable section

open Set
open scoped BigOperators

namespace SqrtDiffusion.Predictor

variable {M : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Clamp a real argument to a closed panel. -/
def panelClamp (a b u : ℝ) : ℝ := min b (max a u)

theorem panelClamp_of_mem {a b u : ℝ} (hu : u ∈ Icc a b) :
    panelClamp a b u = u := by simp [panelClamp, max_eq_right hu.1, min_eq_right hu.2]

theorem panelClamp_of_le {a b u : ℝ} (hab : a ≤ b) (hu : u ≤ a) :
    panelClamp a b u = a := by simp [panelClamp, max_eq_left hu, min_eq_right hab]

theorem panelClamp_of_ge {a b u : ℝ} (hab : a ≤ b) (hu : b ≤ u) :
    panelClamp a b u = b := by
  simp [panelClamp, max_eq_right (hab.trans hu), min_eq_left hu]

theorem continuous_panelClamp (a b : ℝ) : Continuous (panelClamp a b) := by
  exact continuous_const.min (continuous_const.max continuous_id)

/-- An exact finite sum of primitive increments, with each panel clamped.
Outside the endpoint interval this is merely a convenient constant extension. -/
def piecewisePrimitive (x : Fin (M + 1) → ℝ) (A : Fin M → ℝ → E) (u : ℝ) : E :=
  ∑ i, (A i (panelClamp (x i.castSucc) (x i.succ) u) - A i (x i.castSucc))

/-- The accumulated integrals of panels strictly preceding `i`. -/
def primitivePrefix (x : Fin (M + 1) → ℝ) (A : Fin M → ℝ → E) (i : Fin M) : E :=
  ∑ k, if k < i then A k (x k.succ) - A k (x k.castSucc) else 0

theorem continuous_piecewisePrimitive (x : Fin (M + 1) → ℝ) (A : Fin M → ℝ → E)
    (hA : ∀ i, Continuous (A i)) : Continuous (piecewisePrimitive x A) := by
  apply continuous_finsetSum
  intro i _
  exact ((hA i).comp (continuous_panelClamp _ _)).sub continuous_const

/-- The sum is zero on the whole half-line before its first panel. -/
theorem piecewisePrimitive_of_le (x : Fin (M + 1) → ℝ) (hx : Monotone x)
    (A : Fin M → ℝ → E) {u : ℝ} (hu : u ≤ x 0) : piecewisePrimitive x A u = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [panelClamp_of_le (hx (by exact Nat.le_succ _)) (hu.trans (hx (Fin.zero_le _)))]
  exact sub_self _

/-- On any closed panel the global sum is a fixed prefix plus its own primitive. -/
theorem piecewisePrimitive_on_panel (x : Fin (M + 1) → ℝ) (hx : Monotone x)
    (A : Fin M → ℝ → E) (i : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    piecewisePrimitive x A u = primitivePrefix x A i + (A i u - A i (x i.castSucc)) := by
  classical
  have hterm (k : Fin M) :
      A k (panelClamp (x k.castSucc) (x k.succ) u) - A k (x k.castSucc) =
        (if k < i then A k (x k.succ) - A k (x k.castSucc) else 0) +
        (if k = i then A i u - A i (x i.castSucc) else 0) := by
    rcases lt_trichotomy k i with hki | rfl | hik
    · have hsep : x k.succ ≤ x i.castSucc := hx (by exact hki)
      rw [panelClamp_of_ge (hx (by exact Nat.le_succ _)) (hsep.trans hu.1)]
      simp [hki, ne_of_lt hki]
    · rw [panelClamp_of_mem hu]
      simp
    · have hsep : x i.succ ≤ x k.castSucc := hx (by exact hik)
      rw [panelClamp_of_le (hx (by exact Nat.le_succ _)) (hu.2.trans hsep)]
      simp [not_lt_of_gt hik, ne_of_gt hik]
  simp only [piecewisePrimitive, hterm, Finset.sum_add_distrib]
  simp [primitivePrefix]

variable [NormedSpace ℝ E]

/-- The actual derivative from within a closed panel, including either endpoint. -/
theorem hasDerivWithinAt_piecewisePrimitive (x : Fin (M + 1) → ℝ) (hx : Monotone x)
    (A : Fin M → ℝ → E) (i : Fin M) {u : ℝ} {v : E}
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) (hA : HasDerivAt (A i) v u) :
    HasDerivWithinAt (piecewisePrimitive x A) v (Icc (x i.castSucc) (x i.succ)) u := by
  have hp := ((hA.sub_const (A i (x i.castSucc))).const_add (primitivePrefix x A i)).hasDerivWithinAt (s := Icc (x i.castSucc) (x i.succ))
  exact hp.congr_of_mem (fun z hz => piecewisePrimitive_on_panel x hx A i hz) hu

/-- At an interior point the derivative is an ordinary two-sided derivative. -/
theorem hasDerivAt_piecewisePrimitive (x : Fin (M + 1) → ℝ) (hx : Monotone x)
    (A : Fin M → ℝ → E) (i : Fin M) {u : ℝ} {v : E}
    (hu : u ∈ Ioo (x i.castSucc) (x i.succ)) (hA : HasDerivAt (A i) v u) :
    HasDerivAt (piecewisePrimitive x A) v u := by
  exact (hasDerivWithinAt_piecewisePrimitive x hx A i ⟨hu.1.le, hu.2.le⟩ hA).hasDerivAt
    (Icc_mem_nhds hu.1 hu.2)

/-- The right derivative at a panel's left endpoint, with a genuine half-line filter. -/
theorem hasDerivWithinAt_piecewisePrimitive_right (x : Fin (M + 1) → ℝ)
    (hx : StrictMono x) (A : Fin M → ℝ → E) (i : Fin M) {v : E}
    (hA : HasDerivAt (A i) v (x i.castSucc)) :
    HasDerivWithinAt (piecewisePrimitive x A) v (Ici (x i.castSucc)) (x i.castSucc) := by
  have hab : x i.castSucc < x i.succ := hx (by exact Nat.lt_succ_self _)
  have h := hasDerivWithinAt_piecewisePrimitive x hx.monotone A i ⟨le_rfl, hab.le⟩ hA
  simpa only [HasDerivWithinAt, nhdsWithin_Icc_eq_nhdsGE hab] using h

/-- The left derivative at a panel's right endpoint, with a genuine half-line filter. -/
theorem hasDerivWithinAt_piecewisePrimitive_left (x : Fin (M + 1) → ℝ)
    (hx : StrictMono x) (A : Fin M → ℝ → E) (i : Fin M) {v : E}
    (hA : HasDerivAt (A i) v (x i.succ)) :
    HasDerivWithinAt (piecewisePrimitive x A) v (Iic (x i.succ)) (x i.succ) := by
  have hab : x i.castSucc < x i.succ := hx (by exact Nat.lt_succ_self _)
  have h := hasDerivWithinAt_piecewisePrimitive x hx.monotone A i ⟨hab.le, le_rfl⟩ hA
  simpa only [HasDerivWithinAt, nhdsWithin_Icc_eq_nhdsLE hab] using h

end SqrtDiffusion.Predictor
