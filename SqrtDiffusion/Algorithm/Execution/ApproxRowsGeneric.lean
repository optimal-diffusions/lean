import SqrtDiffusion.Predictor.Retained.Picard

/-! # The retained Picard iteration with a field for each round

`Predictor.retainedPicard` applies one field `F u x` in every round.  The approximate-score program
draws fresh Gaussians in every round, so round `k` has its own realized estimate field `F k`
(`ApproxPicardSemantics.lean`).  At the node `x_0 = s + τ₀` the correction vanishes, hence every
iterate has the same nominal point `(x_0, Z^E(x_0))` there and different rounds return different
estimates: no single field reproduces the program for `K_Pic ≥ 2`.  The recurrence below is the exact
analogue with `F : ℕ → ℝ → V → V`; a round-independent field recovers `retainedPicard`
(`approxPicardRows_const`).
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N M : ℕ}

/-- `Z^{[k+1]} = Z^E + 𝒰 f^{[k]}` with `f^{[k]}(u_{ι,j}) = F_k(u_{ι,j}, Z^{[k]}(u_{ι,j})) - e^{u-s} m`:
round `k` reads its own field `F k`. -/
def approxPicardRows (hN : 0 < N) (s : ℝ) (mesh : Fin (M + 1) → ℝ) (z m : V)
    (F : ℕ → ℝ → V → V) : ℕ → ℝ → V
  | 0 => directEulerCurve s z m
  | k + 1 => fun u => directEulerCurve s z m u + retainedCorrection hN s mesh
      (retainedNodalData hN s mesh m (F k) (approxPicardRows hN s mesh z m F k)) u

theorem approxPicardRows_zero (hN : 0 < N) (s : ℝ) (mesh : Fin (M + 1) → ℝ) (z m : V)
    (F : ℕ → ℝ → V → V) : approxPicardRows hN s mesh z m F 0 = directEulerCurve s z m := rfl

theorem approxPicardRows_succ (hN : 0 < N) (s : ℝ) (mesh : Fin (M + 1) → ℝ) (z m : V)
    (F : ℕ → ℝ → V → V) (k : ℕ) (u : ℝ) :
    approxPicardRows hN s mesh z m F (k + 1) u = directEulerCurve s z m u +
      retainedCorrection hN s mesh
        (retainedNodalData hN s mesh m (F k) (approxPicardRows hN s mesh z m F k)) u := rfl

/-- A round-independent field gives exactly `Predictor.retainedPicard`. -/
theorem approxPicardRows_const (hN : 0 < N) (s : ℝ) (mesh : Fin (M + 1) → ℝ) (z m : V)
    (F : ℝ → V → V) (k : ℕ) :
    approxPicardRows hN s mesh z m (fun _ => F) k = retainedPicard hN s mesh z m F k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext u
    rw [retainedPicard_succ, approxPicardRows_succ, ih]

/-- Difference of the round-dependent and exact-field updates. -/
theorem approxPicardRows_succ_sub (hN : 0 < N) (s : ℝ) (mesh : Fin (M + 1) → ℝ) (z m m' : V)
    (F : ℝ → V → V) (F' : ℕ → ℝ → V → V) (k : ℕ) (u : ℝ) :
    approxPicardRows hN s mesh z m' F' (k + 1) u - retainedPicard hN s mesh z m F (k + 1) u =
      (directEulerCurve s z m' u - directEulerCurve s z m u) +
        retainedCorrection hN s mesh
          (retainedNodalData hN s mesh m' (F' k) (approxPicardRows hN s mesh z m' F' k) -
            retainedNodalData hN s mesh m F (retainedPicard hN s mesh z m F k)) u := by
  rw [approxPicardRows_succ, retainedPicard_succ, retainedCorrection_sub]
  abel

end SqrtDiffusion.Algorithm.Execution
