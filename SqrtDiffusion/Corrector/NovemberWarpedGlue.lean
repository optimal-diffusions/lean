import SqrtDiffusion.Predictor.NovemberCausalGlue

/-! Warping the deterministic finite selector by a positive time scale
preserves the selected cell and commutes with pointwise calculations. -/

noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {A B : Type}

theorem glue_warp_positive (clock : ℕ → ℝ) (cell : ℕ → ℝ → A) (initial : A)
    {scale : ℝ} (hs : 0 < scale) (N : ℕ) (t : ℝ) :
    glue (fun i => clock i/scale) (fun i u => cell i (scale*u)) initial N t =
      glue clock cell initial N (scale*t) := by
  induction N with
  | zero => rfl
  | succ i ih =>
    have he : t ≤ clock i/scale ↔ scale*t ≤ clock i := by
      rw [le_div_iff₀ hs, mul_comm]
    by_cases ht : t ≤ clock i/scale
    · have ht' := he.mp ht
      simp [glue,ht,ht',ih]
    · have ht' : ¬ scale*t ≤ clock i := fun h => ht (he.mpr h)
      simp [glue,ht,ht']

theorem glue_map_at (clock : ℕ → ℝ) (cell : ℕ → ℝ → A) (initial : A)
    (f : ℝ → A → B) (N : ℕ) (t : ℝ) :
    glue clock (fun i u => f u (cell i u)) (f t initial) N t =
      f t (glue clock cell initial N t) := by
  induction N with
  | zero => rfl
  | succ i ih =>
    by_cases h : t ≤ clock i <;> simp [glue,h,ih]

theorem glue_pair_at (clock : ℕ → ℝ) (f : ℕ → ℝ → A) (g : ℕ → ℝ → B)
    (a : A) (b : B) (N : ℕ) (t : ℝ) :
    glue clock (fun i u => (f i u,g i u)) (a,b) N t =
      (glue clock f a N t,glue clock g b N t) := by
  induction N with
  | zero => rfl
  | succ i ih =>
    by_cases h : t ≤ clock i <;> simp [glue,h,ih]

theorem glue_init_irrelevant (clock : ℕ → ℝ) (cell : ℕ → ℝ → A) (a b : A)
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : clock 0 < t) :
    glue clock cell a N t = glue clock cell b N t := by
  induction N with
  | zero => omega
  | succ i ih =>
    by_cases h : t ≤ clock i
    · have hi : 0 < i := by
        by_contra hn
        have he : i = 0 := by omega
        exact (not_le_of_gt ht) (he ▸ h)
      simpa [glue,h] using ih hi
    · simp [glue,h]

end SqrtDiffusion.Predictor.NovemberCausal
