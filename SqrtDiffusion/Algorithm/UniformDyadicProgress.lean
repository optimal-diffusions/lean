import SqrtDiffusion.Algorithm.UniformDyadicSelector

/-! Source-facing real alignment, disjoint intervals, and literal finite progress
for the revised uniform dyadic catalogue. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.UniformDyadicSelector

def site (uMin hf : ℝ) (i : ℕ) : ℝ := uMin + (i : ℝ)*hf

/-- Starting at a nonnegative grid index, the natural multiplier is equivalent
to the manuscript's integer alignment condition. -/
theorem allowed_iff_physical {N J i j : ℕ} {uMin hf : ℝ} (hhf : 0 < hf) :
    Allowed N J i j ↔ j ≤ J ∧
      (∃ n : ℕ, site uMin hf i - uMin = (n : ℝ)*step hf j) ∧
      site uMin hf i + step hf j ≤ site uMin hf N := by
  constructor
  · rintro ⟨hj, ⟨n, hn⟩, hend⟩
    refine ⟨hj, ⟨n, ?_⟩, ?_⟩
    · simp [site, step, hn, Nat.cast_mul]
      ring
    · have hk : ((i + cells j : ℕ) : ℝ) ≤ N := by exact_mod_cast hend
      dsimp [site, step]
      push_cast at hk
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) hhf.le]
  · rintro ⟨hj, ⟨n, hn⟩, hend⟩
    refine ⟨hj, ⟨n, ?_⟩, ?_⟩
    · have hn' : (i : ℝ) * hf = ((cells j : ℝ) * (n : ℝ)) * hf := by
        dsimp [site,step] at hn
        calc
          _ = uMin + (i : ℝ)*hf - uMin := by ring
          _ = _ := hn.trans (by ring)
      have hcast : (i : ℝ) = (cells j : ℝ) * n := mul_right_cancel₀ (ne_of_gt hhf) hn'
      exact_mod_cast hcast
    · dsimp [site,step] at hend
      have he : ((i : ℝ)+(cells j : ℝ))*hf ≤ (N : ℝ)*hf := by linarith
      have hi : (i : ℝ)+(cells j : ℝ) ≤ N := le_of_mul_le_mul_right he hhf
      exact_mod_cast hi

/-- Positive step intervals of the same dyadic level have disjoint interiors. -/
theorem end_le_next_aligned {i k j : ℕ} (hi : cells j ∣ i)
    (hk : cells j ∣ k) (h : i < k) : i + cells j ≤ k := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hk
  rw [ha,hb] at h ⊢
  have hab : a < b := by
    by_contra! hle
    exact (not_lt_of_ge (Nat.mul_le_mul_left (cells j) hle)) h
  simpa [Nat.mul_succ] using Nat.mul_le_mul_left (cells j) (Nat.succ_le_of_lt hab)

def nextIndex (N J : ℕ) (hf σ F : ℝ) (i : ℕ) : ℕ :=
  if hi : i < N then i+cells (chooseLevel J i hi hf σ F) else i

theorem nextIndex_le {N J i : ℕ} (hf σ F : ℝ) (hi : i ≤ N) :
    nextIndex N J hf σ F i ≤ N := by
  unfold nextIndex
  split
  next h => exact (chooseLevel_progress h hf σ F).2.2.2
  next _ => exact hi

theorem lt_nextIndex {N J i : ℕ} (hf σ F : ℝ) (hi : i < N) :
    i < nextIndex N J hf σ F i := by
  rw [nextIndex, dite_eq_left hi]
  exact (chooseLevel_progress hi hf σ F).2.2.1

@[simp] theorem nextIndex_terminal (N J : ℕ) (hf σ F : ℝ) :
    nextIndex N J hf σ F N = N := by simp [nextIndex]

/-- A stream of estimates may be arbitrary. The deterministic worst-case step
cap does not depend on the accuracy of this stream. -/
def run (N J : ℕ) (hf σ : ℝ) (est : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | t+1 => nextIndex N J hf σ (est t) (run N J hf σ est t)

theorem run_le (N J : ℕ) (hf σ : ℝ) (est : ℕ → ℝ) (t : ℕ) :
    run N J hf σ est t ≤ N := by
  induction t with
  | zero => simp [run]
  | succ t ht =>
    rw [run]
    exact nextIndex_le _ _ _ ht

theorem le_run (N J : ℕ) (hf σ : ℝ) (est : ℕ → ℝ) (t : ℕ) (ht : t ≤ N) :
    t ≤ run N J hf σ est t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have hprev := ih (by omega)
    have hbound := run_le N J hf σ est t
    by_cases hsite : run N J hf σ est t < N
    · have hx := lt_nextIndex hf σ (est t) (J := J) hsite
      rw [run]
      omega
    · have hx : run N J hf σ est t = N := by omega
      rw [run, hx, nextIndex_terminal]
      exact ht

theorem run_terminal (N J : ℕ) (hf σ : ℝ) (est : ℕ → ℝ) :
    run N J hf σ est N = N :=
  le_antisymm (run_le N J hf σ est N) (le_run N J hf σ est N le_rfl)

end SqrtDiffusion.Algorithm.UniformDyadicSelector
