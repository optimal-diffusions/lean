import SqrtDiffusion.Simulation.DriftCoefficientBounds

/-! # Literal bounded-drift source subdivision and local smallness

These scalar definitions are the original prescribed count and moment order.
They are not an implemented long-interval sampler or a diffusion-law claim.
-/
noncomputable section
namespace SqrtDiffusion.Simulation

/-- The source keeps at least one interval, including beta=0. -/
def driftSubdivisionCount (Cbd β H p : ℝ) : ℕ := max 1 ⌈Cbd*β^2*H*p⌉₊

/-- The original real moment order used for the long interval. -/
def driftSourceMomentOrder (Cbd β H ε : ℝ) : ℝ :=
  Cbd*(1+Real.log (Cbd*(1+β^2*H)/ε))

theorem one_le_driftSubdivisionCount (Cbd β H p : ℝ) :
    1 ≤ driftSubdivisionCount Cbd β H p := le_max_left _ _

@[simp] theorem driftSubdivisionCount_zero_beta (Cbd H p : ℝ) :
    driftSubdivisionCount Cbd 0 H p = 1 := by simp [driftSubdivisionCount]

theorem driftSubdivisionCount_pos (Cbd β H p : ℝ) :
    0 < (driftSubdivisionCount Cbd β H p : ℝ) := by
  exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (one_le_driftSubdivisionCount Cbd β H p))

theorem driftSubdivision_width_pos {Cbd β H p : ℝ} (hH : 0 < H) :
    0 < H/(driftSubdivisionCount Cbd β H p : ℝ) :=
  div_pos hH (driftSubdivisionCount_pos _ _ _ _)

/-- The original ceiling supplies the local scale, without division by beta. -/
theorem driftSubdivision_smallness {Cbd β H p : ℝ}
    (hC : 128 ≤ Cbd) (hH : 0 < H) (hp : 2 ≤ p) :
    β^2*(H/(driftSubdivisionCount Cbd β H p : ℝ))*p ≤ 1/128 := by
  have hk := Nat.le_ceil (Cbd*β^2*H*p)
  have hceilNat : ⌈Cbd*β^2*H*p⌉₊ ≤ driftSubdivisionCount Cbd β H p := le_max_right _ _
  have hceil : (⌈Cbd*β^2*H*p⌉₊:ℝ) ≤ (driftSubdivisionCount Cbd β H p : ℝ) :=
    Nat.cast_le.mpr hceilNat
  have hp0 : 0 ≤ p := by linarith
  have hnon : 0 ≤ β^2*H*p := by positivity
  have hm := mul_le_mul_of_nonneg_right hC hnon
  have hbound : 128*(β^2*H*p) ≤ driftSubdivisionCount Cbd β H p := by nlinarith
  have he : β^2*(H/(driftSubdivisionCount Cbd β H p : ℝ))*p =
      (β^2*H*p)/(driftSubdivisionCount Cbd β H p : ℝ) := by ring
  rw [he,div_le_iff₀ (driftSubdivisionCount_pos _ _ _ _)]
  linarith

/-- The original logarithm has argument at least one, at the prescribed accuracy. -/
theorem driftSourceMomentOrder_ge_two {Cbd β H ε : ℝ}
    (hC : 128 ≤ Cbd) (hH : 0 < H) (hε : 0 < ε) (hεhi : ε < 1/4) :
    2 ≤ driftSourceMomentOrder Cbd β H ε := by
  have hCpos : 0 ≤ Cbd := by linarith
  have hn : 0 ≤ β^2*H := by positivity
  have ha : 1 ≤ Cbd*(1+β^2*H)/ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hl := Real.log_nonneg ha
  unfold driftSourceMomentOrder
  nlinarith

/-- Substituting the original moment choice discharges both local numerical guards. -/
theorem driftSourceSubdivision_guards {Cbd β H ε : ℝ}
    (hC : 128 ≤ Cbd) (hH : 0 < H) (hε : 0 < ε) (hεhi : ε < 1/4) :
    let p := driftSourceMomentOrder Cbd β H ε
    let h := H/(driftSubdivisionCount Cbd β H p : ℝ)
    2 ≤ p ∧ 0 < h ∧ β^2*h*p ≤ 1/128 := by
  have hp := driftSourceMomentOrder_ge_two (β := β) hC hH hε hεhi
  exact ⟨hp,driftSubdivision_width_pos hH,driftSubdivision_smallness hC hH hp⟩

end SqrtDiffusion.Simulation
