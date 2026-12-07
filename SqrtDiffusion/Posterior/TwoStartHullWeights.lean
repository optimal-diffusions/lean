import SqrtDiffusion.Posterior.TrajectoryNeighborhood.Coefficients

/-! # The literal combined two-start hull weights, before the Euler-offset tilt -/
noncomputable section
open scoped BigOperators
namespace SqrtDiffusion.Posterior
variable {κ : Type*} [Fintype κ]

/-- The chord parameter is independent of the auxiliary test-segment parameter. -/
def twoStartHullWeight (σ : κ → ℂ) (lam : ℝ) : Bool × Option κ → ℂ
  | (false, none) => (1-lam : ℝ) * (1-∑ i, σ i)
  | (true, none) => (lam : ℂ) * (1-∑ i, σ i)
  | (false, some i) => (1-lam : ℝ) * σ i
  | (true, some i) => (lam : ℂ) * σ i

theorem sum_twoStartHullWeight (σ : κ → ℂ) (lam : ℝ) :
    ∑ i, twoStartHullWeight σ lam i = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fintype.sum_option, twoStartHullWeight, ← Finset.mul_sum]
  push_cast
  ring

theorem twoStartHullWeight_sector {σ : κ → ℂ} {c : ℂ} {cbar : ℝ}
    (hσ : HullCoefficients σ c cbar) {lam : ℝ} (hlam : lam∈Set.Icc (0:ℝ) 1) :
    ∀ i, 0≤(twoStartHullWeight σ lam i).re ∧
      |(twoStartHullWeight σ lam i).im|≤(twoStartHullWeight σ lam i).re := by
  have hs : |(∑ i, σ i).im|≤∑ i, (σ i).re := by
    rw [Complex.im_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => hσ.im_le i))
  have hr : ∑ i, (σ i).re≤2001/6000 := hσ.sum_re_le
  have hbase : 0≤(1-∑ i, σ i).re ∧ |(1-∑ i, σ i).im|≤(1-∑ i, σ i).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.re_sum, Complex.sub_im,
      Complex.one_im, zero_sub, abs_neg]
    constructor <;> linarith
  have hscale (t : ℝ) (ht : 0≤t) (v : ℂ) (hv : 0≤v.re ∧ |v.im|≤v.re) :
      0≤((t:ℂ)*v).re ∧ |((t:ℂ)*v).im|≤((t:ℂ)*v).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.mul_im, add_zero, abs_mul, abs_of_nonneg ht]
    exact ⟨mul_nonneg ht hv.1,mul_le_mul_of_nonneg_left hv.2 ht⟩
  rintro ⟨side,a⟩
  cases side <;> cases a with
  | none => exact hscale _ (by first | exact hlam.1 | linarith [hlam.2]) _ hbase
  | some i => exact hscale _ (by first | exact hlam.1 | linarith [hlam.2]) _ ⟨hσ.re_nonneg i,hσ.im_le i⟩

theorem twoStartHullWeight_zero (σ : κ → ℂ) :
    (∀ a, twoStartHullWeight σ 0 (true,a)=0) ∧
      twoStartHullWeight σ 0 (false,none)=1-∑ i, σ i ∧
      (∀ i, twoStartHullWeight σ 0 (false,some i)=σ i) := by
  constructor
  · intro a; cases a <;> simp [twoStartHullWeight]
  · constructor <;> simp [twoStartHullWeight]

theorem twoStartHullWeight_one (σ : κ → ℂ) :
    (∀ a, twoStartHullWeight σ 1 (false,a)=0) ∧
      twoStartHullWeight σ 1 (true,none)=1-∑ i, σ i ∧
      (∀ i, twoStartHullWeight σ 1 (true,some i)=σ i) := by
  constructor
  · intro a; cases a <;> simp [twoStartHullWeight]
  · constructor <;> simp [twoStartHullWeight]

end SqrtDiffusion.Posterior
