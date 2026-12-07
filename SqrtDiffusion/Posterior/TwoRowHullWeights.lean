import SqrtDiffusion.Posterior.TrajectoryNeighborhood.Coefficients

/-! # Splitting auxiliary coefficients between two rows at the same start

The reference posterior stays implicit. The common Euler coefficient is kept
once, and no baseline or auxiliary weight is added to the total mass.
-/
noncomputable section
open scoped BigOperators
namespace SqrtDiffusion.Posterior
variable {κ : Type*} [Fintype κ]

/-- The Boolean selects a row; the real chord coefficient scales its auxiliary weights. -/
def twoRowHullWeight (sigma : κ → ℂ) (lam : ℝ) : Bool × κ → ℂ
  | (false,i) => (1-lam : ℝ)*sigma i
  | (true,i) => (lam:ℂ)*sigma i

/-- Splitting duplicates the family but preserves its total coefficient exactly. -/
theorem sum_twoRowHullWeight (sigma : κ → ℂ) (lam : ℝ) :
    ∑ i,twoRowHullWeight sigma lam i=∑ i,sigma i := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,twoRowHullWeight,←Finset.mul_sum]
  push_cast
  ring

/-- The same Euler-offset coefficient and cap work at every real chord point. -/
theorem twoRowHullWeight_coefficients {sigma : κ → ℂ} {c : ℂ} {cbar : ℝ}
    (hsigma : HullCoefficients sigma c cbar) {lam : ℝ} (hlam : lam∈Set.Icc (0:ℝ) 1) :
    HullCoefficients (twoRowHullWeight sigma lam) c cbar := by
  have hscale (t : ℝ) (ht : 0≤t) (i : κ) :
      0≤((t:ℂ)*sigma i).re ∧ |((t:ℂ)*sigma i).im|≤((t:ℂ)*sigma i).re := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.mul_im,add_zero,abs_mul,abs_of_nonneg ht]
    exact ⟨mul_nonneg ht (hsigma.re_nonneg i),mul_le_mul_of_nonneg_left (hsigma.im_le i) ht⟩
  have hsector (i : Bool × κ) : 0≤(twoRowHullWeight sigma lam i).re ∧
      |(twoRowHullWeight sigma lam i).im|≤(twoRowHullWeight sigma lam i).re := by
    rcases i with ⟨side,i⟩
    cases side
    · exact hscale (1-lam) (by linarith [hlam.2]) i
    · exact hscale lam hlam.1 i
  exact ⟨fun i => (hsector i).1,fun i => (hsector i).2,
    by rw [sum_twoRowHullWeight]; exact hsigma.mass,hsigma.c_le⟩

omit [Fintype κ] in
theorem twoRowHullWeight_zero (sigma : κ → ℂ) :
    (∀ i,twoRowHullWeight sigma 0 (false,i)=sigma i) ∧
      (∀ i,twoRowHullWeight sigma 0 (true,i)=0) := by
  constructor <;> intro i <;> simp [twoRowHullWeight]

omit [Fintype κ] in
theorem twoRowHullWeight_one (sigma : κ → ℂ) :
    (∀ i,twoRowHullWeight sigma 1 (false,i)=0) ∧
      (∀ i,twoRowHullWeight sigma 1 (true,i)=sigma i) := by
  constructor <;> intro i <;> simp [twoRowHullWeight]

end SqrtDiffusion.Posterior
