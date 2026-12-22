import SqrtDiffusion.Diffusion.BrownianPredictableDyadicSampling

/-! Dyadic exits are rounded upward, including both endpoints.
Their cell indices retain a finite chronological partition. -/
noncomputable section
open Set Filter
open scoped Topology
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {a b : ℝ}

def roundIndex (hab : a<b) (n : ℕ) (t : Icc a b) : Fin (2^n+1) :=
  ⟨Nat.ceil (((2:ℝ)^n)*(t.val-a)/(b-a)),by
    have H : Nat.ceil (((2:ℝ)^n)*(t.val-a)/(b-a))≤2^n := by
      apply Nat.ceil_le.mpr
      push_cast
      apply (div_le_iff₀ (sub_pos.mpr hab)).2
      nlinarith [mul_le_mul_of_nonneg_left t.property.2 (pow_nonneg (by norm_num : (0:ℝ)≤2) n)]
    omega⟩

def roundTime (hab : a<b) (n : ℕ) (t : Icc a b) : Icc a b :=
  brownianApproximationTimes hab.le n (roundIndex hab n t)

theorem roundIndex_le_iff (hab : a<b) (n : ℕ) (t : Icc a b) (j : Fin (2^n+1)) :
    roundIndex hab n t≤j ↔ t≤brownianApproximationTimes hab.le n j := by
  change Nat.ceil (((2:ℝ)^n)*(t.val-a)/(b-a))≤j.val ↔
    t.val≤a+(b-a)*((j.val:ℝ)/(2:ℝ)^n)
  rw [Nat.ceil_le]
  have hp : 0<(2:ℝ)^n:=by positivity
  rw [div_le_iff₀ (sub_pos.mpr hab)]
  constructor
  · intro H
    have H':=mul_le_mul_of_nonneg_right H (inv_nonneg.mpr hp.le)
    field_simp at H' ⊢
    nlinarith
  · intro H
    have H':=mul_le_mul_of_nonneg_right H hp.le
    field_simp at H'
    nlinarith

theorem roundTime_bounds (hab : a<b) (n : ℕ) (t : Icc a b) :
    t.val≤(roundTime hab n t).val ∧ (roundTime hab n t).val≤t.val+dyadicMeshWidth a b n := by
  have hp : 0<(2:ℝ)^n:=by positivity
  have hba : 0<b-a:=sub_pos.mpr hab
  have H:=Nat.le_ceil (((2:ℝ)^n)*(t.val-a)/(b-a))
  have H':=(Nat.ceil_lt_add_one (show 0≤((2:ℝ)^n)*(t.val-a)/(b-a) by have ht:=t.property.1; positivity)).le
  have h1:=mul_le_mul_of_nonneg_left H (show 0≤(b-a)/(2:ℝ)^n by positivity)
  have h2:=mul_le_mul_of_nonneg_left H' (show 0≤(b-a)/(2:ℝ)^n by positivity)
  unfold roundTime brownianApproximationTimes gridTime gridPoint roundIndex dyadicMeshWidth
  constructor <;> field_simp at h1 h2 ⊢ <;> nlinarith

theorem tendsto_roundTime (hab : a<b) (t : Icc a b) :
    Tendsto (fun n => roundTime hab n t) atTop (𝓝 t) := by
  apply tendsto_subtype_rng.mpr
  have H : Tendsto (fun n => t.val+dyadicMeshWidth a b n) atTop (𝓝 t.val) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_dyadicMeshWidth a b)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
    (fun n => (roundTime_bounds hab n t).1) (fun n => (roundTime_bounds hab n t).2)

end SqrtDiffusion.CurrentMatching.Stopped
