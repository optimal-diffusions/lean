import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Deterministic aligned uniform-grid selector

The site index is measured in units of the finest step. This implements the
largest aligned candidate in eq:grid-selector on the revised uniform grid,
without any stochastic accuracy or law-of-entrance assumptions. -/
noncomputable section

namespace SqrtDiffusion.Algorithm.UniformDyadicSelector

open Finset

def cells (j : ℕ) : ℕ := 2 ^ j

def step (hf : ℝ) (j : ℕ) : ℝ := (cells j : ℝ) * hf

def Allowed (N J i j : ℕ) : Prop :=
  j ≤ J ∧ cells j ∣ i ∧ i + cells j ≤ N

theorem cells_pos (j : ℕ) : 0 < cells j := by unfold cells; positivity

theorem cells_succ (j : ℕ) : cells (j+1) = 2 * cells j := by
  simp [cells, pow_succ, Nat.mul_comm]

theorem step_pos {hf : ℝ} (hhf : 0 < hf) (j : ℕ) : 0 < step hf j :=
  mul_pos (by exact_mod_cast cells_pos j) hhf

@[simp] theorem step_zero (hf : ℝ) : step hf 0 = hf := by simp [step, cells]

theorem step_succ (hf : ℝ) (j : ℕ) : step hf (j+1) = 2 * step hf j := by
  rw [step, step, cells_succ, Nat.cast_mul]
  ring

theorem allowed_zero {N J i : ℕ} (hi : i < N) : Allowed N J i 0 := by
  exact ⟨Nat.zero_le _, by simp [cells], by simpa [cells] using Nat.succ_le_of_lt hi⟩

theorem cells_le_of_le {j k : ℕ} (h : j ≤ k) : cells j ≤ cells k :=
  Nat.le_of_dvd (cells_pos k) (pow_dvd_pow 2 h)

theorem step_le_of_le {hf : ℝ} (hhf : 0 ≤ hf) {j k : ℕ} (h : j ≤ k) :
    step hf j ≤ step hf k :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast cells_le_of_le h) hhf

theorem allowed_of_le {N J i j k : ℕ} (h : j ≤ k) (hk : Allowed N J i k) :
    Allowed N J i j :=
  ⟨h.trans hk.1, (pow_dvd_pow 2 h).trans hk.2.1,
    (Nat.add_le_add_left (cells_le_of_le h) i).trans hk.2.2⟩

def catalogue (N J i : ℕ) : Finset ℕ := by
  classical
  exact (range (J+1)).filter (Allowed N J i)

theorem mem_catalogue {N J i j : ℕ} : j ∈ catalogue N J i ↔ Allowed N J i j := by
  classical
  unfold catalogue
  simp only [mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le h.1,h⟩⟩

def capacity {N : ℕ} (J i : ℕ) (hi : i < N) : ℕ :=
  (catalogue N J i).max' ⟨0, mem_catalogue.mpr (allowed_zero hi)⟩

theorem capacity_mem {N J i : ℕ} (hi : i < N) :
    Allowed N J i (capacity J i hi) :=
  mem_catalogue.mp (max'_mem _ _)

theorem le_capacity {N J i j : ℕ} (hi : i < N) (hj : Allowed N J i j) :
    j ≤ capacity J i hi :=
  le_max' _ _ (mem_catalogue.mpr hj)

theorem allowed_iff_le_capacity {N J i j : ℕ} (hi : i < N) :
    Allowed N J i j ↔ j ≤ capacity J i hi :=
  ⟨le_capacity hi, fun h => allowed_of_le h (capacity_mem hi)⟩

/-- The floor step is always allowed by the cap. For nonnegative F this is
multiplicative form of the reciprocal cap, including F=0. -/
def Pass (hf σ F : ℝ) (j : ℕ) : Prop :=
  j = 0 ∨ step hf j * F ≤ σ

def accepted (N J i : ℕ) (hf σ F : ℝ) : Finset ℕ := by
  classical
  exact (catalogue N J i).filter (Pass hf σ F)

theorem mem_accepted {N J i j : ℕ} {hf σ F : ℝ} :
    j ∈ accepted N J i hf σ F ↔ Allowed N J i j ∧ Pass hf σ F j := by
  classical
  simp only [accepted, mem_filter, mem_catalogue]

def chooseLevel {N : ℕ} (J i : ℕ) (hi : i < N) (hf σ F : ℝ) : ℕ :=
  (accepted N J i hf σ F).max' ⟨0, mem_accepted.mpr ⟨allowed_zero hi,Or.inl rfl⟩⟩

theorem chooseLevel_valid {N J i : ℕ} (hi : i < N) (hf σ F : ℝ) :
    Allowed N J i (chooseLevel J i hi hf σ F) ∧ Pass hf σ F (chooseLevel J i hi hf σ F) :=
  mem_accepted.mp (max'_mem _ _)

theorem le_chooseLevel {N J i j : ℕ} (hi : i < N) {hf σ F : ℝ}
    (hj : Allowed N J i j) (hp : Pass hf σ F j) :
    j ≤ chooseLevel J i hi hf σ F :=
  le_max' _ _ (mem_accepted.mpr ⟨hj,hp⟩)

theorem pass_iff_reciprocal {hf σ F : ℝ} (hhf : 0 < hf) (hF : 0 < F)
    (j : ℕ) :
    Pass hf σ F j ↔ step hf j ≤ max (σ/F) hf := by
  have hsmall : step hf j ≤ hf ↔ j = 0 := by
    constructor
    · intro h
      by_contra! hj
      have hpow : (2:ℕ) ≤ cells j := by
        simpa [cells] using cells_le_of_le (show 1 ≤ j by omega)
      have hpow' : (2:ℝ) ≤ (cells j : ℝ) := by exact_mod_cast hpow
      change (cells j : ℝ) * hf ≤ hf at h
      nlinarith [mul_nonneg (sub_nonneg.mpr hpow') hhf.le]
    · rintro rfl
      simp
  rw [Pass, le_max_iff, hsmall, or_comm, le_div_iff₀ hF]

theorem chooseLevel_zero_estimate {N J i : ℕ} (hi : i < N) (hf : ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    chooseLevel J i hi hf σ 0 = capacity J i hi := by
  apply le_antisymm
  · exact le_capacity hi (chooseLevel_valid hi hf σ 0).1
  · apply le_chooseLevel hi (capacity_mem hi)
    right
    simpa using hσ

theorem chooseLevel_forced {N J i : ℕ} (hi : i < N) (hf σ F : ℝ)
    (hcap : capacity J i hi = 0) : chooseLevel J i hi hf σ F = 0 := by
  have h := le_capacity hi (chooseLevel_valid (J := J) hi hf σ F).1
  omega

theorem parent_rejected {N J i : ℕ} (hi : i < N) {hf σ F : ℝ}
    (hcoarse : chooseLevel J i hi hf σ F < capacity J i hi) :
    σ < step hf (chooseLevel J i hi hf σ F + 1) * F := by
  have ha : Allowed N J i (chooseLevel J i hi hf σ F + 1) :=
    (allowed_iff_le_capacity hi).2 hcoarse
  by_contra! hp
  have h := le_chooseLevel hi ha (Or.inr hp)
  omega

theorem chooseLevel_progress {N J i : ℕ} (hi : i < N) (hf σ F : ℝ) :
    let j := chooseLevel J i hi hf σ F
    cells j ∣ i ∧ cells j ∣ i + cells j ∧ i < i + cells j ∧ i + cells j ≤ N := by
  let j := chooseLevel J i hi hf σ F
  have hj : Allowed N J i j := (chooseLevel_valid hi hf σ F).1
  exact ⟨hj.2.1, Nat.dvd_add hj.2.1 (dvd_refl _),
    Nat.lt_add_of_pos_right (cells_pos j),hj.2.2⟩

/-- The comparison of frobenius norms supplies the selector's deterministic
upper and lower covariance guarantees. The upper bound is not asserted at the
forced finest step, and the lower bound is not asserted at the capacity. -/
theorem covariance_bounds {N J i : ℕ} (hi : i < N) {hf σ F C : ℝ}
    (hhf : 0 < hf) (hσ : 0 < σ)
    (hlo : (3/4:ℝ)*C - σ/(8*step hf (capacity J i hi)) ≤ F)
    (hhi : F ≤ (5/4:ℝ)*C + σ/(8*step hf (capacity J i hi))) :
    let j := chooseLevel J i hi hf σ F
    (0 < j → C ≤ (3/2:ℝ)*σ/step hf j ∧ C < 4*σ/step hf j) ∧
    (j < capacity J i hi → σ/(4*step hf j) < C) := by
  let j := chooseLevel J i hi hf σ F
  let h := step hf j
  let H := step hf (capacity J i hi)
  change (0 < j → C ≤ (3/2:ℝ)*σ/h ∧ C < 4*σ/h) ∧
    (j < capacity J i hi → σ/(4*h) < C)
  change (3/4:ℝ)*C - σ/(8*H) ≤ F at hlo
  change F ≤ (5/4:ℝ)*C + σ/(8*H) at hhi
  have hp : 0 < h := step_pos hhf _
  have hP : 0 < H := step_pos hhf _
  have hj := chooseLevel_valid (J := J) hi hf σ F
  have hstep : h ≤ H := step_le_of_le hhf.le (le_capacity hi hj.1)
  have hscale0 : (σ/(8*H))*h ≤ σ/8 := by
    have ha : 0 ≤ σ/(8*H) := by positivity
    calc
      _ ≤ (σ/(8*H))*H := mul_le_mul_of_nonneg_left hstep ha
      _ = _ := by field_simp
  constructor
  · intro hjpos
    have hjσ : h*F ≤ σ := hj.2.resolve_left (ne_of_gt hjpos)
    have h1 := mul_le_mul_of_nonneg_right hlo hp.le
    have hb : C*h ≤ (3/2:ℝ)*σ := by nlinarith
    exact ⟨(le_div_iff₀ hp).2 hb,(lt_div_iff₀ hp).2 (by linarith)⟩
  · intro hjcap
    have hr := parent_rejected hi hjcap
    rw [step_succ] at hr
    have hh : 2*h ≤ H := by
      have hmono := step_le_of_le hhf.le (show j+1 ≤ capacity J i hi from hjcap)
      rw [step_succ] at hmono
      exact hmono
    have hscale : (σ/(8*H))*h ≤ σ/16 := by
      have ha : 0 ≤ σ/(8*H) := by positivity
      have hm := mul_le_mul_of_nonneg_left hh ha
      have he : (σ/(8*H))*H = σ/8 := by field_simp
      rw [he] at hm
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right hhi hp.le
    apply (div_lt_iff₀ (by positivity : 0 < 4*h)).2
    change σ < C*(4*h)
    nlinarith

end SqrtDiffusion.Algorithm.UniformDyadicSelector
