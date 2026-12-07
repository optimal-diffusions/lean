import SqrtDiffusion.Algorithm.InitialPartition
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Exact least dyadic refinement depth

The depth is the approved natural ceiling of log base two of coarse/fine.
It is unrelated to the predictor iteration count J. All threshold and final
child facts below are consequences of this formula and positive scales.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid

theorem mesh_strictAnti (g : ShiftedGrid) : StrictAnti g.mesh :=
  strictAnti_nat_of_succ_lt (fun n => by rw [g.mesh_succ]; linarith [g.mesh_pos n])

theorem mesh_injective (g : ShiftedGrid) : Function.Injective g.mesh := g.mesh_strictAnti.injective

def fineDepth (g : ShiftedGrid) (f : ℝ) : ℕ := ⌈Real.logb 2 (g.coarse / f)⌉₊

theorem fineDepth_le_iff (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) (n : ℕ) :
    g.fineDepth f ≤ n ↔ g.mesh n ≤ f := by
  rw [fineDepth, Nat.ceil_le,
    Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (div_pos g.coarse_pos hf),
    Real.rpow_natCast, div_le_iff₀ hf, mesh, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
  rw [mul_comm]

theorem lt_fineDepth_iff (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) (n : ℕ) :
    n < g.fineDepth f ↔ f < g.mesh n := by
  rw [← not_le, g.fineDepth_le_iff hf, not_le]

theorem fineDepth_eq_zero_iff (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) :
    g.fineDepth f = 0 ↔ g.coarse ≤ f := by
  rw [← Nat.le_zero, g.fineDepth_le_iff hf, mesh_zero]

theorem fineDepth_pos_iff (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) :
    0 < g.fineDepth f ↔ f < g.coarse := by
  simpa only [mesh_zero] using g.lt_fineDepth_iff hf 0

theorem fineDepth_mesh_le (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) :
    g.mesh (g.fineDepth f) ≤ f := (g.fineDepth_le_iff hf _).1 le_rfl

theorem fineDepth_minimal (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) :
    g.mesh (g.fineDepth f) ≤ f ∧ ∀ n < g.fineDepth f, f < g.mesh n :=
  ⟨g.fineDepth_mesh_le hf, fun n hn => (g.lt_fineDepth_iff hf n).1 hn⟩

theorem final_mesh_half (g : ShiftedGrid) {f : ℝ} (hK : 0 < g.fineDepth f) :
    g.mesh (g.fineDepth f) = g.mesh (g.fineDepth f - 1) / 2 := by
  have he : g.fineDepth f - 1 + 1 = g.fineDepth f := by omega
  exact (congrArg g.mesh he).symm.trans (g.mesh_succ _)

theorem final_fine_mesh_bounds (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    (hK : 0 < g.fineDepth f) : f / 2 < g.mesh (g.fineDepth f) ∧
      g.mesh (g.fineDepth f) ≤ f := by
  have hp := (g.lt_fineDepth_iff hf (g.fineDepth f - 1)).1 (by omega)
  refine ⟨?_, g.fineDepth_mesh_le hf⟩
  rw [g.final_mesh_half hK]
  linarith

theorem final_coarse_parent_bounds (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    (hK : 0 < g.fineDepth f) : f < g.mesh (g.fineDepth f - 1) ∧
      g.mesh (g.fineDepth f - 1) ≤ 2 * f := by
  have hl := (g.lt_fineDepth_iff hf (g.fineDepth f - 1)).1 (by omega)
  have hr := g.fineDepth_mesh_le hf
  rw [g.final_mesh_half hK] at hr
  exact ⟨hl, by linarith⟩

theorem fineDepth_pow_bounds (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    (hfc : f ≤ g.coarse) : g.coarse / f ≤ (2 : ℝ) ^ g.fineDepth f ∧
      (2 : ℝ) ^ g.fineDepth f < 2 * g.coarse / f := by
  have hid := g.pow_mul_mesh (g.fineDepth f)
  have hpow : (0 : ℝ) < 2 ^ g.fineDepth f := by positivity
  constructor
  · apply (div_le_iff₀ hf).2
    nlinarith [mul_le_mul_of_nonneg_left (g.fineDepth_mesh_le hf) hpow.le]
  · by_cases hK : g.fineDepth f = 0
    · have he := (g.fineDepth_eq_zero_iff hf).1 hK
      have hcf : g.coarse = f := le_antisymm he hfc
      simp only [hK, pow_zero, hcf]
      field_simp
      norm_num
    · have hhalf := (g.final_fine_mesh_bounds hf (Nat.pos_of_ne_zero hK)).1
      apply (lt_div_iff₀ hf).2
      nlinarith [mul_lt_mul_of_pos_left hhalf hpow]

end SqrtDiffusion.Algorithm.ShiftedGrid

namespace SqrtDiffusion.Algorithm
variable {c : Parameters.Constants} {data : Parameters.ProblemData}

theorem exact_fineDepth_formula (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) :
    (exactGrid s x hx0 hx1).fineDepth s.hF = ⌈Real.logb 2 (1 / s.hC)⌉₊ := by
  have he : s.hC / s.hF = 1 / s.hC := by
    rw [s.hF_eq_hC_sq]
    field_simp
  change ⌈Real.logb 2 (s.hC / s.hF)⌉₊ = _
  rw [he]

theorem exact_fineDepth_pos (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) : 0 < (exactGrid s x hx0 hx1).fineDepth s.hF :=
  ((exactGrid s x hx0 hx1).fineDepth_pos_iff s.hF_pos).2 s.hF_lt_hC

end SqrtDiffusion.Algorithm
