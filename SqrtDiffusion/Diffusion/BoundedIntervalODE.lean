import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall

/-! # Whole-interval bounded-field existence and interval derivative interfaces

The actual reverse field's obligations are discharged in the downstream truncation proof.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open Set Filter
open scoped Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

 theorem exists_bounded_interval_ode (f : ℝ → E → E) {a b : ℝ} (hab : a ≤ b)
    (x : E) (B K : ℝ≥0)
    (hLip : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hCont : ∀ y, ContinuousOn (fun t => f t y) (Icc a b))
    (hB : ∀ t ∈ Icc a b, ∀ y, ‖f t y‖ ≤ B) :
    ∃ y : ℝ → E, y a = x ∧ ContinuousOn y (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t := by
  let t₀ : Icc a b := ⟨a, le_rfl, hab⟩
  let A : ℝ≥0 := ⟨B * (b-a), mul_nonneg B.coe_nonneg (sub_nonneg.mpr hab)⟩
  have hp : IsPicardLindelof f t₀ x A 0 B K := {
    lipschitzOnWith := fun t ht => (hLip t ht).lipschitzOnWith
    continuousOn := fun y _ => hCont y
    norm_le := fun t ht y _ => hB t ht y
    mul_max_le := by
      dsimp [t₀, A]
      rw [sub_self, max_eq_left (sub_nonneg.mpr hab), sub_zero]
      exact le_rfl
  }
  obtain ⟨y, hy, hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨y, hy, fun t ht => (hd t ht).continuousWithinAt, hd⟩

 omit [CompleteSpace E] in
 theorem hasDerivWithinAt_Ici_of_Icc {a b t : ℝ} {f : ℝ → E} {v : E}
    (ht : t ∈ Ico a b) (hf : HasDerivWithinAt f v (Icc a b) t) :
    HasDerivWithinAt f v (Ici t) t := by
  apply hf.mono_of_mem_nhdsWithin
  exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)

 omit [CompleteSpace E] in
 theorem interval_ode_norm_le {a b : ℝ} {y y' : ℝ → E} {δ C ε : ℝ}
    (hc : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t)
    (ha : ‖y a‖ ≤ δ)
    (hbound : ∀ t ∈ Icc a b, ‖y' t‖ ≤ C*‖y t‖+ε) :
    ∀ t ∈ Icc a b, ‖y t‖ ≤ gronwallBound δ C ε (t-a) := by
  apply norm_le_gronwallBound_of_norm_deriv_right_le hc
  · intro t ht
    exact hasDerivWithinAt_Ici_of_Icc ht (hd t ⟨ht.1, ht.2.le⟩)
  · exact ha
  · intro t ht
    exact hbound t ⟨ht.1, ht.2.le⟩

 theorem gronwallBound_nonneg {δ C ε T : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hT : 0 ≤ T) : 0 ≤ gronwallBound δ C ε T := by
  have h := gronwallBound_mono hδ hε hC hT
  rw [gronwallBound_x0] at h
  exact hδ.trans h

end SqrtDiffusion.Diffusion
