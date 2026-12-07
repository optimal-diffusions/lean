import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A fixed-radius limit on genuinely varying probability spaces

Only honest scalar tail premises enter this generic helper. An actual
consumer must derive them, including the unconditional forcing-error limit.
Measurability is not needed for the stronger outer-measure implication;
actual path consumers separately have measurable norm events.
-/
noncomputable section
namespace SqrtDiffusion
open MeasureTheory Filter
open scoped Topology

/-- Fix the radius first, then its finite comparison coefficient, then the mesh.
Neither exit tail is multiplied by the radius-dependent coefficient. -/
theorem tendsto_probability_of_fixed_radius {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)]
    (P : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (P n)]
    (X Y err dist : ∀ n,Ω n → ℝ) {B : ℝ} (hB : 0≤B)
    (hX : ∀ e : ℝ,0<e → ∃ R : ℝ,0<R ∧ ∀ n,(P n).real {ω | R<X n ω}≤e)
    (hY : ∀ n R,0<R → (P n).real {ω | R<Y n ω}≤B/R^2)
    (hlocal : ∀ R : ℝ,0<R → ∃ C : ℝ,0<C ∧ ∀ n r,0<r →
      (P n).real {ω | r<dist n ω}≤(P n).real {ω | R<X n ω}+
        (P n).real {ω | R<Y n ω}+(P n).real {ω | r/C<err n ω})
    (herror : ∀ r : ℝ,0<r → Tendsto (fun n => (P n).real {ω | r<err n ω}) atTop (𝓝 0)) :
    ∀ r : ℝ,0<r → Tendsto (fun n => (P n).real {ω | r<dist n ω}) atTop (𝓝 0) := by
  intro r hr
  apply tendsto_order.mpr
  constructor
  · intro l hl
    exact Eventually.of_forall (fun _ => lt_of_lt_of_le hl measureReal_nonneg)
  · intro e he
    obtain ⟨R0,hR0,hX0⟩ := hX (e/4) (by positivity)
    let R := max R0 (1+4*B/e)
    have hR0R : R0≤R := le_max_left _ _
    have hR : 0<R := lt_of_lt_of_le hR0 hR0R
    have hlarge : 1+4*B/e≤R := le_max_right _ _
    have hR1 : 1≤R := by
      have hd : 0≤4*B/e := by positivity
      linarith
    have hBR : B≤(e/4)*R := by
      have hd : 4*B/e≤R := by linarith
      have hh := (div_le_iff₀ he).mp hd
      nlinarith
    have hBR2 : B/R^2≤e/4 := by
      apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
      exact hBR.trans (mul_le_mul_of_nonneg_left (by nlinarith : R≤R^2) (by positivity))
    obtain ⟨C,hC,hbound⟩ := hlocal R hR
    have herrorSmall := (tendsto_order.mp (herror (r/C) (div_pos hr hC))).2 (e/4) (by positivity)
    filter_upwards [herrorSmall] with n hn
    have hXR : (P n).real {ω | R<X n ω}≤e/4 := by
      apply (measureReal_mono (show {ω | R<X n ω}⊆{ω | R0<X n ω} from ?_)).trans (hX0 n)
      intro ω hω
      exact lt_of_le_of_lt hR0R (show R<X n ω from hω)
    have hYR := (hY n R hR).trans hBR2
    have hd := hbound n r hr
    linarith

end SqrtDiffusion
