import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Equality of fixed laws from proximity on varying experiments

The probability carriers may depend on n. Bounded characters supply genuine
integrability without moment assumptions or a common probability space.
-/
noncomputable section
namespace SqrtDiffusion
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped ENNReal Topology
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The actual dual character is globally Lipschitz with the dual operator norm. -/
theorem norm_probCharDual_sub_le (L : StrongDual ℝ E) (x y : E) :
    ‖probCharDual L x-probCharDual L y‖ ≤ ‖L‖*‖x-y‖ := by
  have he : probCharDual L x-probCharDual L y =
      Complex.exp ((L y:ℂ)*Complex.I)*(Complex.exp (((L x-L y:ℝ):ℂ)*Complex.I)-1) := by
    simp only [probCharDual_apply,mul_sub,mul_one,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  have hb := Real.norm_exp_I_mul_ofReal_sub_one_le (x := L x-L y)
  rw [mul_comm Complex.I] at hb
  exact hb.trans (by simpa only [← map_sub] using L.le_opNorm (x-y))

/-- Genuine bounded character integrability under an arbitrary probability carrier. -/
theorem integrable_probCharDual_comp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : StrongDual ℝ E)
    {X : Ω → E} (hX : Measurable X) : Integrable (fun ω => probCharDual L (X ω)) P := by
  apply (integrable_const (1:ℝ)).mono' ((probCharDual L).continuous.measurable.comp hX).aestronglyMeasurable
  exact ae_of_all _ (fun ω => (Complex.norm_exp_ofReal_mul_I (L (X ω))).le)

/-- A strict good/bad split bounds the difference of the actual mapped laws' characters. -/
theorem norm_charFunDual_map_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : Measurable X) (hY : Measurable Y) (L : StrongDual ℝ E)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    ‖charFunDual (P.map X) L-charFunDual (P.map Y) L‖ ≤
      ‖L‖*epsilon+2*P.real {ω | epsilon < ‖X ω-Y ω‖} := by
  classical
  let bad := {ω | epsilon < ‖X ω-Y ω‖}
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const (hX.sub hY).norm
  have hxi := integrable_probCharDual_comp P L hX
  have hyi := integrable_probCharDual_comp P L hY
  have hi : Integrable (bad.indicator (fun _ => (2:ℝ))) P :=
    (integrable_const 2).indicator hbad
  have henv : Integrable (fun ω => ‖L‖*epsilon+bad.indicator (fun _ => (2:ℝ)) ω) P :=
    (integrable_const _).add hi
  have hb (ω : Ω) : ‖probCharDual L (X ω)-probCharDual L (Y ω)‖ ≤
      ‖L‖*epsilon+bad.indicator (fun _ => (2:ℝ)) ω := by
    by_cases hw : ω ∈ bad
    · rw [indicator_of_mem hw]
      have hh := norm_sub_le (probCharDual L (X ω)) (probCharDual L (Y ω))
      simp only [probCharDual_apply,Complex.norm_exp_ofReal_mul_I] at hh
      exact hh.trans (by nlinarith [mul_nonneg (norm_nonneg L) hepsilon])
    · rw [indicator_of_notMem hw,add_zero]
      have hd : ‖X ω-Y ω‖ ≤ epsilon := le_of_not_gt hw
      exact (norm_probCharDual_sub_le L (X ω) (Y ω)).trans
        (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  change ‖(∫ z, probCharDual L z ∂P.map X)-(∫ z, probCharDual L z ∂P.map Y)‖ ≤ _
  rw [integral_map hX.aemeasurable (probCharDual L).continuous.measurable.aestronglyMeasurable,
    integral_map hY.aemeasurable (probCharDual L).continuous.measurable.aestronglyMeasurable,
    ← integral_sub hxi hyi]
  apply (norm_integral_le_of_norm_le henv (ae_of_all _ hb)).trans_eq
  rw [integral_add (integrable_const _) hi,integral_const,integral_indicator_const _ hbad]
  simp only [probReal_univ,smul_eq_mul,one_mul,mul_comm]
  rfl

/-- Proximity in probability on genuinely varying carriers identifies the two fixed laws. -/
theorem measure_eq_of_varying_proximity {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X Y : ∀ n, Ω n → E) (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    {mu nu : Measure E} [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (hmu : ∀ n, (P n).map (X n) = mu) (hnu : ∀ n, (P n).map (Y n) = nu)
    (hclose : ∀ epsilon > 0,
      Tendsto (fun n => (P n).real {ω | epsilon < ‖X n ω-Y n ω‖}) atTop (𝓝 0)) : mu = nu := by
  apply Measure.ext_of_charFunDual
  funext L
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro r hr
  let epsilon := r/(‖L‖+1)
  have hepsilon : 0 < epsilon := by positivity
  have hb (n : ℕ) : ‖charFunDual mu L-charFunDual nu L‖ ≤
      ‖L‖*epsilon+2*(P n).real {ω | epsilon < ‖X n ω-Y n ω‖} := by
    rw [← hmu n,← hnu n]
    exact norm_charFunDual_map_sub_le (P n) (hX n) (hY n) L hepsilon.le
  have hl : Tendsto (fun n => ‖L‖*epsilon+2*(P n).real {ω | epsilon < ‖X n ω-Y n ω‖})
      atTop (𝓝 (‖L‖*epsilon)) := by
    simpa only [mul_zero,add_zero] using tendsto_const_nhds.add ((hclose epsilon hepsilon).const_mul 2)
  have hd := ge_of_tendsto hl (Eventually.of_forall hb)
  calc
    _ ≤ ‖L‖*epsilon := hd
    _ ≤ (‖L‖+1)*epsilon := by nlinarith [hepsilon.le]
    _ = 0+r := by dsimp [epsilon]; field_simp; ring

end SqrtDiffusion
