import SqrtDiffusion.Diffusion.ProgressiveAverageBasic
import Mathlib.Probability.Process.Adapted

/-! # Raw-pastCoefficient adaptation of the genuine backward average

The pastCoefficient coefficient is measured with the original `F t`, not with the
ambient sigma algebra or an almost-sure completion.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion.ProgressiveAverage
open MeasureTheory Set
variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {a b K : ℝ} (F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))

/-- Original coefficients restricted to a literal earlier closed interval. -/
def pastCoefficient (f : Icc a b → Ω → E) (t : Icc a b) (u : Icc a (t : ℝ)) (ω : Ω) : E :=
  f ⟨u.val, u.2.1, u.2.2.trans t.2.2⟩ ω

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem measurable_prefix (f : Icc a b → Ω → E) (hf : IsProgressive F f) (t : Icc a b) :
    Measurable[(inferInstance : MeasurableSpace (Icc a (t : ℝ))).prod (F t)]
      (fun p : Icc a (t : ℝ) × Ω => pastCoefficient f t p.1 p.2) := by
  let R : Icc a (t : ℝ) → Iic t := fun u =>
    ⟨⟨u.val, u.2.1, u.2.2.trans t.2.2⟩, u.2.2⟩
  have hR : Measurable R := by fun_prop
  exact (hf t).comp ((hR.comp measurable_fst).prodMk measurable_snd)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem measurable_process (hab : a ≤ b) (f : Icc a b → Ω → E) (hf : IsProgressive F f) :
    Measurable (fun p : Icc a b × Ω => f p.1 p.2) := by
  let t : Icc a b := ⟨b, hab, le_rfl⟩
  have hm := measurable_prefix F f hf t
  have he : (fun p : Icc a b × Ω => pastCoefficient f t p.1 p.2) =
      (fun p : Icc a b × Ω => f p.1 p.2) := rfl
  rw [he] at hm
  apply hm.mono ?_ le_rfl
  exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (F.le t))

omit [MeasurableSpace Ω] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem intervalZero_prefix (f : Icc a b → Ω → E) (t : Icc a b) {u : ℝ}
    (hut : u ≤ t) (ω : Ω) : intervalZero (pastCoefficient f t) u ω = intervalZero f u ω := by
  by_cases ha : a ≤ u
  · have hsmall : u ∈ Icc a (t : ℝ) := ⟨ha, hut⟩
    have hbig : u ∈ Icc a b := ⟨ha, hut.trans t.2.2⟩
    simp [intervalZero, hsmall, hbig, pastCoefficient]
  · simp [intervalZero, show u ∉ Icc a (t : ℝ) from fun h => ha h.1,
      show u ∉ Icc a b from fun h => ha h.1]

omit [MeasurableSpace Ω] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
theorem backward_prefix {δ : ℝ} (hδ : 0 < δ) (f : Icc a b → Ω → E)
    (t : Icc a b) (ω : Ω) :
    backward δ (intervalZero (pastCoefficient f t)) t ω = backward δ (intervalZero f) t ω := by
  unfold backward
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (sub_le_self (t : ℝ) hδ.le)] at hu
  exact intervalZero_prefix f t hu.2 ω

theorem measurable_backward_at {δ : ℝ} (hδ : 0 < δ) (f : Icc a b → Ω → E)
    (hf : IsProgressive F f) (t : Icc a b) :
    Measurable[F t] (fun ω => backward δ (intervalZero f) t ω) := by
  have hp := measurable_prefix F f hf t
  let : MeasurableSpace Ω := F t
  have hm := measurable_backward hδ (intervalZero (pastCoefficient f t))
    (measurable_intervalZero (pastCoefficient f t) hp)
  have ht : Measurable (fun ω : Ω => backward δ (intervalZero (pastCoefficient f t)) t ω) :=
    hm.comp (measurable_const.prodMk measurable_id)
  simpa only [backward_prefix hδ f t] using ht

theorem stronglyAdapted_backward {δ : ℝ} (hδ : 0 < δ) (f : Icc a b → Ω → E)
    (hf : IsProgressive F f) :
    StronglyAdapted F (fun t ω => backward δ (intervalZero f) t ω) :=
  fun t => (measurable_backward_at F hδ f hf t).stronglyMeasurable

theorem stronglyProgressive_backward (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (f : Icc a b → Ω → E) (hf : IsProgressive F f)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖f t ω‖ ≤ K) :
    IsStronglyProgressive F (fun t ω => backward δ (intervalZero f) t ω) := by
  apply (stronglyAdapted_backward F hδ f hf).isStronglyProgressive_of_continuous
  intro ω
  exact (continuous_backward δ (intervalZero f) ω
    (integrable_intervalZero f (measurable_process F hab f hf) hK hbound ω)).comp
      continuous_subtype_val

end SqrtDiffusion.Diffusion.ProgressiveAverage
