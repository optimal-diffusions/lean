import SqrtDiffusion.Corrector.NovemberComputedGuide
import SqrtDiffusion.Diffusion.ReverseDriftRegularity
import SqrtDiffusion.Diffusion.LocallyBoundedDrift

/-! Relative Borel regularity of the actual predictor forcing and residual. -/

open MeasureTheory Set SqrtDiffusion.Diffusion
noncomputable section
namespace SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {r : ℕ}

private theorem measurable_glue {A : Type} [MeasurableSpace A]
    (clock : ℕ → ℝ) (cell : ℕ → ℝ → A) (a : A) (hc : ∀ i, Measurable (cell i)) (N : ℕ) :
    Measurable (glue clock cell a N) := by
  induction N with
  | zero => exact measurable_const
  | succ i ih => exact ih.ite measurableSet_Iic (hc i)

private theorem bounded_glue_on_compact (clock : ℕ → ℝ) (cell : ℕ → ℝ → E)
    (a : E) (hc : ∀ i, Continuous (cell i)) (N : ℕ) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ‖glue clock cell a N u‖ ≤ C := by
  induction N with
  | zero => exact ⟨‖a‖,norm_nonneg _,fun _ _ => le_rfl⟩
  | succ i ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨C,hc'⟩ := (hK.bddAbove_image (hc i).norm.continuousOn)
    refine ⟨max B C,hB.trans (le_max_left _ _),?_⟩
    intro u hu
    by_cases ht : u ≤ clock i
    · simp only [glue,ht,ite_true]
      exact (hb u hu).trans (le_max_left _ _)
    · simp only [glue,ht,ite_false]
      exact (hc' ⟨u,hu,rfl⟩).trans (le_max_right _ _)

set_option maxHeartbeats 1000000 in
theorem computedGuideForce_measurable
    (m : NodalMesh r) (w : CellWeights m) (z cache : E) (oracle : ℕ → E → E)
    (hweight : ∀ j, Continuous (w.weight j)) (N : ℕ) (η : ℝ) :
    Measurable (computedGuideForce m w z cache oracle N η) := by
  have hg : Measurable (glue m.time (causalVelocity m w z cache oracle) 0 N) :=
    measurable_glue _ _ _ (fun i => (continuous_causalVelocity m w z cache oracle i hweight).measurable) N
  have hLag : Measurable (lag η) := (continuous_const.mul continuous_id).measurable
  have hC1 : Continuous (fun u : ℝ => (1+η)*Real.exp u) := continuous_const.mul Real.continuous_exp
  have hC2 : Continuous (fun u : ℝ => (1-η)*(scale η u)⁻¹) := by
    unfold scale
    simp_rw [← Real.exp_neg]
    fun_prop
  unfold computedGuideForce forcing
  exact (hC1.measurable.smul measurable_const).add
    (hC2.measurable.smul ((hg.comp hLag).sub ((Real.measurable_exp.comp hLag).smul measurable_const)))

set_option maxHeartbeats 1200000 in
theorem computedGuideForce_bounded
    (m : NodalMesh r) (w : CellWeights m) (z cache : E) (oracle : ℕ → E → E)
    (hweight : ∀ j, Continuous (w.weight j)) (N : ℕ) (η h : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc 0 h, ‖computedGuideForce m w z cache oracle N η u‖ ≤ C := by
  let vel := causalVelocity m w z cache oracle
  have hl : Continuous (lag η) := continuous_const.mul continuous_id
  have hC1 : Continuous (fun u : ℝ => (1+η)*Real.exp u) := continuous_const.mul Real.continuous_exp
  have hC2 : Continuous (fun u : ℝ => (1-η)*(scale η u)⁻¹) := by
    unfold scale
    simp_rw [← Real.exp_neg]
    fun_prop
  have hW : IsCompact ((lag η) '' (Icc 0 h)) := isCompact_Icc.image hl
  obtain ⟨D,_,hDV⟩ := bounded_glue_on_compact m.time vel 0
    (fun i => continuous_causalVelocity m w z cache oracle i hweight) N hW
  let vB := fun u => ‖((1+η)*Real.exp u) • cache‖ +
    |(1-η)*(scale η u)⁻¹| *(D+‖Real.exp (lag η u) • cache‖)
  have hcont : Continuous vB :=
    (hC1.smul continuous_const).norm.add
      (hC2.abs.mul (continuous_const.add ((Real.continuous_exp.comp hl).smul continuous_const).norm))
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := h)).bddAbove_image hcont.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun u hu => ?_⟩
  apply le_trans _ ((hB ⟨u,hu,rfl⟩).trans (le_max_left _ _))
  unfold computedGuideForce forcing vB
  apply (norm_add_le _ _).trans
  apply add_le_add_right
  rw [norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add_left (hDV _ ⟨u,hu,rfl⟩) _)

theorem locallyBounded_add_bounded_time {h : ℝ} (a : ℝ → E)
    (f : ℝ → E → E) (hc : Continuous (Function.uncurry f))
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 h, ‖a t‖ ≤ B) :
    IsLocallyBoundedDrift h (fun t y => f t y + a t) := by
  obtain ⟨B,hB,hb⟩ := hb
  let nf := fun p : Icc 0 h × E => ‖f p.1 p.2‖
  have hn : Continuous nf := (hc.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).norm
  intro p
  let U := nf ⁻¹' Iio (nf p+1)
  refine ⟨U,isOpen_Iio.preimage hn,show p ∈ U from lt_add_one (nf p),B+(nf p+1),?_,?_⟩
  · exact add_nonneg hB (by dsimp [nf]; positivity)
  · intro q hq
    change nf q < nf p+1 at hq
    exact (norm_add_le _ _).trans (add_comm B _ ▸ add_le_add hq.le (hb q.1 q.1.property))

end SqrtDiffusion.Corrector.November
