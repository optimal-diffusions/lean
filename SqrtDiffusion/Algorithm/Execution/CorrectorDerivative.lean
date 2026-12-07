import SqrtDiffusion.Algorithm.Execution.CorrectorJointMeasurable

/-! # Genuine piece and one-sided derivative identities

No equality between left and right derivatives at a join is asserted. The
finite exceptional set gives only a deterministic almost-everywhere statement.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Set MeasureTheory Filter
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
variable (z m : EuclideanSpace ℝ ι) (values : CoarseArray J ι)
include hh

theorem coarseStoredDerivative_at_left (i : Fin J) :
    let t := directCoarseEndpoint J s h i.castSucc
    coarseStoredDerivative hJ s h m (some values) t = Real.exp (t - s) • m + values i ⟨0, by omega⟩ := by
  dsimp only
  rw [coarseStoredDerivative_active hJ s hh m values (correctorPanelActive_left s hh i)]
  have hp := lobattoInterpolate_at_node hJ (sub_pos.mp (directCoarsePanel_width_pos J s hh i))
    (values i) ⟨0, by omega⟩
  rw [lobattoNode_first] at hp
  exact congrArg (fun v => Real.exp (directCoarseEndpoint J s h i.castSucc - s) • m + v) hp

theorem hasDerivWithinAt_coarseStoredEval_selected_right (i : Fin J) :
    let t := directCoarseEndpoint J s h i.castSucc
    HasDerivWithinAt (coarseStoredEval hJ s h z m (some values))
      (coarseStoredDerivative hJ s h m (some values) t) (Ici t) t := by
  dsimp only
  rw [coarseStoredDerivative_at_left hJ s hh m values i]
  exact coarseStored_right hJ s hh z m values i

theorem coarseStoredDerivative_at_final :
    coarseStoredDerivative hJ s h m (some values) (s + h) =
      Real.exp h • m + values ⟨J - 1, by omega⟩ ⟨J - 1, by omega⟩ := by
  let i : Fin J := ⟨J - 1, by omega⟩
  have hi : i.succ = Fin.last J := Fin.ext (by dsimp [i]; omega)
  have hp := lobattoInterpolate_at_node hJ (sub_pos.mp (directCoarsePanel_width_pos J s hh i))
    (values i) ⟨J - 1, by omega⟩
  rw [lobattoNode_last, hi, directCoarseEndpoint_last] at hp
  rw [coarseStoredDerivative_final hJ s m values]
  change Real.exp (s + h - s) • m + lobattoInterpolate hJ
    (directCoarseEndpoint J s h i.castSucc) (directCoarseEndpoint J s h i.succ) (values i) (s + h) = _
  rw [hi, directCoarseEndpoint_last, show s + h - s = h by ring, hp]

theorem hasDerivWithinAt_coarseStoredEval_selected_final :
    HasDerivWithinAt (coarseStoredEval hJ s h z m (some values))
      (coarseStoredDerivative hJ s h m (some values) (s + h)) (Iic (s + h)) (s + h) := by
  let i : Fin J := ⟨J - 1, by omega⟩
  have hi : i.succ = Fin.last J := Fin.ext (by dsimp [i]; omega)
  have hd := coarseStored_left hJ s hh z m values i
  dsimp only at hd
  rw [hi, directCoarseEndpoint_last] at hd
  rw [coarseStoredDerivative_at_final hJ s hh m values]
  simpa only [add_sub_cancel_left] using hd

theorem hasDerivAt_coarseStoredEval_startup {u : ℝ} (hu : u < s + directCoarseStartup J h) :
    HasDerivAt (coarseStoredEval hJ s h z m (some values))
      (coarseStoredDerivative hJ s h m (some values) u) u := by
  rw [coarseStoredDerivative_before_startup hJ s hh m values hu]
  apply (hasDerivAt_directEulerCurve s z m u).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hu] with t ht
  exact coarseStoredEval_startup hJ s hh z m (some values) ht.le

omit hh in
def correctorJoins (J : ℕ) (s h : ℝ) : Set ℝ := range (directCoarseEndpoint J s h)

omit hh in
theorem correctorJoins_finite (J : ℕ) (s h : ℝ) : (correctorJoins J s h).Finite := finite_range _

omit hh in
theorem ae_not_mem_correctorJoins (J : ℕ) (s h : ℝ) : ∀ᵐ u : ℝ, u ∉ correctorJoins J s h := by
  exact ae_iff.mpr (by simpa using (correctorJoins_finite J s h).measure_zero volume)

theorem hasDerivAt_coarseStoredEval_off_joins {u : ℝ} (hu : u ∈ Icc s (s + h))
    (hne : u ∉ correctorJoins J s h) :
    HasDerivAt (coarseStoredEval hJ s h z m (some values))
      (coarseStoredDerivative hJ s h m (some values) u) u := by
  by_cases hs : u < s + directCoarseStartup J h
  · exact hasDerivAt_coarseStoredEval_startup hJ s hh z m values hs
  · have hp : u ∈ ⋃ i : Fin J, directCoarsePanel J s h i := by
      rw [iUnion_directCoarsePanel hJ s hh]
      exact ⟨le_of_not_gt hs, hu.2⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have hl : directCoarseEndpoint J s h i.castSucc ≠ u := fun he => hne ⟨i.castSucc, he⟩
    have hr : directCoarseEndpoint J s h i.succ ≠ u := fun he => hne ⟨i.succ, he⟩
    exact hasDerivAt_coarseStoredEval_panel hJ s hh z m values i ⟨lt_of_le_of_ne hi.1 hl, lt_of_le_of_ne hi.2 hr.symm⟩

theorem ae_hasDerivAt_correctorStoredEval (stored : CorrectorStored J ι) :
    ∀ᵐ u : ℝ, u ∈ Icc s (s + h) →
      HasDerivAt (correctorStoredEval hJ s h z m stored) (correctorStoredDerivative hJ s h m stored u) u := by
  filter_upwards [ae_not_mem_correctorJoins J s h] with u hu hmem
  rcases stored with v | v
  · exact hasDerivAt_fineStoredEval hJ s h z m v u
  · cases v with
    | none =>
      change HasDerivAt (fun t => directEulerCurve s z m t + 0) (Real.exp (u - s) • m + 0) u
      simpa only [add_zero] using hasDerivAt_directEulerCurve s z m u
    | some values => exact hasDerivAt_coarseStoredEval_off_joins hJ s hh z m values hmem hu

omit hh [Fintype ι] in
/-- Altering only the finite join values gives time-a.e. equality, not an SDE-law theorem. -/
theorem ae_eq_of_eq_off_correctorJoins {f g : ℝ → E}
    (heq : ∀ u, u ∉ correctorJoins J s h → f u = g u) : f =ᵐ[volume] g := by
  filter_upwards [ae_not_mem_correctorJoins J s h] with u hu
  exact heq u hu

end SqrtDiffusion.Algorithm.Execution
