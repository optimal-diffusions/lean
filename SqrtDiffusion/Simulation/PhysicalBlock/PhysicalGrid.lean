import SqrtDiffusion.Algorithm.V3GeneralPhysical
import SqrtDiffusion.Algorithm.Execution.CorrectorSubdivisionLocalRenyi

/-!
# Physical states on an equal physical grid, read through the prefix summary

Frozen source `top_down_proof.tex`, SHA256
491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f,
`thm:bounded-drift` (line 387) and `app:bounded` (line 2625): the local step
partitions the *physical* window `[0, h]` into `k` equal blocks. The existing
composition (`V3GeneralBoundedMain.bounded_drift_general`) subdivides the
transformed Brownian clock instead.

This file supplies the target-side bookkeeping for the physical partition.

* `bdPhysState` is the physical state `X_t = γ(t) + e^{-α t} √(2η) W_{σ(t)}`,
  written through the clock `bdClock` so that it is uniform in `α ≥ 0`. It is
  stated on an arbitrary Brownian horizon `B ≥ bdClock α h`; the two bridges
  `bdPhysState_eq_physState` and `bdPhysState_eq_physState0` identify it with
  the existing `physState` (`α > 0`) and `physState0` (`α = 0`), with no
  transport of the path type.
* `physGridSummary_eq` is the factorization of the physical grid reading
  through the existing prefix-summary machinery: reading the physical states at
  the equal physical times `t_i = i·h/k` is the affine shear `physShear` applied
  to `scaledPrefixSummary ∘ prefixObservation` at the physical cut
  `bdClock α t_n`. This is the physical analogue of
  `SqrtDiffusion.Simulation.OneCoin.equalStep_summary_eq`.

No law, accuracy or cost claim is made here.
-/

noncomputable section

namespace SqrtDiffusion.Simulation.PhysicalBlock

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Algorithm.Execution (correctorClock)
open SqrtDiffusion.Simulation.OneCoin (equalStepTime)

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]

/-! ### The clock node and the physical state, uniformly in `α ≥ 0` -/

/-- The Brownian time `σ(t) = bdClock α t` at which the physical state at
physical time `t ∈ [0, h]` reads the driving path, as a point of an arbitrary
Brownian horizon `[0, B]` containing `σ(h)`. Times outside the window are
clamped, exactly as in `physicalClockNode`. -/
def bdPhysNode {α h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h) {B : ℝ}
    (hB : bdClock α h ≤ B) (t : ℝ) : Icc (0 : ℝ) B :=
  ⟨bdClock α (projIcc 0 h hh t),
    bdClock_nonneg hα (projIcc 0 h hh t).property.1,
    le_trans (monotone_bdClock hα (projIcc 0 h hh t).property.2) hB⟩

@[simp] theorem bdPhysNode_val {α h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h) {B : ℝ}
    (hB : bdClock α h ≤ B) (t : ℝ) :
    (bdPhysNode hα hh hB t : ℝ) = bdClock α (projIcc 0 h hh t) := rfl

/-- The physical state `X_t = γ(t) + e^{-α t} √(2η) W_{σ(t)}` of the reduced
Brownian coordinate, written through `bdClock` so that it is uniform in
`α ≥ 0`. -/
def bdPhysState {α h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h) {B : ℝ} (hB : bdClock α h ≤ B)
    (γ : H → ℝ → EuclideanSpace ℝ ι) (η : ℝ)
    (ω : H × VectorPath 0 B ι) (t : ℝ) : EuclideanSpace ℝ ι :=
  γ ω.1 t + Real.exp (-α * t) • (Real.sqrt (2 * η) • ω.2 (bdPhysNode hα hh hB t))

theorem measurable_bdPhysState {α h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h) {B : ℝ}
    (hB : bdClock α h ≤ B) {γ : H → ℝ → EuclideanSpace ℝ ι}
    (hγ : Measurable (fun p : H × ℝ => γ p.1 p.2)) (η : ℝ) (t : ℝ) :
    Measurable (fun ω : H × VectorPath 0 B ι => bdPhysState hα hh hB γ η ω t) :=
  ((hγ.comp (measurable_id.prodMk measurable_const)).comp measurable_fst).add
    ((((ContinuousMap.measurable_eval (bdPhysNode hα hh hB t)).comp
      measurable_snd).const_smul (Real.sqrt (2 * η))).const_smul (Real.exp (-α * t)))

/-! ### Bridges to the two existing physical states -/

/-- Positive damping: the clock node of `bdPhysState` is `physicalClockNode`. -/
theorem bdPhysNode_pos {α h : ℝ} (hα : 0 < α) (hh : 0 ≤ h) (t : ℝ) :
    bdPhysNode hα.le hh (le_of_eq (bdClock_pos_damping hα h)) t
      = physicalClockNode hα hh t :=
  Subtype.ext (bdClock_pos_damping hα _)

omit [MeasurableSpace H] in
/-- Positive damping: `bdPhysState` is the existing `physState`. -/
theorem bdPhysState_eq_physState {α h : ℝ} (hα : 0 < α) (hh : 0 ≤ h)
    (γ : H → ℝ → EuclideanSpace ℝ ι) (η : ℝ)
    (ω : H × VectorPath 0 (correctorClock α h) ι) (t : ℝ) :
    bdPhysState (η := η) hα.le hh (le_of_eq (bdClock_pos_damping hα h)) γ ω t
      = physState (η := η) hα hh γ ω t := by
  rw [bdPhysState, physState, bdPhysNode_pos hα hh t]

/-- Zero damping: the clock node of `bdPhysState` is the clamped physical time. -/
theorem bdPhysNode_zero {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    bdPhysNode (le_refl (0 : ℝ)) hh (le_of_eq (bdClock_zero_damping h)) t
      = projIcc 0 h hh t :=
  Subtype.ext (bdClock_zero_damping _)

omit [MeasurableSpace H] in
/-- Zero damping: `bdPhysState` is the existing `physState0`. -/
theorem bdPhysState_eq_physState0 {h : ℝ} (hh : 0 ≤ h)
    (γ : H → ℝ → EuclideanSpace ℝ ι) (η : ℝ)
    (ω : H × VectorPath 0 h ι) (t : ℝ) :
    bdPhysState (α := 0) (η := η) (le_refl (0 : ℝ)) hh
        (le_of_eq (bdClock_zero_damping h)) γ ω t
      = physState0 (γ := γ) hh η ω t := by
  rw [bdPhysState, physState0, bdPhysNode_zero hh t]
  simp

/-! ### Clock gaps of the physical grid -/

/-- The clock is strictly increasing for every damping `α ≥ 0`. -/
theorem strictMono_bdClock {α : ℝ} (hα : 0 ≤ α) : StrictMono (bdClock α) := by
  rcases hα.eq_or_lt with h | h
  · subst h; intro x y hxy; simpa [bdClock] using hxy
  · intro x y hxy
    simpa [bdClock, h.ne'] using
      SqrtDiffusion.Algorithm.Execution.correctorClock_strictMono h hxy

/-- A clock gap inside the window `[0, h]` costs at most the factor `e^{2αh}`
over the physical gap. -/
theorem bdClock_gap_le {α h s t : ℝ} (hα : 0 ≤ α) (hst : s ≤ t) (hth : t ≤ h) :
    bdClock α t - bdClock α s ≤ Real.exp (2 * α * h) * (t - s) := by
  rcases hα.eq_or_lt with hz | hpos
  · subst hz; simp [bdClock_zero_damping]
  · rw [bdClock_pos_damping hpos, bdClock_pos_damping hpos, correctorClock, correctorClock]
    have h2 : (0 : ℝ) < 2 * α := by linarith
    have hdiff : (Real.exp (2 * α * t) - 1) / (2 * α) - (Real.exp (2 * α * s) - 1) / (2 * α)
        = (Real.exp (2 * α * t) - Real.exp (2 * α * s)) / (2 * α) := by
      field_simp
      ring
    rw [hdiff, div_le_iff₀ h2]
    have hkey : Real.exp (2 * α * t) - Real.exp (2 * α * s)
        ≤ Real.exp (2 * α * t) * (2 * α * t - 2 * α * s) := by
      have hx := Real.add_one_le_exp (2 * α * s - 2 * α * t)
      have hpos' : (0 : ℝ) < Real.exp (2 * α * t) := Real.exp_pos _
      have := mul_le_mul_of_nonneg_left hx hpos'.le
      rw [← Real.exp_add] at this
      have hsimp : 2 * α * t + (2 * α * s - 2 * α * t) = 2 * α * s := by ring
      rw [hsimp] at this
      nlinarith [this]
    have hmono : Real.exp (2 * α * t) ≤ Real.exp (2 * α * h) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hgap : (0 : ℝ) ≤ 2 * α * t - 2 * α * s := by nlinarith
    nlinarith [hkey, hmono, hgap]

/-- Grid form of the clock gap bound: consecutive physical grid points are at
most `e^{2αh}·h/k` apart on the clock. -/
theorem bdClock_grid_gap_le {α h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h) {k n : ℕ} (hn : n < k) :
    bdClock α (equalStepTime h k (n + 1)) - bdClock α (equalStepTime h k n)
      ≤ Real.exp (2 * α * h) * (h / (k : ℝ)) := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le n) hn
  have hδ : 0 ≤ h / (k : ℝ) := div_nonneg hh (Nat.cast_nonneg k)
  have hst : equalStepTime h k n ≤ equalStepTime h k (n + 1) := by
    simp only [equalStepTime, Nat.cast_add, Nat.cast_one]
    nlinarith [hδ]
  have hth : equalStepTime h k (n + 1) ≤ h := by
    have hle : ((n : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hn
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    have he : (k : ℝ) * (h / (k : ℝ)) = h := by field_simp
    have := mul_le_mul_of_nonneg_right hle hδ
    simpa only [equalStepTime, Nat.cast_add, Nat.cast_one, he] using this
  have hgap : equalStepTime h k (n + 1) - equalStepTime h k n = h / (k : ℝ) :=
    SqrtDiffusion.Simulation.OneCoin.equalStepTime_gap h k n
  simpa only [hgap] using bdClock_gap_le (h := h) hα hst hth

/-- The clock cuts of the physical grid are strictly increasing when the window
is non-degenerate. -/
theorem bdClock_grid_lt {α h : ℝ} (hα : 0 ≤ α) (hh : 0 < h) {k n : ℕ} (hn : n < k) :
    bdClock α (equalStepTime h k n) < bdClock α (equalStepTime h k (n + 1)) := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le n) hn
  have hδ : 0 < h / (k : ℝ) := div_pos hh (by exact_mod_cast hk)
  refine strictMono_bdClock hα ?_
  simp only [equalStepTime, Nat.cast_add, Nat.cast_one]
  nlinarith [hδ]

/-! ### The equal physical grid -/

variable {d : ℕ}

/-- The physical cut after `n` equal physical blocks of `[0, h]`: the Brownian
time `σ(n·h/k)`. -/
def physCut {α h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h) {B : ℝ} (hB : bdClock α h ≤ B)
    (k n : ℕ) : Icc (0 : ℝ) B :=
  bdPhysNode hα hh hB (equalStepTime h k n)

/-- The Brownian times of the physical grid points up to the `n`-th, as points
of `[0, σ(n·h/k)]`. -/
def physPastTimes {α h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h) {B : ℝ}
    (hB : bdClock α h ≤ B) (k n : ℕ) :
    Fin (n + 1) → Icc (0 : ℝ) (physCut hα hh hB k n).val := fun i =>
  ⟨bdClock α (projIcc 0 h hh (equalStepTime h k i.val)),
    bdClock_nonneg hα (projIcc 0 h hh (equalStepTime h k i.val)).property.1,
    monotone_bdClock hα (monotone_projIcc hh
      (by
        have hik : (i.val : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.le_of_lt_succ i.isLt
        exact mul_le_mul_of_nonneg_right hik (div_nonneg hh (Nat.cast_nonneg k))))⟩

@[simp] theorem physPastTimes_val {α h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h) {B : ℝ}
    (hB : bdClock α h ≤ B) (k n : ℕ) (i : Fin (n + 1)) :
    (physPastTimes hα hh hB k n i : ℝ)
      = bdClock α (projIcc 0 h hh (equalStepTime h k i.val)) := rfl

/-- The last grid time is the cut. -/
theorem physPastTimes_last {α h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h) {B : ℝ}
    (hB : bdClock α h ≤ B) (k n : ℕ) :
    (physPastTimes hα hh hB k n (Fin.last n) : ℝ) = (physCut hα hh hB k n : ℝ) := rfl

/-- Unclamped value of a grid time inside the window. -/
theorem physPastTimes_val_of_le {α h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h) {B : ℝ}
    (hB : bdClock α h ≤ B) {k n : ℕ} (hk : 0 < k) (i : Fin (n + 1)) (hi : i.val ≤ k) :
    (physPastTimes hα hh hB k n i : ℝ) = bdClock α (equalStepTime h k i.val) := by
  have hmem : equalStepTime h k i.val ∈ Icc (0 : ℝ) h := by
    have hδ : 0 ≤ h / (k : ℝ) := div_nonneg hh (Nat.cast_nonneg k)
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hδ, ?_⟩
    have hik : (i.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi
    have hle := mul_le_mul_of_nonneg_right hik hδ
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    have he : (k : ℝ) * (h / (k : ℝ)) = h := by field_simp
    exact hle.trans_eq he
  rw [physPastTimes_val, projIcc_of_mem hh hmem]

/-- Unclamped value of the physical cut inside the window: the cut after `n`
of the `k` equal physical blocks is the clock time `σ(n·h/k)`. -/
theorem physCut_val_of_le {α h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h) {B : ℝ}
    (hB : bdClock α h ≤ B) {k n : ℕ} (hk : 0 < k) (hn : n ≤ k) :
    (physCut hα hh hB k n : ℝ) = bdClock α (equalStepTime h k n) :=
  physPastTimes_val_of_le hα hh hB hk (Fin.last n) hn

/-- The affine shear turning scaled Brownian readings at the grid's clock times
into the physical states at the grid's physical times. -/
def physShear (γ : H → ℝ → EuclideanSpace ℝ ι) (α h : ℝ) (k n : ℕ) :
    H × (Fin (n + 1) → EuclideanSpace ℝ ι) →
      H × (Fin (n + 1) → EuclideanSpace ℝ ι) := fun w =>
  (w.1, fun i => γ w.1 (equalStepTime h k i.val)
    + Real.exp (-α * equalStepTime h k i.val) • w.2 i)

theorem measurable_physShear {γ : H → ℝ → EuclideanSpace ℝ ι}
    (hγ : Measurable (fun p : H × ℝ => γ p.1 p.2)) (α h : ℝ) (k n : ℕ) :
    Measurable (physShear γ α h k n) :=
  measurable_fst.prodMk (Measurable.of_eval fun i =>
    ((hγ.comp (measurable_id.prodMk measurable_const)).comp measurable_fst).add
      (((measurable_pi_apply i).comp measurable_snd).const_smul
        (Real.exp (-α * equalStepTime h k i.val))))

/-! ### The factorization -/

omit [MeasurableSpace H] in
/-- **Lemma 1.** Reading the physical states off the clock tilt at the equal
physical grid times factors through the existing prefix-summary machinery: it is
the affine shear `physShear` applied to the scaled prefix summary at the
physical cut. Physical analogue of
`SqrtDiffusion.Simulation.OneCoin.equalStep_summary_eq`. -/
theorem physGridSummary_eq {α h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h) {B : ℝ}
    (hB : bdClock α h ≤ B) (γ : H → ℝ → EuclideanSpace ℝ (Fin d)) (η : ℝ) (k n : ℕ) :
    physShear γ α h k n ∘
        (scaledPrefixSummary (H := H) (d := d) (physCut hα hh hB k n)
          (Real.sqrt (2 * η)) (physPastTimes hα hh hB k n) ∘
            prefixObservation (physCut hα hh hB k n)) =
      fun v : H × VectorPath 0 B (Fin d) =>
        (v.1, fun i : Fin (n + 1) =>
          bdPhysState hα hh hB γ η v (equalStepTime h k i.val)) := by
  funext v
  apply Prod.ext
  · rfl
  funext i
  rfl

end SqrtDiffusion.Simulation.PhysicalBlock
