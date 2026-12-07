import SqrtDiffusion.Algorithm.DigestionPaidRows
import SqrtDiffusion.Predictor.NovemberCausalTapeEvents
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Masked prefix positions for the actual Gaussian-tape comparison

The actual computed query uses previous coordinates only, even at the first
live node and when the square stencil reaches startup. The finite-tape proof
is exact. A pulse-free startup can use the old deterministic position
bootstrap without representing skipped nodes as actual learned scores.
-/
noncomputable section
open MeasureTheory Set
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Oracle

namespace SqrtDiffusion.Algorithm.Digestion

variable {X : Type*} [MeasurableSpace X]
variable {ι : Type} [Fintype ι] {r : ℕ}
local notation "V" => EuclideanSpace ℝ ι

private theorem measurable_real_smul {Y : Type*} [MeasurableSpace Y]
    (c : ℝ) {f : Y → V} (hf : Measurable f) : Measurable (fun y => c • f y) :=
  hf.const_smul c

def maskedFiniteNodal (mesh : NodalMesh r) (s a : ℝ) (cache : V)
    (query : ℝ → V → V) {N : ℕ} (g : Fin N → V) (i : ℕ) (x : V) : V :=
  if i < mesh.startup then Real.exp (mesh.time i) • cache
  else finiteNodalValue mesh s a cache query g i x

def maskedTapePosition (mesh : NodalMesh r) (s a : ℝ)
    (z cache : X → V) (query : ℝ → V → V) (j : ℕ) (h : X × (Fin j → V)) : V :=
  position mesh (z h.1) (cache h.1) (maskedFiniteNodal mesh s a (cache h.1) query h.2) (j+1)

theorem measurable_maskedTapePosition (mesh : NodalMesh r) (s a : ℝ)
    (z cache : X → V) (hz : Measurable z) (hc : Measurable cache)
    (query : ℝ → V → V) (hq : ∀ u, Measurable (query u)) (j : ℕ) :
    Measurable (maskedTapePosition mesh s a z cache query j) := by
  unfold maskedTapePosition
  refine measurable_causal_position mesh _ _ (hz.comp measurable_fst)
    (hc.comp measurable_fst) _ ?_ _
  intro k
  by_cases hm : k < mesh.startup
  · simp only [maskedFiniteNodal,hm,ite_true]
    exact measurable_real_smul _ (hc.comp (measurable_fst.comp measurable_fst))
  · simp only [maskedFiniteNodal,hm,ite_false]
    cases k with
    | zero => exact measurable_const
    | succ k =>
      by_cases hk : k < j
      · simp only [finiteNodalValue,dite_eq_left hk]
        apply measurable_real_smul
        apply (hq _).comp
        unfold nodeQueryPoint
        have hg : Measurable (fun p : (X × (Fin j → V)) × V => p.1.2 ⟨k,hk⟩) :=
          (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
        have hcache : Measurable (fun p : (X × (Fin j → V)) × V => cache p.1.1) :=
          hc.comp (measurable_fst.comp measurable_fst)
        exact measurable_real_smul _ ((measurable_snd.add (measurable_real_smul _ hcache)).add
          (measurable_real_smul _ hg))
      · simp [finiteNodalValue,hk]

omit [MeasurableSpace X] in
theorem maskedTapePosition_eq_full (mesh : NodalMesh r) (s a : ℝ)
    (z cache : X → V) (query : ℝ → V → V) {N : ℕ} (i : Fin N)
    (h : X × (Fin N → V)) :
    maskedTapePosition mesh s a z cache query i.val (tapeNode i h).1 =
      position mesh (z h.1) (cache h.1) (maskedFiniteNodal mesh s a (cache h.1) query h.2) (i.val+1) := by
  unfold maskedTapePosition
  dsimp only [tapeNode]
  apply position_prefix_congr
  intro k hk x
  by_cases hm : k < mesh.startup
  · simp [maskedFiniteNodal,hm]
  · simp only [maskedFiniteNodal,hm,ite_false]
    cases k with
    | zero => rfl
    | succ k =>
      have hki : k < i.val := by omega
      have hkN : k < N := hki.trans i.isLt
      simp [finiteNodalValue,hki,hkN,tapePrefix]

open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Corrector.November

/-- The actual raw tree on a finite Gaussian tape returns the positional
receiver above, without equality of full functions at unused indices. -/
theorem masked_finite_position_eq_paid {d N : ℕ}
    (mesh : NodalMesh r) (s a : ℝ) (z cache : EuclideanSpace ℝ (Fin d))
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (hstart : 0 < mesh.startup) :
    let noise := fun j => if hj : j-1 < N then g ⟨j-1,hj⟩ else 0
    (run score (digestionPredictorTree mesh z cache (paidGaussianNode mesh s a cache noise) (i.val+1))).1.1 =
      position mesh z cache
        (maskedFiniteNodal mesh s a cache (Oracle.normalizedField score) g) (i.val+1) := by
  intro noise
  let O := fun j x => (run score (zeroStartupOracle mesh cache
    (paidGaussianNode mesh s a cache noise) j x)).1
  have hpos := (paidPredictorTree_represents_history mesh z cache
    (zeroStartupOracle mesh cache (paidGaussianNode mesh s a cache noise)) score (i.val+1)).1
  change (run score (digestionPredictorTree mesh z cache
    (paidGaussianNode mesh s a cache noise) (i.val+1))).1.1 = position mesh z cache O (i.val+1) at hpos
  rw [hpos]
  apply position_prefix_congr
  intro j hj x
  by_cases hs : j < mesh.startup
  · simp [O,maskedFiniteNodal,zeroStartupOracle,hs,ScoreProgram.run]
  · cases j with
    | zero => exact (hs hstart).elim
    | succ j =>
      have hjN : j < N := (Nat.succ_lt_succ_iff.mp hj).trans i.isLt
      change (run score (zeroStartupOracle mesh cache
        (paidGaussianNode mesh s a cache noise) (j+1) x)).1 = _
      rw [zeroStartupOracle_eq_real mesh cache (paidGaussianNode mesh s a cache noise) _
        x (Nat.le_of_not_gt hs), paidGaussianNode_run]
      simp only [maskedFiniteNodal,hs,ite_false]
      exact (finiteNodalValue_eq_gaussian mesh s a cache
        (Oracle.normalizedField score) g ⟨j,hjN⟩ x).symm

/-- Closed-form pre-query oracle bound for the zero-datum chart. The
integral representation refers to actual Euler minus exact flow, not to
old unmasked paid values at the skipped sites. -/
theorem masked_startup_local_oracle_error
    (cache : V) (eulerCurve flow velocity posterior : ℝ → V)
    {t τ A L radius : ℝ} (ht : 0 ≤ t) (htτ : t ≤ τ)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hbudget : τ*A ≤ radius)
    (hIntegral : eulerCurve t - flow t =
      ∫ u in 0..t, (Real.exp u • cache - velocity u))
    (hstart : ∀ u ∈ Ioc 0 τ, ‖Real.exp u • cache - velocity u‖ ≤ A)
    (hTube : ‖eulerCurve t-flow t‖ ≤ radius →
      ‖posterior t-velocity t‖ ≤ L*‖eulerCurve t-flow t‖)
    (hAt : ‖Real.exp t • cache-velocity t‖ ≤ A) :
    ‖Real.exp t • cache-posterior t‖ ≤ (1+L*τ)*A := by
  have hf : ∀ᵐ u : ℝ, u ∈ Set.uIoc 0 t → ‖Real.exp u • cache - velocity u‖ ≤ A :=
    Filter.Eventually.of_forall fun u hu => by
      rw [uIoc_of_le ht] at hu
      exact hstart u ⟨hu.1,hu.2.trans htτ⟩
  have hg : ‖eulerCurve t-flow t‖ ≤ τ*A := by
    rw [hIntegral]
    have hi : ‖∫ u in 0..t, Real.exp u • cache - velocity u‖ ≤ A*t := by
      simpa [abs_of_nonneg ht] using intervalIntegral.norm_integral_le_of_norm_le_const_ae hf
    exact hi.trans (by nlinarith only [mul_le_mul_of_nonneg_right htτ hA])
  have hP := hTube (hg.trans hbudget)
  calc
    _ ≤ ‖Real.exp t • cache-velocity t‖ + ‖posterior t-velocity t‖ := by
      rw [show Real.exp t • cache-posterior t =
        (Real.exp t • cache-velocity t)-(posterior t-velocity t) by abel]
      exact norm_sub_le _ _
    _ ≤ A+L*(τ*A) := add_le_add hAt (hP.trans (mul_le_mul_of_nonneg_left hg hL))
    _ = _ := by ring

end SqrtDiffusion.Algorithm.Digestion
