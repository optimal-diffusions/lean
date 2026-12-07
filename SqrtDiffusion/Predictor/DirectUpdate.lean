import SqrtDiffusion.Predictor.DirectIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Stored direct Picard updates

The drift field is arbitrary: no posterior regularity or interpolation-error
hypothesis is needed to construct the actual finite-node update. The cached
mean is an explicit input. The coarse and fine constructions remain distinct.
These algebraic and calculus identities are not convergence or residual bounds.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Predictor

variable {J : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The manuscript's Euler initialization, reusing its cached starting mean. -/
def directEulerCurve (s : ℝ) (z m : E) (u : ℝ) : E :=
  z + (Real.exp (u - s) - 1) • m

@[simp]
theorem directEulerCurve_self (s : ℝ) (z m : E) : directEulerCurve s z m s = z := by
  simp [directEulerCurve]

theorem hasDerivAt_directEulerCurve (s : ℝ) (z m : E) (u : ℝ) :
    HasDerivAt (directEulerCurve s z m) (Real.exp (u - s) • m) u := by
  unfold directEulerCurve
  simpa only [mul_one, id_eq] using
    ((((hasDerivAt_id u).sub_const s).exp.sub_const 1).smul_const m).const_add z

theorem continuous_directEulerCurve (s : ℝ) (z m : E) : Continuous (directEulerCurve s z m) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_directEulerCurve s z m u).continuousAt

/-- The centered field evaluated along a previously stored curve. -/
def directCenteredField (F : ℝ → E → E) (s : ℝ) (m : E) (previous : ℝ → E) (u : ℝ) : E :=
  F u (previous u) - Real.exp (u - s) • m

/-- Actual samples at the concrete dyadic-panel Lobatto nodes. -/
def directCoarseSamples (hJ : 2 ≤ J) (s h : ℝ) (m : E)
    (F : ℝ → E → E) (previous : ℝ → E) (i j : Fin J) : E :=
  directCenteredField F s m previous
    (lobattoNode J hJ (directCoarseEndpoint J s h i.castSucc)
      (directCoarseEndpoint J s h i.succ) j)

/-- Actual samples at the single fine interval's Lobatto nodes. -/
def directFineSamples (hJ : 2 ≤ J) (s h : ℝ) (m : E)
    (F : ℝ → E → E) (previous : ℝ → E) (j : Fin J) : E :=
  directCenteredField F s m previous (lobattoNode J hJ s (s + h) j)

/-- One direct coarse Picard update. -/
def directCoarseUpdate (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F : ℝ → E → E) (previous : ℝ → E) (u : ℝ) : E :=
  directEulerCurve s z m u +
    directCoarseNodalIntegral hJ s h (directCoarseSamples hJ s h m F previous) u

/-- One direct fine Picard update, without a startup interval. -/
def directFineUpdate (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F : ℝ → E → E) (previous : ℝ → E) (u : ℝ) : E :=
  directEulerCurve s z m u +
    directFineNodalIntegral hJ s h (directFineSamples hJ s h m F previous) u

theorem continuous_directCoarseUpdate (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F : ℝ → E → E) (previous : ℝ → E) :
    Continuous (directCoarseUpdate hJ s h z m F previous) :=
  (continuous_directEulerCurve s z m).add (continuous_directCoarseNodalIntegral _ _ _ _)

theorem continuous_directFineUpdate (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F : ℝ → E → E) (previous : ℝ → E) :
    Continuous (directFineUpdate hJ s h z m F previous) :=
  (continuous_directEulerCurve s z m).add (continuous_directFineNodalIntegral _ _ _ _)

theorem directCoarseUpdate_on_startup (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m : E) (F : ℝ → E → E) (previous : ℝ → E) {u : ℝ}
    (hu : u ∈ directCoarseStartupInterval J s h) :
    directCoarseUpdate hJ s h z m F previous u = directEulerCurve s z m u := by
  rw [directCoarseUpdate, directCoarseNodalIntegral_of_le_startup hJ s hh _ hu.2, add_zero]

@[simp]
theorem directFineUpdate_self (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F : ℝ → E → E) (previous : ℝ → E) :
    directFineUpdate hJ s h z m F previous s = z := by
  simp [directFineUpdate]

/-- The update derivative on a closed coarse panel, with endpoint direction retained. -/
theorem hasDerivWithinAt_directCoarseUpdate (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m : E) (F : ℝ → E → E) (previous : ℝ → E)
    (i : Fin J) {u : ℝ} (hu : u ∈ directCoarsePanel J s h i) :
    HasDerivWithinAt (directCoarseUpdate hJ s h z m F previous)
      (Real.exp (u - s) • m + lobattoInterpolate hJ
        (directCoarseEndpoint J s h i.castSucc) (directCoarseEndpoint J s h i.succ)
        (directCoarseSamples hJ s h m F previous i) u) (directCoarsePanel J s h i) u :=
  (hasDerivAt_directEulerCurve s z m u).hasDerivWithinAt.add
    (hasDerivWithinAt_directCoarseNodalIntegral hJ s hh _ i hu)

theorem hasDerivAt_directCoarseUpdate (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m : E) (F : ℝ → E → E) (previous : ℝ → E)
    (i : Fin J) {u : ℝ} (hu : u ∈ directCoarsePanelInterior J s h i) :
    HasDerivAt (directCoarseUpdate hJ s h z m F previous)
      (Real.exp (u - s) • m + lobattoInterpolate hJ
        (directCoarseEndpoint J s h i.castSucc) (directCoarseEndpoint J s h i.succ)
        (directCoarseSamples hJ s h m F previous i) u) u :=
  (hasDerivAt_directEulerCurve s z m u).add
    (hasDerivAt_directCoarseNodalIntegral hJ s hh _ i hu)

theorem hasDerivAt_directFineUpdate (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F : ℝ → E → E) (previous : ℝ → E) (u : ℝ) :
    HasDerivAt (directFineUpdate hJ s h z m F previous)
      (Real.exp (u - s) • m + lobattoInterpolate hJ s (s + h)
        (directFineSamples hJ s h m F previous) u) u :=
  (hasDerivAt_directEulerCurve s z m u).add (hasDerivAt_directFineNodalIntegral _ _ _ _ _)

/-- Exact residual identity inside a panel; this is an identity, not an error estimate. -/
theorem directCoarseUpdate_residual_identity (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m : E) (F : ℝ → E → E) (previous : ℝ → E)
    (i : Fin J) {u : ℝ} (hu : u ∈ directCoarsePanelInterior J s h i) :
    deriv (directCoarseUpdate hJ s h z m F previous) u -
      F u (directCoarseUpdate hJ s h z m F previous u) =
    lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
      (directCoarseEndpoint J s h i.succ) (directCoarseSamples hJ s h m F previous i) u -
      directCenteredField F s m (directCoarseUpdate hJ s h z m F previous) u := by
  rw [(hasDerivAt_directCoarseUpdate hJ s hh z m F previous i hu).deriv]
  unfold directCenteredField
  abel

theorem directFineUpdate_residual_identity (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F : ℝ → E → E) (previous : ℝ → E) (u : ℝ) :
    deriv (directFineUpdate hJ s h z m F previous) u -
      F u (directFineUpdate hJ s h z m F previous u) =
    lobattoInterpolate hJ s (s + h) (directFineSamples hJ s h m F previous) u -
      directCenteredField F s m (directFineUpdate hJ s h z m F previous) u := by
  rw [(hasDerivAt_directFineUpdate hJ s h z m F previous u).deriv]
  unfold directCenteredField
  abel

/-- The actual fine first node is zero when the cache and starting value are correct. -/
theorem directFineSamples_first (hJ : 2 ≤ J) (s h : ℝ) (z : E)
    (F : ℝ → E → E) (previous : ℝ → E) (hp : previous s = z) :
    directFineSamples hJ s h (F s z) F previous ⟨0, by omega⟩ = 0 := by
  simp [directFineSamples, lobattoNode_first, directCenteredField, hp]

/-- Deterministic stored coarse Picard recurrence, initialized by the Euler curve. -/
def directCoarsePicard (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F : ℝ → E → E) : ℕ → ℝ → E
  | 0 => directEulerCurve s z m
  | k + 1 => directCoarseUpdate hJ s h z m F (directCoarsePicard hJ s h z m F k)

/-- Deterministic stored fine Picard recurrence, with the same number of updates. -/
def directFinePicard (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F : ℝ → E → E) : ℕ → ℝ → E
  | 0 => directEulerCurve s z m
  | k + 1 => directFineUpdate hJ s h z m F (directFinePicard hJ s h z m F k)

/-- The source's direct coarse predictor after exactly `J` updates. -/
def directCoarsePredictor (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F : ℝ → E → E) : ℝ → E :=
  directCoarsePicard hJ s h z m F J

/-- The source's direct fine predictor after exactly `J` updates. -/
def directFinePredictor (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F : ℝ → E → E) : ℝ → E :=
  directFinePicard hJ s h z m F J

theorem continuous_directCoarsePicard (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F : ℝ → E → E) (k : ℕ) : Continuous (directCoarsePicard hJ s h z m F k) := by
  cases k with
  | zero => exact continuous_directEulerCurve _ _ _
  | succ k => exact continuous_directCoarseUpdate _ _ _ _ _ _ _

theorem continuous_directFinePicard (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F : ℝ → E → E) (k : ℕ) : Continuous (directFinePicard hJ s h z m F k) := by
  cases k with
  | zero => exact continuous_directEulerCurve _ _ _
  | succ k => exact continuous_directFineUpdate _ _ _ _ _ _ _

theorem directCoarsePicard_on_startup (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m : E) (F : ℝ → E → E) (k : ℕ) {u : ℝ}
    (hu : u ∈ directCoarseStartupInterval J s h) :
    directCoarsePicard hJ s h z m F k u = directEulerCurve s z m u := by
  cases k with
  | zero => rfl
  | succ k => exact directCoarseUpdate_on_startup hJ s hh z m F _ hu

@[simp]
theorem directCoarsePicard_self (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m : E) (F : ℝ → E → E) (k : ℕ) : directCoarsePicard hJ s h z m F k s = z := by
  rw [directCoarsePicard_on_startup hJ s hh z m F k
    ⟨le_rfl, le_add_of_nonneg_right (directCoarseStartup_pos J hh).le⟩, directEulerCurve_self]

@[simp]
theorem directFinePicard_self (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F : ℝ → E → E) (k : ℕ) : directFinePicard hJ s h z m F k s = z := by
  cases k with
  | zero => exact directEulerCurve_self _ _ _
  | succ k => exact directFineUpdate_self _ _ _ _ _ _ _

/-- Cached starting-field reuse holds at every fine iteration. -/
theorem directFinePicard_first_sample (hJ : 2 ≤ J) (s h : ℝ) (z : E)
    (F : ℝ → E → E) (k : ℕ) :
    directFineSamples hJ s h (F s z) F (directFinePicard hJ s h z (F s z) F k)
      ⟨0, by omega⟩ = 0 :=
  directFineSamples_first hJ s h z F _ (directFinePicard_self hJ s h z (F s z) F k)

/-- Physical first-node samples recover the field at the left panel endpoint. -/
theorem directCoarseSamples_first (hJ : 2 ≤ J) (s h : ℝ) (m : E)
    (F : ℝ → E → E) (previous : ℝ → E) (i : Fin J) :
    directCoarseSamples hJ s h m F previous i ⟨0, by omega⟩ =
      directCenteredField F s m previous (directCoarseEndpoint J s h i.castSucc) := by
  simp only [directCoarseSamples, lobattoNode_first]

/-- Physical last-node samples recover the field at the right panel endpoint. -/
theorem directCoarseSamples_last (hJ : 2 ≤ J) (s h : ℝ) (m : E)
    (F : ℝ → E → E) (previous : ℝ → E) (i : Fin J) :
    directCoarseSamples hJ s h m F previous i ⟨J - 1, by omega⟩ =
      directCenteredField F s m previous (directCoarseEndpoint J s h i.succ) := by
  simp only [directCoarseSamples, lobattoNode_last]

/-- Right derivative of the actual sampled update at the panel's left endpoint. -/
theorem hasDerivWithinAt_directCoarseUpdate_right (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m : E) (F : ℝ → E → E) (previous : ℝ → E) (i : Fin J) :
    HasDerivWithinAt (directCoarseUpdate hJ s h z m F previous)
      (F (directCoarseEndpoint J s h i.castSucc) (previous (directCoarseEndpoint J s h i.castSucc)))
      (Ici (directCoarseEndpoint J s h i.castSucc)) (directCoarseEndpoint J s h i.castSucc) := by
  have he := (hasDerivAt_directEulerCurve s z m (directCoarseEndpoint J s h i.castSucc)).hasDerivWithinAt
    (s := Ici (directCoarseEndpoint J s h i.castSucc))
  unfold directCoarseUpdate
  simpa only [directCoarseSamples_first, directCenteredField,
    ← add_sub_assoc, add_sub_cancel_left] using he.fun_add
      (hasDerivWithinAt_directCoarseNodalIntegral_right hJ s hh
        (directCoarseSamples hJ s h m F previous) i)

/-- Left derivative of the actual sampled update at the panel's right endpoint. -/
theorem hasDerivWithinAt_directCoarseUpdate_left (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m : E) (F : ℝ → E → E) (previous : ℝ → E) (i : Fin J) :
    HasDerivWithinAt (directCoarseUpdate hJ s h z m F previous)
      (F (directCoarseEndpoint J s h i.succ) (previous (directCoarseEndpoint J s h i.succ)))
      (Iic (directCoarseEndpoint J s h i.succ)) (directCoarseEndpoint J s h i.succ) := by
  have he := (hasDerivAt_directEulerCurve s z m (directCoarseEndpoint J s h i.succ)).hasDerivWithinAt
    (s := Iic (directCoarseEndpoint J s h i.succ))
  unfold directCoarseUpdate
  simpa only [directCoarseSamples_last, directCenteredField,
    ← add_sub_assoc, add_sub_cancel_left] using he.fun_add
      (hasDerivWithinAt_directCoarseNodalIntegral_left hJ s hh
        (directCoarseSamples hJ s h m F previous) i)

/-- At a shared node the independently recorded one-sided derivatives both use
that same previous-iterate field evaluation. No regularity of `F` is assumed. -/
theorem directCoarseUpdate_oneSided_join (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m : E) (F : ℝ → E → E) (previous : ℝ → E) (i j : Fin J)
    (hij : (j : ℕ) = (i : ℕ) + 1) :
    let t := directCoarseEndpoint J s h i.succ
    HasDerivWithinAt (directCoarseUpdate hJ s h z m F previous) (F t (previous t)) (Iic t) t ∧
    HasDerivWithinAt (directCoarseUpdate hJ s h z m F previous) (F t (previous t)) (Ici t) t := by
  constructor
  · exact hasDerivWithinAt_directCoarseUpdate_left hJ s hh z m F previous i
  · rw [directCoarsePanel_shared_endpoint J s h hij]
    exact hasDerivWithinAt_directCoarseUpdate_right hJ s hh z m F previous j

/-- The startup join retains both the frozen Euler derivative and the sampled right derivative. -/
theorem directCoarseUpdate_oneSided_startup (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m : E) (F : ℝ → E → E) (previous : ℝ → E) :
    let t := s + directCoarseStartup J h
    HasDerivWithinAt (directCoarseUpdate hJ s h z m F previous) (Real.exp (t - s) • m) (Iic t) t ∧
    HasDerivWithinAt (directCoarseUpdate hJ s h z m F previous) (F t (previous t)) (Ici t) t := by
  constructor
  · have he := (hasDerivAt_directEulerCurve s z m (s + directCoarseStartup J h)).hasDerivWithinAt
      (s := Iic (s + directCoarseStartup J h))
    unfold directCoarseUpdate
    simpa only [add_zero] using he.fun_add
      (hasDerivWithinAt_directCoarseNodalIntegral_startup_left hJ s hh
        (directCoarseSamples hJ s h m F previous))
  · simpa only [directCoarseEndpoint, Fin.val_castSucc, pow_zero, one_mul] using
      hasDerivWithinAt_directCoarseUpdate_right hJ s hh z m F previous ⟨0, by omega⟩

/-- The exact-source coarse constructor computes and reuses `F s z` as its cache. -/
def directCoarseFieldPredictor (hJ : 2 ≤ J) (s h : ℝ) (z : E) (F : ℝ → E → E) : ℝ → E :=
  directCoarsePredictor hJ s h z (F s z) F

/-- The exact-source fine constructor computes and reuses the same starting cache. -/
def directFineFieldPredictor (hJ : 2 ≤ J) (s h : ℝ) (z : E) (F : ℝ → E → E) : ℝ → E :=
  directFinePredictor hJ s h z (F s z) F

theorem continuous_directCoarsePredictor (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F : ℝ → E → E) : Continuous (directCoarsePredictor hJ s h z m F) :=
  continuous_directCoarsePicard hJ s h z m F J

theorem continuous_directFinePredictor (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F : ℝ → E → E) : Continuous (directFinePredictor hJ s h z m F) :=
  continuous_directFinePicard hJ s h z m F J

/-- Both one-sided derivative statements for the completed, exactly-`J` coarse predictor. -/
theorem directCoarsePredictor_oneSided_join (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m : E) (F : ℝ → E → E) (i j : Fin J)
    (hij : (j : ℕ) = (i : ℕ) + 1) :
    let t := directCoarseEndpoint J s h i.succ
    let v := F t (directCoarsePicard hJ s h z m F (J - 1) t)
    HasDerivWithinAt (directCoarsePredictor hJ s h z m F) v (Iic t) t ∧
    HasDerivWithinAt (directCoarsePredictor hJ s h z m F) v (Ici t) t := by
  have hn : J - 1 + 1 = J := by omega
  have he : directCoarsePredictor hJ s h z m F =
      directCoarseUpdate hJ s h z m F (directCoarsePicard hJ s h z m F (J - 1)) := by
    change directCoarsePicard hJ s h z m F J = _
    exact congrArg (directCoarsePicard hJ s h z m F) hn.symm
  rw [he]
  exact directCoarseUpdate_oneSided_join hJ s hh z m F _ i j hij

/-- An actual coarse update has a coordinatewise polynomial correction on every panel. -/
theorem directCoarseUpdate_correction_polynomial (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m : E) (F : ℝ → E → E) (previous : ℝ → E) (i : Fin J)
    (ℓ : E →ₗ[ℝ] ℝ) :
    ∃ p : Polynomial ℝ, p.degree ≤ (J : WithBot ℕ) ∧
      ∀ u ∈ directCoarsePanel J s h i,
        p.eval u = ℓ (directCoarseUpdate hJ s h z m F previous u - directEulerCurve s z m u) := by
  refine ⟨directCoarseCorrectionPolynomial hJ s h (directCoarseSamples hJ s h m F previous) i ℓ,
    directCoarseCorrectionPolynomial_degree_le hJ s hh _ i ℓ, ?_⟩
  intro u hu
  simpa only [directCoarseUpdate, add_sub_cancel_left] using
    directCoarseCorrectionPolynomial_eval hJ s hh (directCoarseSamples hJ s h m F previous) i ℓ hu

/-- The fine update has a coordinatewise polynomial correction of degree at most `J`. -/
theorem directFineUpdate_correction_polynomial (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m : E) (F : ℝ → E → E) (previous : ℝ → E) (ℓ : E →ₗ[ℝ] ℝ) :
    ∃ p : Polynomial ℝ, p.degree ≤ (J : WithBot ℕ) ∧
      ∀ u : ℝ, p.eval u = ℓ (directFineUpdate hJ s h z m F previous u - directEulerCurve s z m u) := by
  simpa only [directFineUpdate, add_sub_cancel_left] using
    directFineNodalIntegral_coordinate_polynomial hJ s hh (directFineSamples hJ s h m F previous) ℓ

/-- Exact panel degree bound for the final coarse predictor's correction. -/
theorem directCoarsePredictor_correction_polynomial (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m : E) (F : ℝ → E → E) (i : Fin J) (ℓ : E →ₗ[ℝ] ℝ) :
    ∃ p : Polynomial ℝ, p.degree ≤ (J : WithBot ℕ) ∧
      ∀ u ∈ directCoarsePanel J s h i,
        p.eval u = ℓ (directCoarsePredictor hJ s h z m F u - directEulerCurve s z m u) := by
  have he : directCoarsePredictor hJ s h z m F =
      directCoarseUpdate hJ s h z m F (directCoarsePicard hJ s h z m F (J - 1)) :=
    congrArg (directCoarsePicard hJ s h z m F) (show J = J - 1 + 1 by omega)
  rw [he]
  exact directCoarseUpdate_correction_polynomial hJ s hh z m F _ i ℓ

/-- Exact degree bound for the final fine predictor's correction. -/
theorem directFinePredictor_correction_polynomial (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m : E) (F : ℝ → E → E) (ℓ : E →ₗ[ℝ] ℝ) :
    ∃ p : Polynomial ℝ, p.degree ≤ (J : WithBot ℕ) ∧
      ∀ u : ℝ, p.eval u = ℓ (directFinePredictor hJ s h z m F u - directEulerCurve s z m u) := by
  have he : directFinePredictor hJ s h z m F =
      directFineUpdate hJ s h z m F (directFinePicard hJ s h z m F (J - 1)) :=
    congrArg (directFinePicard hJ s h z m F) (show J = J - 1 + 1 by omega)
  rw [he]
  exact directFineUpdate_correction_polynomial hJ s hh z m F _ ℓ

/-- The final coarse predictor keeps the Euler curve throughout startup. -/
theorem directCoarsePredictor_on_startup (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m : E) (F : ℝ → E → E) {u : ℝ} (hu : u ∈ directCoarseStartupInterval J s h) :
    directCoarsePredictor hJ s h z m F u = directEulerCurve s z m u :=
  directCoarsePicard_on_startup hJ s hh z m F J hu

/-- The final coarse predictor has both, possibly different, startup derivatives. -/
theorem directCoarsePredictor_oneSided_startup (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m : E) (F : ℝ → E → E) :
    let t := s + directCoarseStartup J h
    HasDerivWithinAt (directCoarsePredictor hJ s h z m F) (Real.exp (t - s) • m) (Iic t) t ∧
    HasDerivWithinAt (directCoarsePredictor hJ s h z m F)
      (F t (directCoarsePicard hJ s h z m F (J - 1) t)) (Ici t) t := by
  have he : directCoarsePredictor hJ s h z m F =
      directCoarseUpdate hJ s h z m F (directCoarsePicard hJ s h z m F (J - 1)) :=
    congrArg (directCoarsePicard hJ s h z m F) (show J = J - 1 + 1 by omega)
  rw [he]
  exact directCoarseUpdate_oneSided_startup hJ s hh z m F _

end SqrtDiffusion.Predictor
