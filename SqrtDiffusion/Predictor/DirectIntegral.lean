import SqrtDiffusion.Predictor.PanelIntegral
import SqrtDiffusion.Predictor.PiecewiseIntegral

/-!
# The direct predictor's concrete integrated correction

These are the actual direct coarse dyadic and fine single-panel operators,
built from stored Lobatto data. The correction is polynomial on each panel
and continuous across joins. Left and right derivatives are recorded
separately, including the startup join. The extension outside the actual step
is a convenience and is not an additional numerical algorithm.
-/

noncomputable section
open Set
open scoped BigOperators

namespace SqrtDiffusion.Predictor

variable {J : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact integrated polynomial on one actual coarse panel. -/
def directCoarsePanelPrimitive (hJ : 2 ≤ J) (s h : ℝ)
    (v : Fin J → Fin J → E) (i : Fin J) : ℝ → E :=
  integratedLobatto hJ (directCoarseEndpoint J s h i.castSucc)
    (directCoarseEndpoint J s h i.succ) (v i)

/-- The computed coarse correction, with zero startup and a clamped extension. -/
def directCoarseNodalIntegral (hJ : 2 ≤ J) (s h : ℝ)
    (v : Fin J → Fin J → E) : ℝ → E :=
  piecewisePrimitive (directCoarseEndpoint J s h) (directCoarsePanelPrimitive hJ s h v)

/-- Previously completed coarse panel integrals. -/
def directCoarseIntegralPrefix (hJ : 2 ≤ J) (s h : ℝ)
    (v : Fin J → Fin J → E) (i : Fin J) : E :=
  primitivePrefix (directCoarseEndpoint J s h) (directCoarsePanelPrimitive hJ s h v) i

/-- The computed fine correction uses one interval, based at `s`, with no startup. -/
def directFineNodalIntegral (hJ : 2 ≤ J) (s h : ℝ) (v : Fin J → E) : ℝ → E :=
  integratedLobatto hJ s (s + h) v

@[simp]
theorem directCoarsePanelPrimitive_self (hJ : 2 ≤ J) (s h : ℝ)
    (v : Fin J → Fin J → E) (i : Fin J) :
    directCoarsePanelPrimitive hJ s h v i (directCoarseEndpoint J s h i.castSucc) = 0 :=
  integratedLobatto_self _ _ _ _

theorem continuous_directCoarseNodalIntegral (hJ : 2 ≤ J) (s h : ℝ)
    (v : Fin J → Fin J → E) : Continuous (directCoarseNodalIntegral hJ s h v) := by
  exact continuous_piecewisePrimitive _ _ (fun _ => continuous_integratedLobatto _ _ _ _)

theorem continuous_directFineNodalIntegral (hJ : 2 ≤ J) (s h : ℝ) (v : Fin J → E) :
    Continuous (directFineNodalIntegral hJ s h v) := continuous_integratedLobatto _ _ _ _

/-- The coarse correction vanishes on the entire startup interval. -/
theorem directCoarseNodalIntegral_of_le_startup (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin J → Fin J → E) {u : ℝ}
    (hu : u ≤ s + directCoarseStartup J h) : directCoarseNodalIntegral hJ s h v u = 0 := by
  exact piecewisePrimitive_of_le _ (directCoarseEndpoint_strictMono J s hh).monotone _
    (by simpa only [directCoarseEndpoint_zero] using hu)

/-- The finite clamped sum is the completed-panel prefix plus the current exact primitive. -/
theorem directCoarseNodalIntegral_on_panel (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin J → Fin J → E) (i : Fin J) {u : ℝ}
    (hu : u ∈ directCoarsePanel J s h i) :
    directCoarseNodalIntegral hJ s h v u = directCoarseIntegralPrefix hJ s h v i +
      directCoarsePanelPrimitive hJ s h v i u := by
  simpa only [directCoarseNodalIntegral, directCoarseIntegralPrefix, directCoarsePanelPrimitive_self, sub_zero] using
    piecewisePrimitive_on_panel _ (directCoarseEndpoint_strictMono J s hh).monotone
      (directCoarsePanelPrimitive hJ s h v) i hu

/-- Literal sum of Bochner integrals, so no opaque primitive is used. -/
theorem directCoarseNodalIntegral_eq_panel_integrals [CompleteSpace E] (hJ : 2 ≤ J)
    (s : ℝ) {h : ℝ} (hh : 0 < h) (v : Fin J → Fin J → E) (i : Fin J) {u : ℝ}
    (hu : u ∈ directCoarsePanel J s h i) :
    directCoarseNodalIntegral hJ s h v u =
      (∑ k : Fin J, if k < i then
        ∫ t in (directCoarseEndpoint J s h k.castSucc)..(directCoarseEndpoint J s h k.succ),
          lobattoInterpolate hJ (directCoarseEndpoint J s h k.castSucc)
            (directCoarseEndpoint J s h k.succ) (v k) t else 0) +
      ∫ t in (directCoarseEndpoint J s h i.castSucc)..u,
        lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
          (directCoarseEndpoint J s h i.succ) (v i) t := by
  rw [directCoarseNodalIntegral_on_panel hJ s hh v i hu]
  simp only [directCoarseIntegralPrefix, primitivePrefix, directCoarsePanelPrimitive,
    integratedLobatto_eq_integral, intervalIntegral.integral_same, sub_zero]

theorem hasDerivWithinAt_directCoarseNodalIntegral (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin J → Fin J → E) (i : Fin J) {u : ℝ}
    (hu : u ∈ directCoarsePanel J s h i) :
    HasDerivWithinAt (directCoarseNodalIntegral hJ s h v)
      (lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
        (directCoarseEndpoint J s h i.succ) (v i) u) (directCoarsePanel J s h i) u := by
  exact hasDerivWithinAt_piecewisePrimitive _ (directCoarseEndpoint_strictMono J s hh).monotone
    _ i hu (hasDerivAt_integratedLobatto _ _ _ _ _)

theorem hasDerivAt_directCoarseNodalIntegral (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin J → Fin J → E) (i : Fin J) {u : ℝ}
    (hu : u ∈ directCoarsePanelInterior J s h i) :
    HasDerivAt (directCoarseNodalIntegral hJ s h v)
      (lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
        (directCoarseEndpoint J s h i.succ) (v i) u) u := by
  exact hasDerivAt_piecewisePrimitive _ (directCoarseEndpoint_strictMono J s hh).monotone
    _ i hu (hasDerivAt_integratedLobatto _ _ _ _ _)

/-- The genuine right derivative at a panel's left endpoint equals its first stored value. -/
theorem hasDerivWithinAt_directCoarseNodalIntegral_right (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin J → Fin J → E) (i : Fin J) :
    HasDerivWithinAt (directCoarseNodalIntegral hJ s h v) (v i ⟨0, by omega⟩)
      (Ici (directCoarseEndpoint J s h i.castSucc)) (directCoarseEndpoint J s h i.castSucc) := by
  have hab := sub_pos.mp (directCoarsePanel_width_pos J s hh i)
  have hn := lobattoInterpolate_at_node hJ hab (v i) ⟨0, by omega⟩
  rw [lobattoNode_first] at hn
  simpa only [directCoarseNodalIntegral, hn] using
    hasDerivWithinAt_piecewisePrimitive_right _ (directCoarseEndpoint_strictMono J s hh)
      (directCoarsePanelPrimitive hJ s h v) i (hasDerivAt_integratedLobatto _ _ _ _ _)

/-- The genuine left derivative at a panel's right endpoint equals its last stored value. -/
theorem hasDerivWithinAt_directCoarseNodalIntegral_left (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin J → Fin J → E) (i : Fin J) :
    HasDerivWithinAt (directCoarseNodalIntegral hJ s h v) (v i ⟨J - 1, by omega⟩)
      (Iic (directCoarseEndpoint J s h i.succ)) (directCoarseEndpoint J s h i.succ) := by
  have hab := sub_pos.mp (directCoarsePanel_width_pos J s hh i)
  have hn := lobattoInterpolate_at_node hJ hab (v i) ⟨J - 1, by omega⟩
  rw [lobattoNode_last] at hn
  simpa only [directCoarseNodalIntegral, hn] using
    hasDerivWithinAt_piecewisePrimitive_left _ (directCoarseEndpoint_strictMono J s hh)
      (directCoarsePanelPrimitive hJ s h v) i (hasDerivAt_integratedLobatto _ _ _ _ _)

/-- Both one-sided derivatives are retained at every interior join, without identifying them. -/
theorem directCoarseNodalIntegral_oneSided_join (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin J → Fin J → E) (i j : Fin J)
    (hij : (j : ℕ) = (i : ℕ) + 1) :
    HasDerivWithinAt (directCoarseNodalIntegral hJ s h v) (v i ⟨J - 1, by omega⟩)
      (Iic (directCoarseEndpoint J s h i.succ)) (directCoarseEndpoint J s h i.succ) ∧
    HasDerivWithinAt (directCoarseNodalIntegral hJ s h v) (v j ⟨0, by omega⟩)
      (Ici (directCoarseEndpoint J s h i.succ)) (directCoarseEndpoint J s h i.succ) := by
  constructor
  · exact hasDerivWithinAt_directCoarseNodalIntegral_left hJ s hh v i
  · rw [directCoarsePanel_shared_endpoint J s h hij]
    exact hasDerivWithinAt_directCoarseNodalIntegral_right hJ s hh v j

/-- The startup side has derivative zero at its meeting point with the first panel. -/
theorem hasDerivWithinAt_directCoarseNodalIntegral_startup_left (hJ : 2 ≤ J)
    (s : ℝ) {h : ℝ} (hh : 0 < h) (v : Fin J → Fin J → E) :
    HasDerivWithinAt (directCoarseNodalIntegral hJ s h v) 0
      (Iic (s + directCoarseStartup J h)) (s + directCoarseStartup J h) := by
  apply (hasDerivWithinAt_const (s + directCoarseStartup J h)
    (Iic (s + directCoarseStartup J h)) (0 : E)).congr_of_mem
  · intro u hu
    exact directCoarseNodalIntegral_of_le_startup hJ s hh v hu
  · simp

@[simp]
theorem directFineNodalIntegral_self (hJ : 2 ≤ J) (s h : ℝ) (v : Fin J → E) :
    directFineNodalIntegral hJ s h v s = 0 := integratedLobatto_self _ _ _ _

theorem hasDerivAt_directFineNodalIntegral (hJ : 2 ≤ J) (s h : ℝ)
    (v : Fin J → E) (u : ℝ) :
    HasDerivAt (directFineNodalIntegral hJ s h v)
      (lobattoInterpolate hJ s (s + h) v u) u := hasDerivAt_integratedLobatto _ _ _ _ _

/-- The fine update is the literal single-panel integral based at the step start. -/
theorem directFineNodalIntegral_eq_integral [CompleteSpace E] (hJ : 2 ≤ J)
    (s h : ℝ) (v : Fin J → E) (u : ℝ) :
    directFineNodalIntegral hJ s h v u = ∫ t in s..u, lobattoInterpolate hJ s (s + h) v t :=
  integratedLobatto_eq_integral _ _ _ _ _

/-- Scalar polynomial for the coarse correction restricted to one panel. -/
def directCoarseCorrectionPolynomial (hJ : 2 ≤ J) (s h : ℝ)
    (v : Fin J → Fin J → E) (i : Fin J) (ℓ : E →ₗ[ℝ] ℝ) : Polynomial ℝ :=
  Polynomial.C (ℓ (directCoarseIntegralPrefix hJ s h v i)) +
    integratedLobattoCoordinatePolynomial hJ (directCoarseEndpoint J s h i.castSucc)
      (directCoarseEndpoint J s h i.succ) (v i) ℓ

theorem directCoarseCorrectionPolynomial_eval (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin J → Fin J → E) (i : Fin J) (ℓ : E →ₗ[ℝ] ℝ)
    {u : ℝ} (hu : u ∈ directCoarsePanel J s h i) :
    (directCoarseCorrectionPolynomial hJ s h v i ℓ).eval u =
      ℓ (directCoarseNodalIntegral hJ s h v u) := by
  rw [directCoarseNodalIntegral_on_panel hJ s hh v i hu]
  simp only [directCoarseCorrectionPolynomial, Polynomial.eval_add, Polynomial.eval_C,
    integratedLobattoCoordinatePolynomial_eval, directCoarsePanelPrimitive, map_add]

/-- Degree at most `J` is a property of the correction, not of the Euler curve. -/
theorem directCoarseCorrectionPolynomial_degree_le (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin J → Fin J → E) (i : Fin J) (ℓ : E →ₗ[ℝ] ℝ) :
    (directCoarseCorrectionPolynomial hJ s h v i ℓ).degree ≤ (J : WithBot ℕ) := by
  apply (Polynomial.degree_add_le _ _).trans
  apply max_le
  · exact Polynomial.degree_C_le.trans (by exact_mod_cast Nat.zero_le J)
  · exact integratedLobattoCoordinatePolynomial_degree_le hJ
      (sub_pos.mp (directCoarsePanel_width_pos J s hh i)) _ _

/-- Explicit value matching between consecutive polynomial pieces at their common endpoint. -/
theorem directCoarseNodalIntegral_join_values (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin J → Fin J → E) (i j : Fin J)
    (hij : (j : ℕ) = (i : ℕ) + 1) :
    directCoarseIntegralPrefix hJ s h v i +
      directCoarsePanelPrimitive hJ s h v i (directCoarseEndpoint J s h i.succ) =
      directCoarseIntegralPrefix hJ s h v j := by
  have hi : directCoarseEndpoint J s h i.succ ∈ directCoarsePanel J s h i :=
    ⟨(sub_pos.mp (directCoarsePanel_width_pos J s hh i)).le, le_rfl⟩
  have hj : directCoarseEndpoint J s h j.castSucc ∈ directCoarsePanel J s h j :=
    ⟨le_rfl, (sub_pos.mp (directCoarsePanel_width_pos J s hh j)).le⟩
  rw [← directCoarseNodalIntegral_on_panel hJ s hh v i hi,
    directCoarsePanel_shared_endpoint J s h hij,
    directCoarseNodalIntegral_on_panel hJ s hh v j hj,
    directCoarsePanelPrimitive_self, add_zero]

/-- The startup's right derivative is the first stored sample of the first actual panel. -/
theorem hasDerivWithinAt_directCoarseNodalIntegral_startup_right (hJ : 2 ≤ J)
    (s : ℝ) {h : ℝ} (hh : 0 < h) (v : Fin J → Fin J → E) :
    HasDerivWithinAt (directCoarseNodalIntegral hJ s h v)
      (v ⟨0, by omega⟩ ⟨0, by omega⟩)
      (Ici (s + directCoarseStartup J h)) (s + directCoarseStartup J h) := by
  simpa only [directCoarseEndpoint, Fin.val_castSucc, pow_zero, one_mul] using
    hasDerivWithinAt_directCoarseNodalIntegral_right hJ s hh v ⟨0, by omega⟩

/-- The actual coarse piece also has the computed integrated DCT-I representation. -/
theorem directCoarseNodalIntegral_on_panel_dct {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin (N + 1) → Fin (N + 1) → E) (i : Fin (N + 1)) {u : ℝ}
    (hu : u ∈ directCoarsePanel (N + 1) s h i) :
    directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h v u =
      directCoarseIntegralPrefix (by omega) s h v i +
        integratedChebyshev (directCoarseEndpoint (N + 1) s h i.castSucc)
          (directCoarseEndpoint (N + 1) s h i.succ)
          (lobattoChebyshevCoefficient N (v i)) u := by
  rw [directCoarseNodalIntegral_on_panel (by omega) s hh v i hu]
  exact congrArg (directCoarseIntegralPrefix (by omega) s h v i + ·)
    (integratedLobatto_eq_integratedChebyshev hN
      (sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i)) (v i) u)

/-- Scalar polynomial of degree at most `J` for the fine correction. -/
theorem directFineNodalIntegral_coordinate_polynomial (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin J → E) (ℓ : E →ₗ[ℝ] ℝ) :
    ∃ p : Polynomial ℝ, p.degree ≤ (J : WithBot ℕ) ∧
      ∀ u : ℝ, p.eval u = ℓ (directFineNodalIntegral hJ s h v u) := by
  exact ⟨integratedLobattoCoordinatePolynomial hJ s (s + h) v ℓ,
    integratedLobattoCoordinatePolynomial_degree_le hJ (lt_add_of_pos_right s hh) v ℓ,
    integratedLobattoCoordinatePolynomial_eval hJ s (s + h) v ℓ⟩

end SqrtDiffusion.Predictor
