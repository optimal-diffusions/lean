import SqrtDiffusion.Posterior.RetainedTrajectory.ComplexBounds
import SqrtDiffusion.Predictor.Retained.CoefficientForm
import SqrtDiffusion.Predictor.Retained.ComplexNodal
import SqrtDiffusion.Predictor.ResidualValidation

/-!
# The analytic residual of the retained candidate on `E_{ρ_J}(I_ι)` (N3c, part 4)

Hypothesis (a) of `lem:residual-validation` (`hanal` of `residual_validation_lemma`) for the retained
exact-score comparison candidate.  The candidate is the stored retained iterate
`Z^P = Z^{[k+1]} = retainedPicard hN s x z (m_s(z)) F (k+1)` (exact cache `m_s(z)`, arbitrary field `F`;
the exact-score construction is `F = m`), complexified into `V = EuclideanSpace ℂ ι`
(`retainedTrajCZp`), with the field `m_t(y) ↦ complexification (m_t (Re y))` (`retainedTrajCMfield`).

On the subinterval `I_ι = [x_ι, x_{ι+1}]` the residual `𝓡 = Ż^P - m(Z^P)` has the analytic
extension (`retainedTrajCResidual`)

`𝓡(u) = ∂_u(𝒰f)(u) - ζ_u`,   `f = f^{[k]}` the centered nodal data of the update,

(`eq. 𝓡(u) = ∂_u(𝒰f)(u) - ζ_u + v_u(m̂_s^cache - m_s(z))` of the proof of `lem:coarse-residual`, with
the cache error `0`), where `𝒰f` is the complex extension `retainedCPiece` of the retained operator
(`ComplexOperator`) and `ζ_u = retainedTrajCField` the continued posterior-mean offset (`ComplexBounds`).
`retainedTrajC_residual_analytic` proves, for every one-sided derivative `d` of `Z^P` within `I_ι`,

* `𝓡(t) = d - m_t(Z^P(t))` on the real subinterval (this is the extension property of `hanal`),
* `𝓡` is complex differentiable on an open neighbourhood of `E_{ρ_J}(I_ι)`,
* `‖𝓡‖ ≤ V := retainedCDerivConstant N c_ρ · B + 2√(128 C(2) Q L)` on `E_{ρ_J}(I_ι)`,

where `B` bounds the centered nodal data of the update on the subintervals `ι' ≤ ι` (the real-time
node bound of the previous update) and `(L, D, Q, δ)` are the constants of the genuine posterior tests of
the `2J` auxiliary points.  Nothing about `𝓡` is assumed.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-! ### The complexified candidate and field -/

/-- The real part of a complex Euclidean vector (left inverse of `realEuclideanComplexification`). -/
def retainedTrajCRe (w : EuclideanSpace ℂ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun p => (w p).re)

theorem retainedTrajCRe_complexification (v : EuclideanSpace ℝ ι) :
    retainedTrajCRe (realEuclideanComplexification v) = v := by
  ext p
  simp [retainedTrajCRe, realEuclideanComplexification]

section Defs

variable {N M : ℕ} (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (z : EuclideanSpace ℝ ι)
  (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ)

/-- The candidate `Z^P = Z^{[k+1]}` of the retained exact-score construction (cache `m_s(z)`),
complexified into `V = ℂ^ι`, as a function of the real time. -/
def retainedTrajCZp (t : ℝ) : EuclideanSpace ℂ ι :=
  realEuclideanComplexification (retainedTrajIterate prior hN s x z F k t)

/-- The field `m` of `lem:residual-validation` on `V = ℂ^ι`:
`m_t(y) = complexification (m_t (Re y))`, so that `m_t(Z^P(t))` is the complexified posterior mean. -/
def retainedTrajCMfield (t : ℝ) (y : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  realEuclideanComplexification (Channel.posteriorMean prior t (retainedTrajCRe y))

theorem retainedTrajCMfield_Zp (t : ℝ) :
    retainedTrajCMfield prior t (retainedTrajCZp prior hN s x z F k t) =
      realEuclideanComplexification
        (Channel.posteriorMean prior t (retainedTrajIterate prior hN s x z F k t)) := by
  unfold retainedTrajCMfield retainedTrajCZp
  rw [retainedTrajCRe_complexification]

/-- The complexified centered nodal data `f^{[k]}(u_{ι,j}) = m(Z^{[k]}_{u_{ι,j}}) - e^{u-s} m_s` of the
update `k`, valued in `ℂ^ι`. -/
def retainedTrajCData : Fin M → Fin (N + 1) → EuclideanSpace ℂ ι := fun i j =>
  realEuclideanComplexification
    (Predictor.retainedNodalData hN s x (Channel.posteriorMean prior s z) F
      (Predictor.retainedPicard hN s x z (Channel.posteriorMean prior s z) F k) i j)

/-- The complex extension `𝒰f` of the correction of the update `k` on `I_ι`. -/
def retainedTrajCPiece (i : Fin M) : ℂ → EuclideanSpace ℂ ι :=
  Predictor.retainedCPiece hN s x (retainedTrajCData prior hN s x z F k) i

end Defs

/-- **The analytic extension of the residual** on `E_ρ(I_ι)`:
`𝓡(u) = ∂_u(𝒰f)(u) - ζ_u` (cache error `0`). -/
def retainedTrajCResidual {N M : ℕ} (hN : 0 < N) (s h Cstar ρ : ℝ) (x : Fin (M + 1) → ℝ)
    (z : EuclideanSpace ℝ ι) (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (i : Fin M)
    (u : ℂ) : EuclideanSpace ℂ ι :=
  deriv (retainedTrajCPiece prior hN s x z F k i) u -
    retainedTrajCField prior N s h Cstar ρ (x i.castSucc) (x i.succ) z
      (retainedHullCoefficients hN s x (Channel.posteriorMean prior s z) F z k i) u

/-! ### Entire extension of the correction -/

section Piece

variable {N M : ℕ} (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (z : EuclideanSpace ℝ ι)
  (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (i : Fin M)

theorem differentiable_retainedTrajCPiece :
    Differentiable ℂ (retainedTrajCPiece prior hN s x z F k i) := fun w =>
  (Predictor.hasDerivAt_retainedCPiece hN s x (retainedTrajCData prior hN s x z F k) i w).differentiableAt

/-- The derivative of the entire extension is entire. -/
theorem differentiable_deriv_retainedTrajCPiece :
    Differentiable ℂ (deriv (retainedTrajCPiece prior hN s x z F k i)) := fun w =>
  (((differentiable_retainedTrajCPiece prior hN s x z F k i).analyticAt w).deriv).differentiableAt

variable {h : ℝ} (hm : Predictor.RetainedMeshHyp s h x)

include hm in
/-- On the real subinterval the extension is the complexified stored correction. -/
theorem retainedTrajCPiece_ofReal {t : ℝ} (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    retainedTrajCPiece prior hN s x z F k i (t : ℂ) =
      realEuclideanComplexification
        (Predictor.retainedCorrection hN s x
          (Predictor.retainedNodalData hN s x (Channel.posteriorMean prior s z) F
            (Predictor.retainedPicard hN s x z (Channel.posteriorMean prior s z) F k)) t) := by
  have h1 := Predictor.retainedCorrection_map
    (realEuclideanComplexification.toContinuousLinearMap) hN s x
    (Predictor.retainedNodalData hN s x (Channel.posteriorMean prior s z) F
      (Predictor.retainedPicard hN s x z (Channel.posteriorMean prior s z) F k)) t
  unfold retainedTrajCPiece
  rw [Predictor.retainedCPiece_eq_retainedCorrection hm _ i ht]
  exact h1

include hm in
/-- On the real subinterval the complexified candidate is the complexified Euler trajectory plus the
extension. -/
theorem retainedTrajCZp_eq_of_mem {t : ℝ} (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    retainedTrajCZp prior hN s x z F k t =
      realEuclideanComplexification
          (Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) t) +
        retainedTrajCPiece prior hN s x z F k i (t : ℂ) := by
  rw [retainedTrajCPiece_ofReal prior hN s x z F k i hm ht]
  unfold retainedTrajCZp retainedTrajIterate
  rw [Predictor.retainedPicard_succ, map_add]

end Piece

/-! ### The residual has the analytic extension required by `lem:residual-validation` -/

section Main

variable {N M : ℕ} {hN : 0 < N} {s h Cstar cρ : ℝ} {x : Fin (M + 1) → ℝ}
  (hm : Predictor.RetainedMeshHyp s h x)
variable {z : EuclideanSpace ℝ ι} {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : ℕ}
  {L D Q δ B : ℝ}

include hm in
/-- **Extension property on the real subinterval.**  For every one-sided derivative `d` of the
complexified candidate `Z^P` within `I_ι` at `t ∈ I_ι`, the extension `𝓡` satisfies
`𝓡(t) = d - m_t(Z^P(t))`.  (The derivative of `Z^P` within `I_ι` is unique.) -/
theorem retainedTrajCResidual_eq_derivative (i : Fin M) (hh : 0 < h) (hC : 0 < Cstar) {ρ : ℝ}
    (hρ : 0 < ρ) {t : ℝ} (ht : t ∈ Icc (x i.castSucc) (x i.succ)) {d : EuclideanSpace ℂ ι}
    (hd : HasDerivWithinAt (retainedTrajCZp prior hN s x z F k) d
      (Icc (x i.castSucc) (x i.succ)) t) :
    retainedTrajCResidual prior hN s h Cstar ρ x z F k i (t : ℂ) =
      d - retainedTrajCMfield prior t (retainedTrajCZp prior hN s x z F k t) := by
  have hab : x i.castSucc < x i.succ := Predictor.retainedMesh_lt hm i
  have hE : HasDerivAt (fun t : ℝ => realEuclideanComplexification
      (Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) t))
      (realEuclideanComplexification
        (Real.exp (t - s) • Channel.posteriorMean prior s z)) t :=
    by
    have h1 := (realEuclideanComplexification.toContinuousLinearMap.hasFDerivAt
      (x := Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) t)).comp_hasDerivAt t
      (Predictor.hasDerivAt_directEulerCurve s z (Channel.posteriorMean prior s z) t)
    simpa [Function.comp_def] using h1
  have hP0 : HasDerivAt (retainedTrajCPiece prior hN s x z F k i)
      (deriv (retainedTrajCPiece prior hN s x z F k i) (t : ℂ)) (t : ℂ) :=
    ((differentiable_retainedTrajCPiece prior hN s x z F k i) (t : ℂ)).hasDerivAt
  have hP : HasDerivAt (fun t : ℝ => retainedTrajCPiece prior hN s x z F k i (t : ℂ))
      (deriv (retainedTrajCPiece prior hN s x z F k i) (t : ℂ)) t := by
    have h1 := hP0.scomp (𝕜 := ℝ) t (Complex.ofRealCLM.hasDerivAt (x := t))
    rw [show Complex.ofRealCLM 1 = (1 : ℂ) by simp, one_smul] at h1
    exact h1
  have hZ : HasDerivWithinAt (retainedTrajCZp prior hN s x z F k)
      (realEuclideanComplexification (Real.exp (t - s) • Channel.posteriorMean prior s z) +
        deriv (retainedTrajCPiece prior hN s x z F k i) (t : ℂ))
      (Icc (x i.castSucc) (x i.succ)) t :=
    (hE.add hP).hasDerivWithinAt.congr_of_mem
      (fun y hy => retainedTrajCZp_eq_of_mem prior hN s x z F k i hm hy) ht
  have hdd := (uniqueDiffOn_Icc hab t ht).eq_deriv _ hd hZ
  rw [hdd, retainedTrajCMfield_Zp]
  unfold retainedTrajCResidual
  rw [retainedTrajCField_real prior N s h Cstar ρ z hm hh hC hρ ht, map_sub, map_smul]
  abel

include hm in
/-- **Analyticity and explicit bound of the residual on `E_{ρ_J}(I_ι)`.**  Let
`ρ_J = 1 + c_ρ/(N+1)`, `0 ≤ c_ρ ≤ min{2, (N+1)/20}`, `C_* ≥ 4`, `3h ≤ log 2`.  Assume the genuine
posterior tests of the `2J` auxiliary points of the update `k` (`hT`), the tilt guard `hc` and the
scalar guard `heps` (`18 h²` bound of `‖c_u‖` on the ellipses), and that `B` bounds the centered nodal
data of the update on the subintervals `ι' ≤ ι`.  Then `𝓡 = retainedTrajCResidual` is complex
differentiable on an open neighbourhood of `E_{ρ_J}(I_ι)` and
`‖𝓡‖ ≤ V := retainedCDerivConstant N c_ρ · B + 2 √(128 C(2) Q L)` there. -/
theorem retainedTrajC_residual_analytic (i : Fin M) (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    (hC : 4 ≤ Cstar) (hc0 : 0 ≤ cρ) (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hc2 : cρ ≤ 2)
    (hT : RetainedTrajectoryTested prior hN s h Cstar (Predictor.rhoJ cρ (N + 1)) x i z F k
      L D Q δ)
    (hc : 64 * (18 * h ^ 2) * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80)
    (heps : 3584 * (18 * h ^ 2 * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q)
    (hB : ∀ i' : Fin M, i' ≤ i → ∀ j : Fin (N + 1),
      ‖Predictor.retainedNodalData hN s x (Channel.posteriorMean prior s z) F
        (Predictor.retainedPicard hN s x z (Channel.posteriorMean prior s z) F k) i' j‖ ≤ B) :
    Predictor.AnalyticOnBernsteinEllipse (x i.castSucc) (x i.succ) (Predictor.rhoJ cρ (N + 1))
      (Predictor.retainedCDerivConstant N cρ * B +
        2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L))
      (retainedTrajCResidual prior hN s h Cstar (Predictor.rhoJ cρ (N + 1)) x z F k i) := by
  have hr := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  have h3' : 3 * h ≤ 1 := h3.trans (Real.log_two_lt_d9.le.trans (by norm_num))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl 0)
  have hBc : ∀ i' : Fin M, i' ≤ i → ‖retainedTrajCData prior hN s x z F k i'‖ ≤ B := fun i' hi' =>
    (pi_norm_le_iff_of_nonneg hB0).mpr fun j => by
      simpa [retainedTrajCData] using hB i' hi' j
  apply Predictor.AnalyticOnBernsteinEllipse.of_filled_bound hr.1
    (isOpen_retainedTrajCOpen prior N s h Cstar _ (x i.castSucc) (x i.succ) z _ hT.exp_start)
    (((differentiable_deriv_retainedTrajCPiece prior hN s x z F k i).differentiableOn).sub
      (differentiableOn_retainedTrajCField prior N s h Cstar _ (x i.castSucc) (x i.succ) z _
        hT.exp_start))
  · rw [Predictor.joukowskiFilledEllipse_eq_panelEllipse]
    exact panelEllipse_subset_retainedTrajCOpen prior hm hh h3 hr.1 hr.2 hC i hT hc
  · intro u hu
    rw [Predictor.joukowskiFilledEllipse_eq_panelEllipse] at hu
    obtain ⟨d, hd, hdn⟩ := Predictor.exists_hasDerivAt_retainedCPiece_rhoJ_norm_le hm
      (retainedTrajCData prior hN s x z F k) h3' hc0 hc2 i hBc hu
    have hfield := retainedTrajCField_norm_le prior hm hh h3 hr.1 hr.2 hC i hT hc heps hu
    show ‖deriv (retainedTrajCPiece prior hN s x z F k i) u -
      retainedTrajCField prior N s h Cstar _ (x i.castSucc) (x i.succ) z _ u‖ ≤ _
    have hdu : deriv (retainedTrajCPiece prior hN s x z F k i) u = d := hd.deriv
    rw [hdu]
    exact (norm_sub_le _ _).trans (add_le_add hdn hfield)

include hm in
/-- **`hanal` of `residual_validation_lemma` for the retained candidate.**  For the complexified
candidate `Z^P`, the field `m` (`retainedTrajCMfield`) and the subinterval `I_ι`, there is `g : ℂ → ℂ^ι`
with `g(t) = d - m_t(Z^P(t))` for every one-sided derivative `d` of `Z^P` within `I_ι` at `t ∈ I_ι`,
which is `AnalyticOnBernsteinEllipse` on `E_{ρ_J}(I_ι)` with the explicit bound `V`
(`J = N + 1` Picard nodes). -/
theorem retainedTrajC_hanal (i : Fin M) (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    (hC : 4 ≤ Cstar) (hc0 : 0 ≤ cρ) (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hc2 : cρ ≤ 2)
    (hT : RetainedTrajectoryTested prior hN s h Cstar (Predictor.rhoJ cρ (N + 1)) x i z F k
      L D Q δ)
    (hc : 64 * (18 * h ^ 2) * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80)
    (heps : 3584 * (18 * h ^ 2 * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q)
    (hB : ∀ i' : Fin M, i' ≤ i → ∀ j : Fin (N + 1),
      ‖Predictor.retainedNodalData hN s x (Channel.posteriorMean prior s z) F
        (Predictor.retainedPicard hN s x z (Channel.posteriorMean prior s z) F k) i' j‖ ≤ B) :
    ∃ g : ℂ → EuclideanSpace ℂ ι,
      (∀ t ∈ Icc (x i.castSucc) (x i.succ), ∀ d : EuclideanSpace ℂ ι,
        HasDerivWithinAt (retainedTrajCZp prior hN s x z F k) d
          (Icc (x i.castSucc) (x i.succ)) t →
        g (t : ℂ) = d - retainedTrajCMfield prior t (retainedTrajCZp prior hN s x z F k t)) ∧
      Predictor.AnalyticOnBernsteinEllipse (x i.castSucc) (x i.succ) (Predictor.rhoJ cρ (N + 1))
        (Predictor.retainedCDerivConstant N cρ * B +
          2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L)) g := by
  have hr := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  refine ⟨retainedTrajCResidual prior hN s h Cstar (Predictor.rhoJ cρ (N + 1)) x z F k i,
    fun t ht d hd => retainedTrajCResidual_eq_derivative prior hm i hh (by linarith)
      (by unfold Predictor.rhoJ; linarith [hr.1]) ht hd,
    retainedTrajC_residual_analytic prior hm i hh h3 hC hc0 hc1 hc2 hT hc heps hB⟩

/-- The bound of `AnalyticOnBernsteinEllipse` may be enlarged (e.g. to the manuscript's `Ω_h`). -/
theorem retainedTrajC_analyticOnBernsteinEllipse_mono {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {a b ρ M₁ M₂ : ℝ} {f : ℂ → V}
    (hf : Predictor.AnalyticOnBernsteinEllipse a b ρ M₁ f) (h : M₁ ≤ M₂) :
    Predictor.AnalyticOnBernsteinEllipse a b ρ M₂ f := by
  obtain ⟨U, hU, hd, hs, hb⟩ := hf
  exact ⟨U, hU, hd, hs, fun z hz => (hb z hz).trans h⟩

include hm in
/-- **Soundness of the residual test for the retained exact-score comparison candidate**
(`lem:residual-validation`, first implication, `hanal` discharged).  The candidate is `Z^P = Z^{[k+1]}`
(complexified), the field is `retainedTrajCMfield`, the interpolation subintervals are the
`I_ι = [x_ι, x_{ι+1}]` of the retained mesh and `V ≥ retainedCDerivConstant N c_ρ · B +
2 √(128 C(2) Q L)` is the analytic bound.  All other hypotheses are those of
`residual_validation_sound` with the Picard node count `J = N + 1` and `Nv + 1` validation nodes. -/
theorem retainedTrajC_residual_validation_sound {Nv : ℕ} (hNv : 0 < Nv)
    {Cgrid CL Cest ε Vb εest : ℝ} (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2) (hC : 4 ≤ Cstar)
    (hcρ : 0 < cρ) (hcρ1 : cρ ≤ 1) (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hε : 0 < ε)
    (hB0 : 0 ≤ B)
    (hVb : Predictor.retainedCDerivConstant N cρ * B +
      2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L) ≤ Vb)
    (hCg : 48 / cρ ≤ Cgrid) (hCL : 1 ≤ CL * Real.log ((Nv : ℝ) + 1)) (hCest : 16 * CL ≤ Cest)
    (hgrid : Cgrid * ((N + 1 : ℕ) : ℝ) * Real.log (2 + Cgrid * ((N + 1 : ℕ) : ℝ) * Vb / ε) ≤
      (Nv : ℝ) + 1)
    (hest : εest ≤ ε / (Cest * Real.log ((Nv : ℝ) + 1)))
    (hT : ∀ i : Fin M, RetainedTrajectoryTested prior hN s h Cstar (Predictor.rhoJ cρ (N + 1)) x i
      z F k L D Q δ)
    (hc : 64 * (18 * h ^ 2) * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80)
    (heps : 3584 * (18 * h ^ 2 * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q)
    (hB : ∀ (i' : Fin M) (j : Fin (N + 1)),
      ‖Predictor.retainedNodalData hN s x (Channel.posteriorMean prior s z) F
        (Predictor.retainedPicard hN s x z (Channel.posteriorMean prior s z) F k) i' j‖ ≤ B)
    (dZ mhat : Fin M → Fin (Nv + 1) → EuclideanSpace ℂ ι)
    (hdZ : ∀ i j, HasDerivWithinAt (retainedTrajCZp prior hN s x z F k) (dZ i j)
      (Icc (x i.castSucc) (x i.succ))
      (Predictor.lobattoNode (Nv + 1) (by omega) (x i.castSucc) (x i.succ) j))
    (hmhat : ∀ i j, ‖mhat i j - retainedTrajCMfield prior
        (Predictor.lobattoNode (Nv + 1) (by omega) (x i.castSucc) (x i.succ) j)
        (retainedTrajCZp prior hN s x z F k
          (Predictor.lobattoNode (Nv + 1) (by omega) (x i.castSucc) (x i.succ) j))‖ ≤ εest)
    (haccept : Predictor.ResidualTestAccepts CL ε Nv dZ mhat) :
    ∀ i : Fin M, ∀ t ∈ Icc (x i.castSucc) (x i.succ), ∀ d : EuclideanSpace ℂ ι,
      HasDerivWithinAt (retainedTrajCZp prior hN s x z F k) d (Icc (x i.castSucc) (x i.succ)) t →
      ‖d - retainedTrajCMfield prior t (retainedTrajCZp prior hN s x z F k t)‖ ≤ 5 / 8 * ε := by
  have hc2 : cρ ≤ 2 := by linarith
  have hVb0 : 0 ≤ Vb := (add_nonneg (mul_nonneg (Predictor.retainedCDerivConstant_nonneg N cρ) hB0)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).trans hVb
  have hanal : ∀ i : Fin M, ∃ g : ℂ → EuclideanSpace ℂ ι,
      (∀ t ∈ Icc (x i.castSucc) (x i.succ), ∀ d : EuclideanSpace ℂ ι,
        HasDerivWithinAt (retainedTrajCZp prior hN s x z F k) d
          (Icc (x i.castSucc) (x i.succ)) t →
        g (t : ℂ) = d - retainedTrajCMfield prior t (retainedTrajCZp prior hN s x z F k t)) ∧
      Predictor.AnalyticOnBernsteinEllipse (x i.castSucc) (x i.succ)
        (Predictor.rhoJ cρ (N + 1)) Vb g := by
    intro i
    obtain ⟨g, hg, hA⟩ := retainedTrajC_hanal prior hm i hh h3 hC hcρ.le hc1 hc2 (hT i) hc heps
      (fun i' _ j => hB i' j)
    exact ⟨g, hg, retainedTrajC_analyticOnBernsteinEllipse_mono hA hVb⟩
  refine Predictor.residual_validation_sound (N := Nv) (J := N + 1) hNv (Nat.succ_pos N) hcρ hcρ1
    hε hVb0 hCg hCL hCest hgrid hest (fun i => x i.castSucc) (fun i => x i.succ)
    (fun i => Predictor.retainedMesh_lt hm i) (retainedTrajCZp prior hN s x z F k)
    (retainedTrajCMfield prior) hanal dZ mhat hdZ ?_ haccept
  intro i j
  exact hmhat i j

end Main

end SqrtDiffusion.Posterior
