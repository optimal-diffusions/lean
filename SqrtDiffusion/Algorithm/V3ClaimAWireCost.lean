import SqrtDiffusion.Algorithm.V3CorrectorLocalStep
import SqrtDiffusion.Algorithm.V3CorrectorScoreMin
import SqrtDiffusion.Diffusion.ReverseSolutionCut
import SqrtDiffusion.Diffusion.BrownianVectorRestriction

/-!
# The exact physical score error as a round cost

The squared Hellinger bound `claimA_for_local_step` contains the physical score error integral along the exact
diffusion.  Here it is written in the form used by the comparison layer: as an iterated integral of a cost
`φ_u(x)` against the exact transition kernels from `s` to `u`.

* `exactPhysicalPath_eval_law`: the law of the exact path at elapsed time `u` is the transition kernel of the
  horizon `[s, s+u]` (consistency of `reverseSolutionPath` across horizons).
* `exactCost_le_roundCost`: the exact-score integral is at most `(1+η)²` times the integral over `u ∈ (s, s+h]`
  of `φ_u` against the transition kernels.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory InformationTheory Set ScoreProgram Filter Predictor
open scoped Topology ENNReal
open SqrtDiffusion SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Simulation.OneCoin

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0 ≤ D)
variable (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)

/-- **Consistency of the exact path across horizons**: the law of the exact path at elapsed time `u` is the
transition kernel of the horizon `[s, s+u]`. -/
theorem exactPhysicalPath_eval_law (s h eta : ℝ) (heta : 0 < eta) (hh : 0 ≤ h) (hab : s ≤ s + h)
    (x : EuclideanSpace ℝ ι) (u : ℝ) (hu : u ∈ Icc 0 h) :
    (vectorPathLaw hh ι).map (fun w => exactPhysicalPath s h eta prior hD hmom heta hab x w ⟨u, hu⟩) =
      Diffusion.reverseTransitionKernel prior hD hmom heta.le
        (le_add_of_nonneg_right hu.1 : s ≤ s + u) x := by
  have hac : s ≤ s + u := le_add_of_nonneg_right hu.1
  have hcb : s + u ≤ s + h := by linarith [hu.2]
  have hr : Measurable (forcingRestriction (a := 0) (b := h) (c := 0) (d := u) (E := EuclideanSpace ℝ ι)
      le_rfl hu.2) := measurable_forcingRestriction le_rfl hu.2
  have hG : Measurable (fun v : VectorPath s (s + u) ι =>
      reverseSolutionPath prior hD hmom heta.le hac (x, v) ⟨s + u, hac, le_rfl⟩) :=
    (ContinuousMap.measurable_eval _).comp
      ((measurable_reverseSolutionPath prior hD hmom heta.le hac).comp (measurable_prodMk_left))
  have hpt : (fun w => exactPhysicalPath s h eta prior hD hmom heta hab x w ⟨u, hu⟩) =
      (fun v : VectorPath s (s + u) ι =>
        reverseSolutionPath prior hD hmom heta.le hac (x, v) ⟨s + u, hac, le_rfl⟩) ∘
      (shiftPath s u ∘ (forcingRestriction (a := 0) (b := h) (c := 0) (d := u) le_rfl hu.2)) := by
    funext w
    have h1 : exactPhysicalPath s h eta prior hD hmom heta hab x w ⟨u, hu⟩ =
        reverseSolutionPath prior hD hmom heta.le (hac.trans hcb) (x, shiftPath s h w)
          ⟨s + u, hac, hcb⟩ := rfl
    rw [h1, reverseSolutionPath_cut_value prior hD hmom heta.le hac hcb]
    have h2 : vectorPast (a := s) hcb (shiftPath s h w) =
        shiftPath s u (forcingRestriction (a := 0) (b := h) (c := 0) (d := u) le_rfl hu.2 w) := by
      ext t i
      rfl
    simp only [Function.comp_apply, h2]
  rw [hpt, ← Measure.map_map hG ((measurable_shiftPath s u).comp hr),
    ← Measure.map_map (measurable_shiftPath s u) hr, vectorPathLaw_prefix hu.2 hu.1,
    vectorPathLaw_map_shift s u hu.1, Diffusion.reverseTransitionKernel_apply]


/-- `ofReal ∫ f ≤ ∫⁻ ofReal f` for non-negative `f`. -/
theorem wire_ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  by_cases hi : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf)).le
  · rw [integral_undef hi]
    simp

theorem setLIntegral_translate (s h : ℝ) (G : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioc 0 h, G (s + u) = ∫⁻ u in Ioc s (s + h), G u := by
  have hmp : MeasurePreserving (fun u : ℝ => s + u) volume volume := measurePreserving_add_left volume s
  have hpre : (fun u : ℝ => s + u) ⁻¹' Ioc s (s + h) = Ioc 0 h := by
    ext u; simp
  rw [← hpre]
  exact hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft s) G (Ioc s (s + h))

/-- **The exact physical score error as a round cost.**  The exact-score integral of `claimA_for_local_step`
is at most `(1+η)²` times the integral over `u ∈ (s, s+h]` of the cost `φ_u` against the exact transition
kernels `T u` from `s` to `u`. -/
theorem exactCost_le_roundCost {d J : ℕ} (hJ : 2 ≤ J) (s h eta : ℝ)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior] {D : ℝ} (hD : 0 ≤ D)
    (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z m : EuclideanSpace ℝ (Fin d)) (stored : CorrectorStored J (Fin d))
    (hhpos : 0 < h) (heta : 0 < eta) {R : ℝ} (hR : 0 ≤ R)
    (hscore : Measurable (Function.uncurry score)) (hab : s ≤ s + h)
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hφm : Measurable (Function.uncurry φ))
    (hφ : ∀ u x, ENNReal.ofReal (‖Oracle.normalizedField score u x - Channel.posteriorMean prior u x‖ ^ 2) ≤ φ u x)
    (T : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (hT : ∀ u (hu : u ∈ Ioc s (s + h)),
      T u = Diffusion.reverseTransitionKernel prior hD hmom heta.le (hu.1.le : s ≤ u) z) :
    ENNReal.ofReal (∫ q, physicalScoreError hJ s h eta R (fun _ : Unit => z) (fun _ : Unit => m)
        (fun _ : Unit => stored) hhpos.le (exactVarianceScore prior) score q.1 q.2
        ∂(exactPhysicalLaw s h eta (fun _ : Unit => z) prior hD hmom heta hhpos.le hab (Measure.dirac ()))) ≤
      ENNReal.ofReal ((1 + eta) ^ 2) * ∫⁻ u in Ioc s (s + h), ∫⁻ x, φ u x ∂(T u) := by
  set W := vectorPathLaw hhpos.le (Fin d) with hW
  set P : VectorPath 0 h (Fin d) → VectorPath 0 h (Fin d) :=
    fun w => exactPhysicalPath s h eta prior hD hmom heta hab z w with hP
  have hPm : Measurable P :=
    measurable_exactPhysicalPath_comp s h eta prior hD hmom heta hab measurable_const measurable_id
  set g : Unit × VectorPath 0 h (Fin d) → ℝ := fun q => physicalScoreError hJ s h eta R (fun _ : Unit => z) (fun _ : Unit => m)
    (fun _ : Unit => stored) hhpos.le (exactVarianceScore prior) score q.1 q.2 with hg
  have hg0 : ∀ q, 0 ≤ g q := fun q => by
    refine intervalIntegral.integral_nonneg hhpos.le (fun u _ => by positivity)
  have hF : Measurable (fun w : VectorPath 0 h (Fin d) => ((), P w)) := measurable_const.prodMk hPm
  have hlaw : exactPhysicalLaw s h eta (fun _ : Unit => z) prior hD hmom heta hhpos.le hab (Measure.dirac ()) =
      W.map (fun w => ((), P w)) := by
    have hF' : Measurable (fun p : Unit × VectorPath 0 h (Fin d) => (p.1, P p.2)) :=
      measurable_fst.prodMk (hPm.comp measurable_snd)
    unfold exactPhysicalLaw
    rw [Measure.dirac_prod, Measure.map_map hF' (measurable_prodMk_left (x := ()))]
    rfl
  -- joint measurability of the integrand of the round cost
  set U : ℝ → VectorPath 0 h (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u w => P w (projIcc 0 h hhpos.le u) with hU
  have hUm : Measurable (fun p : ℝ × VectorPath 0 h (Fin d) => U p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable (u := U)
      (fun w => (P w).continuous.comp continuous_projIcc)
      (fun u => (ContinuousMap.measurable_eval (projIcc 0 h hhpos.le u)).comp hPm)
  set Φ : ℝ → VectorPath 0 h (Fin d) → ℝ≥0∞ := fun u w => φ (s + u) (U u w) with hΦ
  have hΦm : Measurable (fun p : ℝ × VectorPath 0 h (Fin d) => Φ p.1 p.2) := by
    have hpair : Measurable (fun p : ℝ × VectorPath 0 h (Fin d) => (s + p.1, U p.1 p.2)) :=
      (measurable_const.add measurable_fst).prodMk hUm
    exact hφm.comp hpair
  -- pathwise bound
  have hpath : ∀ w, ENNReal.ofReal (g ((), P w)) ≤
      ENNReal.ofReal ((1 + eta) ^ 2) * ∫⁻ u in Ioc 0 h, Φ u w := by
    intro w
    have h1 := physicalScoreError_le_min hJ s h eta R (fun _ : Unit => z) (fun _ : Unit => m) (fun _ : Unit => stored)
      hhpos.le heta hR prior score hscore () (P w)
    have h2 := wire_ofReal_integral_le_lintegral (volume.restrict (Ioc 0 h))
      (fun u => min ((1 + eta) ^ 2 * ‖Oracle.normalizedField score (s + u) (P w (projIcc 0 h hhpos.le u)) -
        Channel.posteriorMean prior (s + u) (P w (projIcc 0 h hhpos.le u))‖ ^ 2) ((2 * R) ^ 2))
      (fun u => le_min (by positivity) (by positivity))
    rw [← intervalIntegral.integral_of_le hhpos.le] at h2
    refine (ENNReal.ofReal_le_ofReal h1).trans (h2.trans ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono (fun u => ?_)
    refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl (hφ _ _)
  have hstep1 : ENNReal.ofReal (∫ q, g q ∂(W.map (fun w => ((), P w)))) ≤
      ENNReal.ofReal ((1 + eta) ^ 2) * ∫⁻ w, (∫⁻ u in Ioc 0 h, Φ u w) ∂W := by
    refine (wire_ofReal_integral_le_lintegral _ g hg0).trans ?_
    refine (lintegral_map_le _ hF.aemeasurable).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hpath
  have hswap : ∫⁻ w, (∫⁻ u in Ioc 0 h, Φ u w) ∂W = ∫⁻ u in Ioc 0 h, ∫⁻ w, Φ u w ∂W :=
    (lintegral_lintegral_swap hΦm.aemeasurable).symm
  have hinner : ∀ u ∈ Ioc 0 h, ∫⁻ w, Φ u w ∂W = ∫⁻ x, φ (s + u) x ∂(T (s + u)) := by
    intro u hu
    have hu' : u ∈ Icc 0 h := ⟨hu.1.le, hu.2⟩
    have hsu : s + u ∈ Ioc s (s + h) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hφu : Measurable (φ (s + u)) := hφm.comp (measurable_prodMk_left (x := s + u))
    have hev : Measurable (fun w : VectorPath 0 h (Fin d) => P w ⟨u, hu'⟩) :=
      (ContinuousMap.measurable_eval _).comp hPm
    have e1 : ∀ w, Φ u w = φ (s + u) (P w ⟨u, hu'⟩) := fun w => by
      simp only [hΦ, hU, projIcc_of_mem _ hu']
    simp_rw [e1]
    rw [hT (s + u) hsu, ← exactPhysicalPath_eval_law prior hD hmom s h eta heta hhpos.le hab z u hu',
      lintegral_map hφu hev]
  rw [hlaw] at *
  rw [hswap] at hstep1
  refine hstep1.trans (mul_le_mul' le_rfl ?_)
  rw [← setLIntegral_translate s h (fun u => ∫⁻ x, φ u x ∂(T u))]
  exact le_of_eq (setLIntegral_congr_fun measurableSet_Ioc (fun u hu => hinner u hu))

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
