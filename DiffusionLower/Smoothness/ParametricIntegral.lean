import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Smoothness of a parametric integral over a compact carrier

Milestone M7.6.  Mathlib's `Analysis/Calculus/ParametricIntegral.lean` stops at
the first derivative.  This file runs the induction once, in the case the
constructions need: a finite measure carried by a compact set, and an integrand
that is jointly `C^∞` in the parameter and the integration variable.  Then
every derivative is bounded on a compact product, so the dominating function at
each order is a constant and the induction closes.

The types are in `Type` rather than `Type*` because the induction replaces the
value space `F` by `E →L[ℝ] F` at each step, which would otherwise raise the
universe.  Every application here is in `Type`.
-/

open MeasureTheory Set Metric
open scoped ContDiff Topology

namespace DiffusionLower

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

section Bounds

variable {μ : Measure X} {B : Set X} {U : Set E}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] in
/-- Almost every point lies on the carrier. -/
theorem ae_mem_carrier (hμB : μ Bᶜ = 0) : ∀ᵐ y ∂μ, y ∈ B := mem_ae_iff.2 hμB

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- A jointly continuous integrand is bounded on a small parameter ball times
the carrier. -/
theorem exists_ball_bound {F : Type} [NormedAddCommGroup F]
    (hU : IsOpen U) (hB : IsCompact B) {ψ : E → X → F}
    (hψ : ContinuousOn (fun p : E × X => ψ p.1 p.2) (U ×ˢ (univ : Set X)))
    {a₀ : E} (ha₀ : a₀ ∈ U) :
    ∃ ε > 0, closedBall a₀ ε ⊆ U ∧ ∃ C : ℝ,
      ∀ a ∈ closedBall a₀ ε, ∀ y ∈ B, ‖ψ a y‖ ≤ C := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU a₀ ha₀
  have hsub : closedBall a₀ (r / 2) ⊆ U := fun a ha =>
    hrU (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 ha) (by linarith)))
  have hK : IsCompact (closedBall a₀ (r / 2) ×ˢ B) :=
    (isCompact_closedBall a₀ (r / 2)).prod hB
  have hcont : ContinuousOn (fun p : E × X => ψ p.1 p.2) (closedBall a₀ (r / 2) ×ˢ B) :=
    hψ.mono fun p hp => ⟨hsub hp.1, mem_univ _⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨r / 2, by linarith, hsub, C, fun a ha y hy => hC (a, y) ⟨ha, hy⟩⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] in
/-- Continuity in the integration variable, at a fixed parameter. -/
theorem continuous_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hU : IsOpen U) {ψ : E → X → F}
    (hψ : ContinuousOn (fun p : E × X => ψ p.1 p.2) (U ×ˢ (univ : Set X)))
    {a : E} (ha : a ∈ U) : Continuous (ψ a) := by
  have hmap : Continuous fun y : X => ((a, y) : E × X) := continuous_const.prodMk continuous_id
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hmem : ((a, y) : E × X) ∈ U ×ˢ (univ : Set X) := ⟨ha, mem_univ _⟩
  have hnhds : U ×ˢ (univ : Set X) ∈ 𝓝 ((a, y) : E × X) :=
    (hU.prod isOpen_univ).mem_nhds hmem
  exact (hψ.continuousAt hnhds).comp hmap.continuousAt

omit [NormedSpace ℝ X] in
/-- A bounded continuous integrand is integrable against a finite measure
carried by the compact set. -/
theorem integrable_of_carrier_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [IsFiniteMeasure μ] (hμB : μ Bᶜ = 0) {ψ : X → F} (hc : Continuous ψ)
    {C : ℝ} (hCb : ∀ y ∈ B, ‖ψ y‖ ≤ C) : Integrable ψ μ := by
  refine (integrable_const C).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_mem_carrier hμB] with y hy using hCb y hy

end Bounds

section Induction

variable {μ : Measure X} [IsFiniteMeasure μ] {B : Set X} {U : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The partial derivative in the parameter of a jointly smooth integrand is
again jointly smooth. -/
theorem contDiffOn_partialFDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hU : IsOpen U) {φ : E → X → F}
    (hφ : ContDiffOn ℝ ∞ (fun p : E × X => φ p.1 p.2) (U ×ˢ (univ : Set X))) :
    ContDiffOn ℝ ∞ (fun p : E × X => fderiv ℝ (fun a => φ a p.2) p.1)
      (U ×ˢ (univ : Set X)) := by
  have hUX : IsOpen (U ×ˢ (univ : Set X)) := hU.prod isOpen_univ
  have hΦ' : ContDiffOn ℝ ∞ (fderiv ℝ fun p : E × X => φ p.1 p.2) (U ×ˢ (univ : Set X)) :=
    hφ.fderiv_of_isOpen hUX (by simp)
  refine (ContDiffOn.clm_comp hΦ'
    (contDiffOn_const (c := ContinuousLinearMap.inl ℝ E X))).congr fun p hp => ?_
  have hmem : p ∈ U ×ˢ (univ : Set X) := hp
  have hslice : HasFDerivAt (fun a : E => ((a, p.2) : E × X))
      (ContinuousLinearMap.inl ℝ E X) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hΦat : HasFDerivAt (fun q : E × X => φ q.1 q.2)
      (fderiv ℝ (fun q : E × X => φ q.1 q.2) p) p :=
    ((hφ.differentiableOn (by simp)).differentiableAt (hUX.mem_nhds hmem)).hasFDerivAt
  have hcomp := hΦat.comp p.1 hslice
  exact hcomp.fderiv

/-- The induction: the integral of a jointly smooth integrand over a finite
measure carried by a compact set is `C^n` in the parameter, for every `n`. -/
private theorem contDiffOn_integral_nat (hU : IsOpen U) (hB : IsCompact B)
    (hμB : μ Bᶜ = 0) (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (φ : E → X → F),
      ContDiffOn ℝ ∞ (fun p : E × X => φ p.1 p.2) (U ×ˢ (univ : Set X)) →
      ContDiffOn ℝ n (fun a => ∫ y, φ a y ∂μ) U := by
  induction n with
  | zero =>
    intro F _ _ _ φ hφ
    rw [Nat.cast_zero, contDiffOn_zero]
    intro a₀ ha₀
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨ε, hε, hball, C, hC⟩ := exists_ball_bound hU hB hφ.continuousOn ha₀
    refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
    · filter_upwards [hU.mem_nhds ha₀] with a ha using
        (continuous_slice hU hφ.continuousOn ha).aestronglyMeasurable
    · filter_upwards [Metric.closedBall_mem_nhds a₀ hε] with a ha
      filter_upwards [ae_mem_carrier hμB] with y hy using hC a ha y hy
    · filter_upwards [ae_mem_carrier hμB] with y _
      have hmap : Continuous fun a : E => ((a, y) : E × X) :=
        continuous_id.prodMk continuous_const
      have hnhds : U ×ˢ (univ : Set X) ∈ 𝓝 ((a₀, y) : E × X) :=
        (hU.prod isOpen_univ).mem_nhds ⟨ha₀, mem_univ _⟩
      have hcomp := ContinuousAt.comp (g := fun q : E × X => φ q.1 q.2)
        (f := fun a : E => ((a, y) : E × X)) (x := a₀)
        (hφ.continuousOn.continuousAt hnhds) hmap.continuousAt
      exact hcomp
  | succ n ih =>
    intro F _ _ _ φ hφ
    have hUX : IsOpen (U ×ˢ (univ : Set X)) := hU.prod isOpen_univ
    set D : E → X → (E →L[ℝ] F) := fun a y => fderiv ℝ (fun a' => φ a' y) a with hD
    have hDsmooth : ContDiffOn ℝ ∞ (fun p : E × X => D p.1 p.2) (U ×ˢ (univ : Set X)) :=
      contDiffOn_partialFDeriv hU hφ
    have hslice : ∀ (y : X), ∀ a ∈ U, HasFDerivAt (fun a' => φ a' y) (D a y) a := by
      intro y a ha
      have hmap : HasFDerivAt (fun a' : E => ((a', y) : E × X))
          (ContinuousLinearMap.inl ℝ E X) a :=
        (hasFDerivAt_id a).prodMk (hasFDerivAt_const y a)
      have hΦat : HasFDerivAt (fun q : E × X => φ q.1 q.2)
          (fderiv ℝ (fun q : E × X => φ q.1 q.2) (a, y)) (a, y) :=
        ((hφ.differentiableOn (by simp)).differentiableAt
          (hUX.mem_nhds ⟨ha, mem_univ _⟩)).hasFDerivAt
      exact (hΦat.comp a hmap).differentiableAt.hasFDerivAt
    have hderiv : ∀ a₀ ∈ U,
        HasFDerivAt (fun a => ∫ y, φ a y ∂μ) (∫ y, D a₀ y ∂μ) a₀ := by
      intro a₀ ha₀
      obtain ⟨ε, hε, hball, C, hC⟩ := exists_ball_bound hU hB hφ.continuousOn ha₀
      obtain ⟨ε', hε', hball', C', hC'⟩ := exists_ball_bound hU hB hDsmooth.continuousOn ha₀
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (bound := fun _ => C') (F' := D) (Metric.ball_mem_nhds a₀ hε') ?_ ?_ ?_ ?_
        (integrable_const C') ?_
      · filter_upwards [hU.mem_nhds ha₀] with a ha using
          (continuous_slice hU hφ.continuousOn ha).aestronglyMeasurable
      · exact integrable_of_carrier_bound hμB
          (continuous_slice hU hφ.continuousOn ha₀) (hC a₀ (mem_closedBall_self hε.le))
      · exact (continuous_slice hU hDsmooth.continuousOn ha₀).aestronglyMeasurable
      · filter_upwards [ae_mem_carrier hμB] with y hy a ha using
          hC' a (ball_subset_closedBall ha) y hy
      · filter_upwards [ae_mem_carrier hμB] with y _ a ha using
          hslice y a (hball' (ball_subset_closedBall ha))
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; ring,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun a ha => (hderiv a ha).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    refine (ih D hDsmooth).congr fun a ha => ?_
    exact (hderiv a ha).fderiv

end Induction

/-- **M7.6, the general step.**  If `μ` is a finite measure carried by a compact
set `B` and the integrand is jointly `C^∞` on `U ×ˢ univ` with `U` open, then
the parametric integral is `C^∞` on `U`. -/
theorem contDiffOn_integral_of_compact_carrier {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure X} [IsFiniteMeasure μ]
    {B : Set X} {U : Set E} (hU : IsOpen U) (hB : IsCompact B) (hμB : μ Bᶜ = 0)
    (φ : E → X → F)
    (hφ : ContDiffOn ℝ ∞ (fun p : E × X => φ p.1 p.2) (U ×ˢ (univ : Set X))) :
    ContDiffOn ℝ ∞ (fun a => ∫ y, φ a y ∂μ) U := by
  rw [contDiffOn_infty]
  exact fun n => contDiffOn_integral_nat hU hB hμB n φ hφ

end DiffusionLower
