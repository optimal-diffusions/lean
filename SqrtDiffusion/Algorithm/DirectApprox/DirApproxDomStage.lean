import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomDom
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomLip

/-!
# Query-law domination at the nominal points of a coarse step, under the schedule (gap D, assembled)

The three kinds of nominal points of a coarse step, and the anchor / estimate evaluations at each:

* the Euler look-ahead point `z ↦ Z^{E⋆}(u₊) = eulerMap prior s (3h) z`, constant `e`;
* the auxiliary points `z ↦ x̄^{aux}_{k,a}(z) = coarseAuxiliarySegment … (k, a) 1 z`, constant `e^{3/2}`,
  for the rows `k ≤ m` when the certificates `RhoGood` hold on `S` for the first `m` rows;
* the real values `z ↦ Z^{[k+1],⋆}_u(z) = canonicalCoarsePicard … (k+1) u z` of the exact-score candidate (the
  nominal points of the nodes of the next round), constant `e^{1 + 624 C(2)(C_0+1)⁴}`.

Each statement is the conclusion `restrictedQueryLaw μ (retained t) (query t) ≤ C • ν t` consumed by
`dirProp_firstScoreFailure_le`, on the history measure `μ_H ⊗ γ` (history, own Gaussian draw), the retained set
being `R × univ` intersected with the Gaussian retention event (`anchorQueryRetention`,
`estimateQueryRetention`).  Hypotheses of every statement:

* `hSg`: the certificates `RhoGoodG … κ` at constants at least as good as the hard-wired ones, on the measurable set `S`
  of starting points (this is where gap C feeds gap D);
* `hμ : μ ≤ q_s`, `μ_H.map zOf ≤ μ`, and `R ⊆ zOf ⁻¹' S` (every retained history starts in `S`);
* the displacement `‖Δ‖²/a ≤ c/L` on `R` (`DirApproxDomLip.lean` supplies the bound on `‖Δ‖` for the nodes and the auxiliary
  points).

Nothing here derives `R ⊆ zOf⁻¹' S` or the displacement on `R`: they are properties of the retained set of the
induction (invariants `a_k`, `c_k` of `docs/implementation/T5-domination.md`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.RhoJ SqrtDiffusion.Parameters
open SqrtDiffusion.Algorithm.Execution

section Stage

variable {c : Constants} {data : ProblemData}
variable (D : SchedBridgeData c data) (Cstar : ℝ)
variable (cρ : ℝ) [RhoJOK D.common.J cρ]
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
variable (s h : ℝ)
variable (hD : D.Admissible) (hcal : CoarseTrajectoryCalibration c Cstar) (hC : 32 ≤ Cstar)
variable (hlo : D.hF ≤ h) (hhi : h ≤ D.hC)
variable (m : ℕ) (hm : m ≤ D.common.J)
variable (S : Set (EuclideanSpace ℝ (Fin data.d))) (hS : MeasurableSet S)
variable (κ : RhoGoodConsts)
  (hκ : κ.LE (RhoGoodConsts.hard (D.tolerance h) D.common.L2 D.common.d1))
variable (hSg : ∀ x ∈ S, RhoGoodG cρ prior D.common.two_le_J s h Cstar κ x m)
variable (μ : Measure (EuclideanSpace ℝ (Fin data.d))) (hμ : μ ≤ Channel.outputLaw prior s)
variable {H : Type*} [MeasurableSpace H] (μH : Measure H) [IsFiniteMeasure μH]
variable (zOf : H → EuclideanSpace ℝ (Fin data.d)) (hz : Measurable zOf) (hμH : μH.map zOf ≤ μ)
variable {R : Set H} (hRm : MeasurableSet R) (hR : R ⊆ zOf ⁻¹' S)
variable (a L cc : ℝ) (ha : 0 < a) (hL : 0 < L) (hcc : 0 < cc)

include hprior hD hcal hC hlo hhi hm hS hκ hSg hμ hμH hz hRm hR ha hL hcc in
/-- **Anchor evaluation at the Euler look-ahead point.** -/
theorem dirDom_euler_anchor_domination_schedule
    (Δ : H → EuclideanSpace ℝ (Fin data.d)) (hΔ : Measurable Δ)
    (hsmall : ∀ x ∈ R, ‖Δ x‖ ^ 2 / a ≤ cc / L) :
    Oracle.restrictedQueryLaw (μH.prod (stdGaussian (EuclideanSpace ℝ (Fin data.d))))
        (Oracle.anchorQueryRetention a Δ ∩ R ×ˢ univ)
        (Oracle.displacedAnchorQuery a (eulerMap prior s (3 * h) ∘ zOf) Δ) ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (1 + cc / (2 * L))) •
        Channel.outputLaw prior (s + 3 * h - Real.log (Oracle.queryScale a)) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  obtain ⟨hE, -, -⟩ := rhoJ_comparison_domination_schedule_of_goodG D Cstar cρ prior hprior s h hD hcal
    hC hlo hhi m hm S hS κ hκ hSg μ hμ
  exact dirDom_anchor_domination μH prior (s + 3 * h) a L cc (Real.exp 1) ha hL hcc (Real.exp_pos 1).le zOf hz
    μ hμH hS hRm hR (Posterior.measurable_eulerMap prior hp s (3 * h)) hE Δ hΔ hsmall

include hprior hD hcal hC hlo hhi hm hS hκ hSg hμ hμH hz hRm hR ha hL hcc in
/-- **Anchor evaluation at an auxiliary point of row `k ≤ m`.** -/
theorem dirDom_aux_anchor_domination_schedule (k : Fin D.common.J) (hk : k.val ≤ m)
    (p : HullIndex D.common.J)
    (Δ : H → EuclideanSpace ℝ (Fin data.d)) (hΔ : Measurable Δ)
    (hsmall : ∀ x ∈ R, ‖Δ x‖ ^ 2 / a ≤ cc / L) :
    Oracle.restrictedQueryLaw (μH.prod (stdGaussian (EuclideanSpace ℝ (Fin data.d))))
        (Oracle.anchorQueryRetention a Δ ∩ R ×ˢ univ)
        (Oracle.displacedAnchorQuery a
          ((fun x => coarsePotentialPoint cρ D.common.two_le_J prior s h Cstar x (k, p)) ∘ zOf) Δ) ≤
      ENNReal.ofReal (Real.exp (3 / 2) * Real.exp (1 + cc / (2 * L))) •
        Channel.outputLaw prior (s + 3 * h - Real.log (Oracle.queryScale a)) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  obtain ⟨-, hA, -⟩ := rhoJ_comparison_domination_schedule_of_goodG D Cstar cρ prior hprior s h hD hcal
    hC hlo hhi m hm S hS κ hκ hSg μ hμ
  have h1 := hA k hk p 1 ⟨zero_le_one, le_rfl⟩
  have e : coarseAuxiliarySegment cρ prior D.common.two_le_J s h Cstar (k, p) 1 =
      fun x => coarsePotentialPoint cρ D.common.two_le_J prior s h Cstar x (k, p) := by
    funext x; exact coarseAuxiliarySegment_one cρ prior _ s h Cstar (k, p) x
  rw [e] at h1
  have hT : Measurable (fun x => coarsePotentialPoint cρ D.common.two_le_J prior s h Cstar x (k, p)) := by
    rw [← e]; exact measurable_coarseAuxiliarySegment cρ prior hp D.common.two_le_J s h Cstar (k, p) 1
  exact dirDom_anchor_domination μH prior (s + 3 * h) a L cc (Real.exp (3 / 2)) ha hL hcc
    (Real.exp_pos _).le zOf hz μ hμH hS hRm hR hT h1 Δ hΔ hsmall

include hprior hD hcal hC hlo hhi hm hS hκ hSg hμ hμH hz hRm hR ha hL hcc in
/-- **Anchor evaluation at a node of the next round**: the nominal point is the real value `Z^{[k+1],⋆}_u(z)`
of the exact-score candidate, `u ∈ [s, s+h]`, `k ≤ m`. -/
theorem dirDom_node_anchor_domination_schedule (k : Fin D.common.J) (hk : k.val ≤ m)
    (u : ℝ) (hu : u ∈ Icc s (s + h))
    (Δ : H → EuclideanSpace ℝ (Fin data.d)) (hΔ : Measurable Δ)
    (hsmall : ∀ x ∈ R, ‖Δ x‖ ^ 2 / a ≤ cc / L) :
    Oracle.restrictedQueryLaw (μH.prod (stdGaussian (EuclideanSpace ℝ (Fin data.d))))
        (Oracle.anchorQueryRetention a Δ ∩ R ×ˢ univ)
        (Oracle.displacedAnchorQuery a
          (canonicalCoarsePicard prior D.common.two_le_J s h (k.val + 1) u ∘ zOf) Δ) ≤
      ENNReal.ofReal (Real.exp (1 + 624 * interpolationRemainderConstant 2 * (c.C0 + 1) ^ 4) *
          Real.exp (1 + cc / (2 * L))) •
        Channel.outputLaw prior (u - Real.log (Oracle.queryScale a)) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  obtain ⟨-, -, hK⟩ := rhoJ_comparison_domination_schedule_of_goodG D Cstar cρ prior hprior s h hD hcal
    hC hlo hhi m hm S hS κ hκ hSg μ hμ
  exact dirDom_anchor_domination μH prior u a L cc _ ha hL hcc (Real.exp_pos _).le zOf hz μ hμH hS hRm hR
    (measurable_canonicalCoarsePicard prior D.common.two_le_J s h hp (k.val + 1) u) (hK k hk u hu) Δ hΔ hsmall

variable (traceBudget : ℝ) (hT0 : 0 ≤ traceBudget)

include hprior hD hcal hC hlo hhi hm hS hκ hSg hμ hμH hz hRm hR ha hL hcc hT0 in
/-- **Evaluation at `x^{est}` for the Euler look-ahead point.** -/
theorem dirDom_euler_estimate_domination_schedule
    (Δ β : H → EuclideanSpace ℝ (Fin data.d)) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hsmall : ∀ x ∈ R, ‖Oracle.estimateHistoryShift prior (s + 3 * h) a (eulerMap prior s (3 * h) ∘ zOf)
      Δ β x‖ ^ 2 ≤ cc / L)
    (htrace : ∀ x ∈ R, a * Matrix.trace (channelCovarianceMatrix prior (s + 3 * h)
      (eulerMap prior s (3 * h) (zOf x))) ≤ traceBudget) :
    Oracle.restrictedQueryLaw (μH.prod (stdGaussian (EuclideanSpace ℝ (Fin data.d))))
        (Oracle.estimateQueryRetention prior (s + 3 * h) a (eulerMap prior s (3 * h) ∘ zOf) Δ β ∩
          R ×ˢ univ)
        (Oracle.displacedEstimateQuery a (eulerMap prior s (3 * h) ∘ zOf) Δ β) ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (1 + cc / (2 * L) + traceBudget / 2)) •
        Channel.outputLaw prior (s + 3 * h + Real.log (Oracle.queryScale a)) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  obtain ⟨hE, -, -⟩ := rhoJ_comparison_domination_schedule_of_goodG D Cstar cρ prior hprior s h hD hcal
    hC hlo hhi m hm S hS κ hκ hSg μ hμ
  exact dirDom_estimate_domination μH prior (s + 3 * h) a L cc (Real.exp 1) traceBudget ha hL hcc
    (Real.exp_pos 1).le hT0 zOf hz μ hμH hS hRm hR (Posterior.measurable_eulerMap prior hp s (3 * h)) hE
    Δ β hΔ hβ hsmall htrace

include hprior hD hcal hC hlo hhi hm hS hκ hSg hμ hμH hz hRm hR ha hL hcc hT0 in
/-- **Evaluation at `x^{est}` for an auxiliary point of row `k ≤ m`.** -/
theorem dirDom_aux_estimate_domination_schedule (k : Fin D.common.J) (hk : k.val ≤ m)
    (p : HullIndex D.common.J)
    (Δ β : H → EuclideanSpace ℝ (Fin data.d)) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hsmall : ∀ x ∈ R, ‖Oracle.estimateHistoryShift prior (s + 3 * h) a
      ((fun x => coarsePotentialPoint cρ D.common.two_le_J prior s h Cstar x (k, p)) ∘ zOf) Δ β x‖ ^ 2 ≤
        cc / L)
    (htrace : ∀ x ∈ R, a * Matrix.trace (channelCovarianceMatrix prior (s + 3 * h)
      (coarsePotentialPoint cρ D.common.two_le_J prior s h Cstar (zOf x) (k, p))) ≤ traceBudget) :
    Oracle.restrictedQueryLaw (μH.prod (stdGaussian (EuclideanSpace ℝ (Fin data.d))))
        (Oracle.estimateQueryRetention prior (s + 3 * h) a
          ((fun x => coarsePotentialPoint cρ D.common.two_le_J prior s h Cstar x (k, p)) ∘ zOf) Δ β ∩
          R ×ˢ univ)
        (Oracle.displacedEstimateQuery a
          ((fun x => coarsePotentialPoint cρ D.common.two_le_J prior s h Cstar x (k, p)) ∘ zOf) Δ β) ≤
      ENNReal.ofReal (Real.exp (3 / 2) * Real.exp (1 + cc / (2 * L) + traceBudget / 2)) •
        Channel.outputLaw prior (s + 3 * h + Real.log (Oracle.queryScale a)) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  obtain ⟨-, hA, -⟩ := rhoJ_comparison_domination_schedule_of_goodG D Cstar cρ prior hprior s h hD hcal
    hC hlo hhi m hm S hS κ hκ hSg μ hμ
  have h1 := hA k hk p 1 ⟨zero_le_one, le_rfl⟩
  have e : coarseAuxiliarySegment cρ prior D.common.two_le_J s h Cstar (k, p) 1 =
      fun x => coarsePotentialPoint cρ D.common.two_le_J prior s h Cstar x (k, p) := by
    funext x; exact coarseAuxiliarySegment_one cρ prior _ s h Cstar (k, p) x
  rw [e] at h1
  have hT : Measurable (fun x => coarsePotentialPoint cρ D.common.two_le_J prior s h Cstar x (k, p)) := by
    rw [← e]; exact measurable_coarseAuxiliarySegment cρ prior hp D.common.two_le_J s h Cstar (k, p) 1
  exact dirDom_estimate_domination μH prior (s + 3 * h) a L cc (Real.exp (3 / 2)) traceBudget ha hL hcc
    (Real.exp_pos _).le hT0 zOf hz μ hμH hS hRm hR hT h1 Δ β hΔ hβ hsmall htrace

include hprior hD hcal hC hlo hhi hm hS hκ hSg hμ hμH hz hRm hR ha hL hcc hT0 in
/-- **Evaluation at `x^{est}` for a node of the next round.** -/
theorem dirDom_node_estimate_domination_schedule (k : Fin D.common.J) (hk : k.val ≤ m)
    (u : ℝ) (hu : u ∈ Icc s (s + h))
    (Δ β : H → EuclideanSpace ℝ (Fin data.d)) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hsmall : ∀ x ∈ R, ‖Oracle.estimateHistoryShift prior u a
      (canonicalCoarsePicard prior D.common.two_le_J s h (k.val + 1) u ∘ zOf) Δ β x‖ ^ 2 ≤ cc / L)
    (htrace : ∀ x ∈ R, a * Matrix.trace (channelCovarianceMatrix prior u
      (canonicalCoarsePicard prior D.common.two_le_J s h (k.val + 1) u (zOf x))) ≤ traceBudget) :
    Oracle.restrictedQueryLaw (μH.prod (stdGaussian (EuclideanSpace ℝ (Fin data.d))))
        (Oracle.estimateQueryRetention prior u a
          (canonicalCoarsePicard prior D.common.two_le_J s h (k.val + 1) u ∘ zOf) Δ β ∩ R ×ˢ univ)
        (Oracle.displacedEstimateQuery a
          (canonicalCoarsePicard prior D.common.two_le_J s h (k.val + 1) u ∘ zOf) Δ β) ≤
      ENNReal.ofReal (Real.exp (1 + 624 * interpolationRemainderConstant 2 * (c.C0 + 1) ^ 4) *
          Real.exp (1 + cc / (2 * L) + traceBudget / 2)) •
        Channel.outputLaw prior (u + Real.log (Oracle.queryScale a)) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  obtain ⟨-, -, hK⟩ := rhoJ_comparison_domination_schedule_of_goodG D Cstar cρ prior hprior s h hD hcal
    hC hlo hhi m hm S hS κ hκ hSg μ hμ
  exact dirDom_estimate_domination μH prior u a L cc _ traceBudget ha hL hcc (Real.exp_pos _).le hT0 zOf hz μ
    hμH hS hRm hR (measurable_canonicalCoarsePicard prior D.common.two_le_J s h hp (k.val + 1) u)
    (hK k hk u hu) Δ β hΔ hβ hsmall htrace

end Stage

end SqrtDiffusion.Algorithm.DirectApprox
