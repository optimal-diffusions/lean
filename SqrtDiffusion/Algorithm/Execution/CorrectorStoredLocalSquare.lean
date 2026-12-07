import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedGuideEquation

/-! Actual finite-array selected forcing has genuine local square integrability,
including degenerate panels and arbitrary continuous clocks. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory Set Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private def HasContinuousMajorant {F : Type*} [NormedAddCommGroup F] (f : ℝ → F) : Prop :=
  ∃ B : ℝ → ℝ, Continuous B ∧ (∀ t, 0 ≤ B t) ∧ ∀ t, ‖f t‖ ≤ B t

private theorem majorant_continuous {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} (hf : Continuous f) : HasContinuousMajorant f :=
  ⟨fun t => ‖f t‖, hf.norm, fun _ => norm_nonneg _, fun _ => le_rfl⟩

private theorem majorant_add {F : Type*} [NormedAddCommGroup F] {f g : ℝ → F}
    (hf : HasContinuousMajorant f) (hg : HasContinuousMajorant g) :
    HasContinuousMajorant (fun t => f t + g t) := by
  obtain ⟨B,hB,hB0,hfB⟩ := hf
  obtain ⟨C,hC,hC0,hgC⟩ := hg
  exact ⟨fun t => B t+C t,hB.add hC,fun t => add_nonneg (hB0 t) (hC0 t),
    fun t => (norm_add_le _ _).trans (add_le_add (hfB t) (hgC t))⟩

private theorem majorant_ite {F : Type*} [NormedAddCommGroup F] {f g : ℝ → F}
    {p : ℝ → Prop} [DecidablePred p]
    (hf : HasContinuousMajorant f) (hg : HasContinuousMajorant g) :
    HasContinuousMajorant (fun t => if p t then f t else g t) := by
  obtain ⟨B,hB,hB0,hfB⟩ := hf
  obtain ⟨C,hC,hC0,hgC⟩ := hg
  refine ⟨fun t => B t+C t,hB.add hC,fun t => add_nonneg (hB0 t) (hC0 t),?_⟩
  intro t
  dsimp only
  split_ifs
  · exact (hfB t).trans (le_add_of_nonneg_right (hC0 t))
  · exact (hgC t).trans (le_add_of_nonneg_left (hB0 t))

private theorem majorant_sum {F I : Type*} [NormedAddCommGroup F]
    (s : Finset I) (f : I → ℝ → F) (hf : ∀ i ∈ s, HasContinuousMajorant (f i)) :
    HasContinuousMajorant (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (majorant_continuous (F := F) (f := fun _ => 0) continuous_const)
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self _ _)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using majorant_add h1 h2

variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ)

/-- An actual continuous nonnegative majorant is constructed from the finitely many
literal polynomial branches; no panel or clock nondegeneracy is required. -/
theorem exists_continuous_majorant_correctorStoredDerivative_comp (m : E)
    (stored : CorrectorStored J ι) {q : ℝ → ℝ} (hq : Continuous q) :
    ∃ B : ℝ → ℝ, Continuous B ∧ (∀ t, 0 ≤ B t) ∧
      ∀ t, ‖correctorStoredDerivative hJ s h m stored (q t)‖ ≤ B t := by
  have he : HasContinuousMajorant (fun t => Real.exp (q t-s) • m) :=
    majorant_continuous ((Real.continuous_exp.comp (hq.sub continuous_const)).smul continuous_const)
  have hp (a b : ℝ) (v : Fin J → E) :
      HasContinuousMajorant (fun t => lobattoInterpolate hJ a b v (q t)) :=
    majorant_continuous ((continuous_lobattoInterpolate hJ a b v).comp hq)
  change HasContinuousMajorant _
  rcases stored with stored | stored
  · cases stored with
    | none => simpa [correctorStoredDerivative, fineStoredDerivative] using he
    | some v => exact majorant_add he (hp s (s+h) v)
  · cases stored with
    | none => simpa [correctorStoredDerivative, coarseStoredDerivative] using he
    | some values =>
      apply majorant_add he
      change HasContinuousMajorant (fun t => coarseSelectedCorrection hJ s h values (q t))
      unfold coarseSelectedCorrection
      apply majorant_ite (hp _ _ _)
      apply majorant_sum
      intro i _
      exact majorant_ite (hp _ _ _) (majorant_continuous continuous_const)

private theorem locallyIntegrable_norm_sq_of_majorant {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] {f : ℝ → F}
    (hm : Measurable f) (hb : HasContinuousMajorant f) :
    LocallyIntegrable (fun t => ‖f t‖^2) volume := by
  obtain ⟨B,hB,hB0,hfB⟩ := hb
  apply (hB.pow 2).locallyIntegrable.mono (hm.norm.pow_const 2).aestronglyMeasurable
  filter_upwards with t
  change ‖‖f t‖^2‖ ≤ ‖B t^2‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖f t‖)),
    abs_of_nonneg (sq_nonneg (B t))]
  nlinarith [hfB t, norm_nonneg (f t), hB0 t]

/-- Genuine square integrability on compact time intervals, not an L1-to-L2 inference. -/
theorem locallyIntegrable_correctorStoredDerivative_norm_sq_comp (m : E)
    (stored : CorrectorStored J ι) {q : ℝ → ℝ} (hq : Continuous q) :
    LocallyIntegrable (fun t => ‖correctorStoredDerivative hJ s h m stored (q t)‖^2) volume := by
  apply locallyIntegrable_norm_sq_of_majorant
  · exact measurable_correctorStoredDerivative_joint hJ s h measurable_const measurable_const hq.measurable
  · exact exists_continuous_majorant_correctorStoredDerivative_comp hJ s h m stored hq

/-- Literal retarded forcing retains local L2 under every continuous clock,
including constant clocks and all real strengths. -/
theorem locallyIntegrable_retardedMean_norm_sq_comp (eta : ℝ) (m : E)
    (stored : CorrectorStored J ι) {q : ℝ → ℝ} (hq : Continuous q) :
    LocallyIntegrable (fun t => ‖retardedMean hJ s h eta m stored (q t)‖^2) volume := by
  apply locallyIntegrable_norm_sq_of_majorant
  · exact measurable_retardedMean hJ s h eta measurable_const measurable_const hq.measurable
  · obtain ⟨B,hB,hB0,hbound⟩ := exists_continuous_majorant_correctorStoredDerivative_comp
      hJ s h m stored (hq.const_mul (1-eta) |>.const_add s)
    refine ⟨fun t => Real.exp (eta*q t)*B t,
      (Real.continuous_exp.comp (continuous_const.mul hq)).mul hB,
      fun t => mul_nonneg (Real.exp_pos _).le (hB0 t), ?_⟩
    intro t
    simp only [retardedMean, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hbound t) (Real.exp_pos _).le

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
