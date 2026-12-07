import SqrtDiffusion.November.PersistenceFlowVolume

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A continuous linear system on a compact interval has a solution for every
Euclidean initial condition. The coordinate truncation used in the construction
is inactive along the entire solution by Gronwall. -/
private theorem linear_euclidean (A : ℝ → E →L[ℝ] E) {H : ℝ} (hh : 0≤H)
    (ca : ContinuousOn A (Icc 0 H)) (x : E) :
    ∃ y : ℝ → E, y 0=x ∧ ∀ t∈Icc 0 H, HasDerivWithinAt y (A t (y t)) (Icc 0 H) t := by
  obtain ⟨K₀,hK⟩ := isCompact_Icc.bddAbove_image ca.norm
  let K : ℝ≥0 := ⟨max K₀ 0,le_max_right _ _⟩
  have bd (t) (ht : t∈Icc 0 H) : ‖A t‖ ≤ (K:ℝ) :=
    (hK ⟨t,ht,rfl⟩).trans (le_max_left _ _)
  let R := ‖x‖ * exp ((K:ℝ)*H)
  have hr : 0≤R := mul_nonneg (norm_nonneg _) (exp_pos _).le
  let B : ℝ≥0 := ⟨(K:ℝ)*(sqrt (Fintype.card ι)*R),mul_nonneg K.2 (mul_nonneg (sqrt_nonneg _) hr)⟩
  let f := fun t (v : E) => A t (coordinateClamp R v)
  obtain ⟨y,init,cont,der⟩ := exists_bounded_interval_ode f hh x B K
    (fun t ht => by
      have l := (A t).lipschitzWith.comp (coordinateClamp_lipschitz R)
      exact l.weaken (by simpa using (show ‖A t‖₊ ≤ K from bd t ht)))
    (fun v => ca.clm_apply continuousOn_const)
    (fun t ht v => ((A t).le_opNorm _).trans
      (mul_le_mul (bd _ ht) (coordinateClamp_norm_bound hr v) (norm_nonneg _) K.2))
  have est := interval_ode_norm_le cont der (δ:=‖x‖) (ε:=0) (by rw [init])
    (fun t ht => by
      rw [add_zero]
      exact ((A t).le_opNorm _).trans (mul_le_mul (bd t ht)
        (coordinateClamp_norm_le hr _) (norm_nonneg _) K.2))
  refine ⟨y,init,fun t ht => ?_⟩
  have h := est t ht
  rw [gronwallBound_ε0,sub_zero] at h
  have inside : ‖y t‖≤R := h.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.2)) (norm_nonneg _))
  simpa only [f,coordinateClamp_eq_self _ inside] using der t ht

/-- A fundamental operator exists along every continuous finite-dimensional
coefficient on the full interval, without an invertibility hypothesis. -/
theorem persistence_linear_variation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (A : ℝ → F →L[ℝ] F) {H : ℝ} (hh : 0≤H)
    (ca : ContinuousOn A (Icc 0 H)) (x : F) :
    ∃ y : ℝ → F, y 0=x ∧ ∀ t∈Icc 0 H, HasDerivWithinAt y (A t (y t)) (Icc 0 H) t := by
  let G := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  let e : F ≃L[ℝ] G := ContinuousLinearEquiv.ofFinrankEq (by simp [G])
  let B := fun t => e.toContinuousLinearMap.comp ((A t).comp e.symm.toContinuousLinearMap)
  have cb : ContinuousOn B (Icc 0 H) := continuousOn_const.clm_comp (ca.clm_comp continuousOn_const)
  obtain ⟨y,init,der⟩ := linear_euclidean B hh cb (e x)
  refine ⟨fun t => e.symm (y t), by simp [init],fun t ht => ?_⟩
  simpa only [B,Function.comp_def,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using
    e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (der t ht)

end SqrtDiffusion.November
