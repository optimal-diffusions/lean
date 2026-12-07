import SqrtDiffusion.November.CorrectedDriverFrozenCovector

set_option warningAsError true
set_option maxHeartbeats 900000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology unitInterval InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Integration by parts pairs the backwards variation with a single
forward forced adjoint. The rough physical forcing drops out of both ODEs. -/
theorem prefix_adjoint_pairing (g w v : ℝ → E) (A : ℝ → E →L[ℝ] E) {T : ℝ} (hT : 0≤T)
    (cg : ContinuousOn g (Icc 0 T)) (init : w 0=0)
    (dw : ∀ u∈Icc 0 T, HasDerivWithinAt w (g u+A u (w u)) (Icc 0 T) u)
    (dv : ∀ r∈Icc 0 1, HasDerivWithinAt v (T • A (T-T*r) (v r)) (Icc 0 1) r)
    (symm : ∀ u∈Icc 0 T, ∀ x y, ⟪x,A u y⟫_ℝ=⟪A u x,y⟫_ℝ) :
    ⟪w T,v 0⟫_ℝ=T*∫ r in (0:ℝ)..1,⟪g (T-T*r),v r⟫_ℝ := by
  let s := fun r : ℝ => T-T*r
  have maps : MapsTo s (Icc 0 1) (Icc 0 T) := by
    intro r hr
    constructor <;> dsimp only [s] <;> nlinarith [mul_nonneg hT hr.1,mul_nonneg hT (sub_nonneg.mpr hr.2)]
  have ds (r : ℝ) : HasDerivAt s (-T) r := by
    simpa [s,Pi.sub_def] using (hasDerivAt_const r T).sub ((hasDerivAt_id r).const_mul T)
  let F := fun r => ⟪w (s r),v r⟫_ℝ
  let d := fun r => ⟪g (s r),v r⟫_ℝ
  have df (r : ℝ) (hr : r∈Icc 0 1) : HasDerivWithinAt F ((-T)*d r) (Icc 0 1) r := by
    have ws := (dw (s r) (maps hr)).scomp r (ds r).hasDerivWithinAt maps
    have vv := dv r hr
    change HasDerivWithinAt v (T • A (s r) (v r)) _ r at vv
    apply (ws.inner ℝ vv).congr_deriv
    dsimp only [Function.comp_apply,d]
    rw [real_inner_smul_right,real_inner_smul_left,inner_add_left,symm (s r) (maps hr)]
    ring
  have cv : ContinuousOn v (Icc 0 1) := fun r hr => (dv r hr).continuousWithinAt
  have cs : ContinuousOn s (Icc 0 1) := (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have cd : ContinuousOn d (Icc 0 1) := (cg.comp cs maps).inner cv
  have integ : IntervalIntegrable (fun r => (-T)*d r) volume 0 1 :=
    ((continuousOn_const.mul cd).intervalIntegrable_of_Icc zero_le_one)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    (show ContinuousOn F (Icc 0 1) from fun r hr => (df r hr).continuousWithinAt)
    (fun r h => (hasDerivWithinAt_Ici_of_Icc ⟨h.1.le,h.2⟩ (df r ⟨h.1.le,h.2.le⟩)).mono Ioi_subset_Ici_self) integ
  rw [intervalIntegral.integral_const_mul] at ftc
  simp [F,s,init] at ftc
  exact ftc.symm

/-- Existence of the moving covector with continuous coefficients. The
inhomogeneous source enters through its primitive; only a homogeneous
linear flow plus an explicitly shifted source is needed. -/
theorem prefix_forced_equation (g : ℝ→E) (A : ℝ→E→L[ℝ]E) {T : ℝ} (hT : 0≤T)
    (cg : Continuous g) (ca : Continuous A) :
    ∃ w : ℝ→E, Continuous w ∧ w 0=0 ∧
      ∀ t∈Icc 0 T, HasDerivWithinAt w (g t+A t (w t)) (Icc 0 T) t := by
  let f := fun t x => g t+A t x
  have cf : Continuous f.uncurry := (cg.comp continuous_fst).add ((ca.comp continuous_fst).clm_apply continuous_snd)
  obtain ⟨B,bnd⟩ := isCompact_Icc.bddAbove_image (ca.norm.continuousOn (s:=Icc 0 T))
  obtain ⟨M,mb⟩ := isCompact_Icc.bddAbove_image (cg.norm.continuousOn (s:=Icc 0 T))
  let K := max B 0
  have kp : 0≤K := le_max_right _ _
  have cb (t : ℝ) (ht : t∈Icc 0 T) : ‖A t‖≤K := (bnd ⟨t,ht,rfl⟩).trans (le_max_left _ _)
  have hf : PersistenceField f T := by
    refine ⟨cf,fun R => ⟨⟨K,kp⟩,?_⟩,⟨max M 0,K,le_max_right _ _,kp,?_⟩⟩
    · intro t ht
      apply lipschitzOnWith_iff_norm_sub_le.mpr
      intro x _ y _
      change ‖g t+A t x-(g t+A t y)‖≤K*‖x-y‖
      rw [add_sub_add_left_eq_sub,←map_sub]
      exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (cb t ht) (norm_nonneg _))
    · intro t ht x
      exact (norm_add_le ..).trans (add_le_add ((mb ⟨t,ht,rfl⟩).trans (le_max_left _ _))
        (((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (cb t ht) (norm_nonneg _))))
  let W := persistenceSolve hT hf 0
  let w := forcingExtension hT W
  have eq (t : ℝ) (ht : t∈Icc 0 T) : w t=∫ u in (0:ℝ)..t,f u (w u) := by
    have id := persistenceSolve_equation hT hf 0 ⟨t,ht⟩
    change (forcingExtension hT W) t=_
    rw [forcingExtension_of_mem _ _ ht]
    simpa only [ContinuousMap.zero_apply,zero_add] using id
  have c : Continuous (fun t : ℝ => f t (w t)) := cf.comp (continuous_id.prodMk w.continuous)
  refine ⟨w,w.continuous,by simpa using eq 0 (left_mem_Icc.mpr hT),?_⟩
  intro t ht
  have d : HasDerivAt (fun v => ∫ u in (0:ℝ)..v,f u (w u)) (f t (w t)) t :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (μ:=volume) 0 t) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  exact d.hasDerivWithinAt.congr_of_mem eq ht

end SqrtDiffusion.November.CorrectedDriver
