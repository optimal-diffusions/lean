import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartCoefficientStability

/-! Actual auxiliary segments are injective on the original retained good-history image.
The argument derives a perturbation secant only under a collision; no all-pairs
Lipschitz premise, convex retained domain, or intermediate good history is used. -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : Bool → H) (m : ℕ)
variable (hg : ∀ i, CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z (w i)) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior (w i)))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w false))=
  coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w true)))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision



/-- The actual collided auxiliary perturbations use their original coefficient scale exactly once. -/
theorem coarseAuxiliary_collision_perturbation_half (hp : MemLp id 2 prior) :
    ‖coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z (w true))-
      coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z (w false))‖ ≤
      (1/2:ℝ)*‖z (w true)-z (w false)‖ := by
  have hcoef := coarseTwoStart_coefficient_stable prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp k0.val hk0 a.1.1 a.1.2
  simp only [coarsePriorCoefficient] at hcoef
  rw [coarsePicardCoefficient_eq_potential prior hJ s h (z (w true)) k0,
    coarsePicardCoefficient_eq_potential prior hJ s h (z (w false)) k0] at hcoef
  have hscale : ‖hullAuxSign a.2*(Cstar*h*(J:ℝ)^2*(26/25:ℝ)^a.1.2.val)‖=
      Cstar*h*(J:ℝ)^2*(26/25:ℝ)^a.1.2.val := by
    cases a.2 <;> simp [hullAuxSign,Real.norm_eq_abs,
      abs_of_nonneg p.auxiliary_nonneg,abs_of_pos p.step_pos]
  rw [coarseAuxPerturbation_eq_coefficient,coarseAuxPerturbation_eq_coefficient,
    ←smul_sub,norm_smul,hscale]
  calc
    _ = (Cstar*h*(J:ℝ)^2)*((26/25:ℝ)^a.1.2.val *
        ‖coarseCoefficient hJ (coarsePotentialValues hJ prior s h (z (w true)) k0) a.1.1 a.1.2-
          coarseCoefficient hJ (coarsePotentialValues hJ prior s h (z (w false)) k0) a.1.1 a.1.2‖) := by ring
    _ ≤ (Cstar*h*(J:ℝ)^2)*(331776*L*‖z (w true)-z (w false)‖) :=
      mul_le_mul_of_nonneg_left hcoef (by have := p.auxiliary_nonneg; have := p.step_pos; positivity)
    _ = (331776*Cstar*h*(J:ℝ)^2*L)*‖z (w true)-z (w false)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right p.coefficient_auxiliary_margin (norm_nonneg _)

/-- Two original good histories with a colliding auxiliary segment have the same start.
This does not assert equality of their histories or seeds. -/
theorem coarseAuxiliary_start_eq_of_collision (hp : MemLp id 2 prior) : z (w false)=z (w true) := by
  have haux := coarseAuxiliary_collision_perturbation_half prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp
  have he : eulerMap prior s (3*h) (z (w true))-eulerMap prior s (3*h) (z (w false))=
      θ • coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z (w false))-
      θ • coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z (w true)) := by
    unfold coarseAuxiliarySegment at hcollision
    apply sub_eq_zero.mp
    calc _ = (eulerMap prior s (3*h) (z (w true))+θ • coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z (w true)))-
        (eulerMap prior s (3*h) (z (w false))+θ • coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z (w false))) := by abel
         _ = 0 := sub_eq_zero.mpr hcollision.symm
  have hx := norm_sub_le_norm_eulerMap_sub prior hp s (3*h) (by linarith [p.step_pos])
    (z (w true)) (z (w false))
  rw [he,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1,norm_sub_rev] at hx
  have hb : θ*‖coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z (w true))-
      coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z (w false))‖ ≤
      (1/2:ℝ)*‖z (w true)-z (w false)‖ :=
    (mul_le_mul_of_nonneg_left haux hθ.1).trans
      (by nlinarith [norm_nonneg (z (w true)-z (w false)),hθ.2])
  have hx' : ‖z (w true)-z (w false)‖ ≤ θ*‖coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z (w true))-
      coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z (w false))‖ := by
    simpa only [norm_sub_rev] using hx
  have hz : ‖z (w true)-z (w false)‖=0 := by linarith [norm_nonneg (z (w true)-z (w false))]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

omit hg hk0 hθ hcollision in
/-- Every actual auxiliary segment is injective on the literal image of earlier-good histories. -/
theorem coarseAuxiliarySegment_injOn_goodPrefix (hp : MemLp id 2 prior)
    (k : Fin J) (hk : k.val≤m) (a0 : HullIndex J) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    Set.InjOn (coarseAuxiliarySegment prior hJ s h Cstar (k,a0) t)
      (z '' {v | CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z v) m
        (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior v)}) := by
  rintro x ⟨v0,hg0,rfl⟩ y ⟨v1,hg1,rfl⟩ hxy
  let w : Bool → H := fun i => if i then v1 else v0
  have hg' : ∀ i, CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z (w i)) m
      (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior (w i)) := by
    intro i; cases i
    · exact hg0
    · exact hg1
  exact coarseAuxiliary_start_eq_of_collision prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg' p h3 hC heps hepsL hm k hk a0 t ht hxy hp

omit hg hk0 hθ hcollision in
/-- Theta one is the actual old-row auxiliary-point map, on the same retained domain. -/
theorem coarsePotentialPoint_injOn_goodPrefix (hp : MemLp id 2 prior)
    (k : Fin J) (hk : k.val≤m) (a0 : HullIndex J) :
    Set.InjOn (fun x => coarsePotentialPoint hJ prior s h Cstar x (k,a0))
      (z '' {v | CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z v) m
        (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior v)}) := by
  have hi := coarseAuxiliarySegment_injOn_goodPrefix prior hJ s h Cstar eps L b d1 z g0 g1 gs m
    p h3 hC heps hepsL hm hp k hk a0 1 (by norm_num)
  intro x hx y hy he
  apply hi hx hy
  simpa only [coarseAuxiliarySegment_one] using he

end SqrtDiffusion.Algorithm.Execution
