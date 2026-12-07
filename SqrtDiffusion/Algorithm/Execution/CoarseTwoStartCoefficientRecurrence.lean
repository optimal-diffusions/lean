import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartCoefficientGeometry

/-! Actual centered-field differences yield a finite weighted DCT-I coefficient recurrence.
The successor is a mathematical coefficient row, not an additional executed row. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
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
variable (n : ℕ) (hn : n≤m) (q : Fin J)
include hg p h3 hC heps hepsL hm hk0 hθ hcollision hn

/-- The centered-field correction includes the separately proved genuine starting-mean secant. -/
theorem coarseTwoStart_centered_field_difference (hp : MemLp id 2 prior) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    ‖coarseHullField prior J s h Cstar (z (w true))
        (coarsePriorCoefficient prior hJ s h (z (w true)) n) q u-
      coarseHullField prior J s h Cstar (z (w false))
        (coarsePriorCoefficient prior hJ s h (z (w false)) n) q u‖ ≤
      768*L*((6+9216*h*L)*‖z (w true)-z (w false)‖+
        4*h*coarseCoefficientGap (coarsePriorCoefficient prior hJ s h (z (w false)) n)
          (coarsePriorCoefficient prior hJ s h (z (w true)) n)) := by
  have hh := p.step_pos
  have hL := p.tolerance_pos
  have hs := coarseTwoStart_separate_continuation_secant prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q u hu hp
  have hstart := coarseTwoStart_starting_mean_secant prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q hp
  have hpoint := coarsePicardComplexPoint_difference_le prior hJ s p.step_pos h3
    (z (w false)) (z (w true)) n q hu
  have hv := coarseHull_scale_le_two J s h q p.step_pos h3 hu
  have hv2 : ‖Complex.exp (u-(s:ℂ))‖^2 ≤ 4 := by nlinarith [norm_nonneg (Complex.exp (u-(s:ℂ)))]
  have hgap := coarseCoefficientGap_nonneg (coarsePriorCoefficient prior hJ s h (z (w false)) n)
    (coarsePriorCoefficient prior hJ s h (z (w true)) n)
  have he : coarseHullField prior J s h Cstar (z (w true))
        (coarsePriorCoefficient prior hJ s h (z (w true)) n) q u-
      coarseHullField prior J s h Cstar (z (w false))
        (coarsePriorCoefficient prior hJ s h (z (w false)) n) q u =
      (coarseHullMean prior J s h Cstar (z (w true))
        (coarsePriorCoefficient prior hJ s h (z (w true)) n) q u-
      coarseHullMean prior J s h Cstar (z (w false))
        (coarsePriorCoefficient prior hJ s h (z (w false)) n) q u)-
      Complex.exp (u-(s:ℂ)) • realEuclideanComplexification
        (Channel.posteriorMean prior s (z (w true))-Channel.posteriorMean prior s (z (w false))) := by
    simp only [coarseHullField,coarseHullMean,map_sub]
    module
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,realEuclideanComplexification.norm_map]
  have hpoint' := hpoint.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hstart (by positivity : 0≤3*h))) le_rfl)
  calc
    _ ≤ 768*L*‖Complex.exp (u-(s:ℂ))‖^2 *
        ‖coarsePicardComplexPoint prior hJ s h (z (w true)) n q u-
          coarsePicardComplexPoint prior hJ s h (z (w false)) n q u‖+
        ‖Complex.exp (u-(s:ℂ))‖*(768*L*‖z (w true)-z (w false)‖) :=
      add_le_add hs (mul_le_mul_of_nonneg_left hstart (norm_nonneg _))
    _ ≤ 768*L*4*(‖z (w true)-z (w false)‖+3*h*(768*L*‖z (w true)-z (w false)‖)+
        h*coarseCoefficientGap (coarsePriorCoefficient prior hJ s h (z (w false)) n)
          (coarsePriorCoefficient prior hJ s h (z (w true)) n))+
        2*(768*L*‖z (w true)-z (w false)‖) := by
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hv2 (by positivity)) hpoint'
          (norm_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by ring

/-- The actual difference is analytic on a common open neighborhood of the original ellipse. -/
theorem coarseTwoStart_centered_field_difference_analytic (hp : MemLp id 2 prior) :
    AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)
      (768*L*((6+9216*h*L)*‖z (w true)-z (w false)‖+
        4*h*coarseCoefficientGap (coarsePriorCoefficient prior hJ s h (z (w false)) n)
          (coarsePriorCoefficient prior hJ s h (z (w true)) n)))
      (fun u => coarseHullField prior J s h Cstar (z (w true))
        (coarsePriorCoefficient prior hJ s h (z (w true)) n) q u-
      coarseHullField prior J s h Cstar (z (w false))
        (coarsePriorCoefficient prior hJ s h (z (w false)) n) q u) := by
  obtain ⟨U0,hU0,hd0,hsub0,_⟩ := coarseTrajectory_prefix_analytic prior hJ s h Cstar eps L b d1 z g0 g1 gs
    (w false) m (hg false) p h3 hC heps hepsL hm n hn q
  obtain ⟨U1,hU1,hd1,hsub1,_⟩ := coarseTrajectory_prefix_analytic prior hJ s h Cstar eps L b d1 z g0 g1 gs
    (w true) m (hg true) p h3 hC heps hepsL hm n hn q
  apply AnalyticOnBernsteinEllipse.of_filled_bound (by norm_num : (1:ℝ)≤26/25)
    (hU1.inter hU0) ((hd1.mono inter_subset_left).sub (hd0.mono inter_subset_right))
    (fun u hu => ⟨hsub1 hu,hsub0 hu⟩)
  intro u hu
  rw [joukowskiFilledEllipse_eq_panelEllipse] at hu
  exact coarseTwoStart_centered_field_difference prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q hp hu


/-- Every actual successor DCT-I mode satisfies the source-weighted difference recurrence.
At n=m=J this is only the mathematical coefficient array, not an executed extra row. -/
theorem coarseTwoStart_coefficient_difference (hp : MemLp id 2 prior) (r : Fin J) :
    (26/25:ℝ)^r.val *
      ‖coarsePriorCoefficient prior hJ s h (z (w true)) (n+1) q r-
        coarsePriorCoefficient prior hJ s h (z (w false)) (n+1) q r‖ ≤
      54*(768*L*((6+9216*h*L)*‖z (w true)-z (w false)‖+
        4*h*coarseCoefficientGap (coarsePriorCoefficient prior hJ s h (z (w false)) n)
          (coarsePriorCoefficient prior hJ s h (z (w true)) n))) := by
  obtain ⟨N,rfl⟩ : ∃ N, J=N+1 := ⟨J-1,by omega⟩
  have hN : 0<N := by omega
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N+1) s p.step_pos q)
  let d (i : Bool) := coarsePriorCoefficient prior hJ s h (z (w i)) n
  let f (i : Bool) := coarseHullField prior (N+1) s h Cstar (z (w i)) (d i) q
  let v (i : Bool) := directCoarseSamples hJ s h (Channel.posteriorMean prior s (z (w i)))
    (Channel.posteriorMean prior) (coarseHullCurve prior (N+1) s h (z (w i)) (d i) q)
  have hd (i : Bool) : lobattoNodalData hN (directCoarseEndpoint (N+1) s h q.castSucc)
      (directCoarseEndpoint (N+1) s h q.succ) (f i) =
      fun j => realEuclideanComplexification (v i q j) := by
    funext j
    unfold lobattoNodalData f v directCoarseSamples
    apply coarseHullField_real prior (N+1) s h (z (w i)) (d i) q Cstar (by omega)
      p.step_pos (by linarith)
    apply hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
      (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q
    exact ofReal_mem_panelEllipse hab (by norm_num) (lobattoNode_mem hJ _ _ hab.le j)
  have hdiff : lobattoNodalData hN (directCoarseEndpoint (N+1) s h q.castSucc)
      (directCoarseEndpoint (N+1) s h q.succ) (fun u => f true u-f false u) =
      fun j => realEuclideanComplexification (v true q j-v false q j) := by
    funext j
    have h1 := congrFun (hd true) j
    have h0 := congrFun (hd false) j
    simpa only [lobattoNodalData,map_sub] using congrArg₂ (fun a b => a-b) h1 h0
  have hf := coarseTwoStart_centered_field_difference_analytic prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q hp
  have hb := rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic_ge hN hab
    (by norm_num : (1.04:ℝ)≤26/25) hf r
  change (26/25:ℝ)^r.val * ‖lobattoChebyshevCoefficient N
    (lobattoNodalData hN _ _ (fun u => f true u-f false u)) r‖ ≤ _ at hb
  rw [hdiff] at hb
  have hmap := map_lobattoChebyshevCoefficient realEuclideanComplexification.toLinearMap
    (fun j => v true q j-v false q j) r
  simp only [LinearIsometry.coe_toLinearMap] at hmap
  rw [←hmap,realEuclideanComplexification.norm_map] at hb
  have hsub : lobattoChebyshevCoefficient N (fun j => v true q j-v false q j) r =
      lobattoChebyshevCoefficient N (v true q) r-lobattoChebyshevCoefficient N (v false q) r := by
    simp only [lobattoChebyshevCoefficient,smul_sub,Finset.sum_sub_distrib]
  rw [hsub] at hb
  change (26/25:ℝ)^r.val * ‖coarsePicardCoefficient prior hJ s h (z (w true)) n q r-
    coarsePicardCoefficient prior hJ s h (z (w false)) n q r‖ ≤ _
  rw [coarsePicardCoefficient_eq_hull_samples prior hJ s h (z (w true)) p.step_pos n q r,
    coarsePicardCoefficient_eq_hull_samples prior hJ s h (z (w false)) p.step_pos n q r]
  simp only [coarseCoefficient,Fin.cast_eq_self]
  convert hb using 1
  rfl

/-- A genuine finite weighted recurrence for the mathematical prior-row arrays.
No contraction or additional executed/certified row is asserted. -/
theorem coarseTwoStart_coefficient_gap_recurrence (hp : MemLp id 2 prior) :
    coarseCoefficientGap (coarsePriorCoefficient prior hJ s h (z (w false)) (n+1))
      (coarsePriorCoefficient prior hJ s h (z (w true)) (n+1)) ≤
      (J:ℝ)^2*(54*(768*L*((6+9216*h*L)*‖z (w true)-z (w false)‖+
        4*h*coarseCoefficientGap (coarsePriorCoefficient prior hJ s h (z (w false)) n)
          (coarsePriorCoefficient prior hJ s h (z (w true)) n)))) := by
  unfold coarseCoefficientGap at ⊢
  calc
    _ ≤ ∑ q : Fin J, ∑ r : Fin J,
        54*(768*L*((6+9216*h*L)*‖z (w true)-z (w false)‖+
          4*h*coarseCoefficientGap (coarsePriorCoefficient prior hJ s h (z (w false)) n)
            (coarsePriorCoefficient prior hJ s h (z (w true)) n))) := by
      apply Finset.sum_le_sum; intro q _
      apply Finset.sum_le_sum; intro r _
      exact coarseTwoStart_coefficient_difference prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
        hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q hp r
    _ = _ := by simp only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul,coarseCoefficientGap]; ring

end SqrtDiffusion.Algorithm.Execution
