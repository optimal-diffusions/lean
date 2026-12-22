import DiffusionLower.Revision20261203.PreprocessingSineSmoothMoments
import DiffusionLower.Revision20261203.PreprocessingSinePhysicalField
import Mathlib.MeasureTheory.Integral.Pi

/-! Smoothness of the original Gaussian-bridge orthant weights. The
finite product uses the independent coordinates of the genuine
reference, not a different post-smoothing hidden model. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ContDiff Topology BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1200000

variable {r k : ℕ}

/-- A true factorization of the existing ambient-label Gaussian bridge. -/
theorem sineBridgeWeight_product_moments {t : ℝ} (ht : 0<t) (h : ℝ)
    (j : Orthant r) (z : Euc r) :
    physicalBridgeOrthantWeight h t j z=
      ∏ i : Fin r, sineCutoffGaussianMoment 0 0
        (orthantSign (j i)*z i/((1+t)*h),orthantSign (j i)*sqrt (t/(1+t))/h) := by
  let G := gaussianReal 0 1
  let f := fun i : Fin r => fun u : ℝ => Dense.cutoff
    (orthantSign (j i)*z i/((1+t)*h)+orthantSign (j i)*sqrt (t/(1+t))/h*u)
  have h1 : 1+t≠0 := by positivity
  let q := fun g : Euc r => orthantMask h j ((1/(1+t)) • z+sqrt (t/(1+t)) • g)
  have hq : Measurable q := (orthantMask_measurable _ _).comp (by fun_prop)
  rw [physicalBridgeOrthantWeight_actual ht]
  change (∫ g, q g ∂stdGaussian (Euc r))=_
  rw [← map_pi_eq_stdGaussian,integral_map (by fun_prop) hq.aestronglyMeasurable]
  have H : ∀ g : Fin r → ℝ, q (WithLp.toLp 2 g)=∏ i, f i (g i) := by
    intro g
    unfold q orthantMask
    apply Finset.prod_congr rfl
    intro i _
    apply congrArg Dense.cutoff
    change orthantSign (j i)*((1/(1+t))*z i+sqrt (t/(1+t))*g i)/h =
      orthantSign (j i)*z i/((1+t)*h)+orthantSign (j i)*sqrt (t/(1+t))/h*g i
    by_cases hh : h=0
    · simp [hh]
    · field_simp [h1,hh]
  simp_rw [H]
  rw [integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [f,sineCutoffGaussianMoment,iteratedDeriv_zero,pow_zero,mul_one]

def sinePosTime (X : Type*) : Set (ℝ × X) := {p | 0<p.1}

theorem sinePosTime_isOpen (X : Type*) [TopologicalSpace X] : IsOpen (sinePosTime X) :=
  isOpen_lt continuous_const continuous_fst

theorem sineBridgeWeight_joint_smooth (h : ℝ) (j : Orthant r) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc r => physicalBridgeOrthantWeight h p.1 j p.2)
      (sinePosTime (Euc r)) := by
  let D := sinePosTime (Euc r)
  let u := fun p : ℝ × Euc r => 1+p.1
  have hU : ContDiffOn ℝ ∞ u D := by unfold u; fun_prop
  have hZ (p : ℝ × Euc r) (hp : p∈D) : u p≠0 := by
    change 0<p.1 at hp
    unfold u
    positivity
  have hFrac : ContDiffOn ℝ ∞ (fun p : ℝ × Euc r => p.1/u p) D :=
    (contDiff_fst.contDiffOn).div hU hZ
  have hRoot : ContDiffOn ℝ ∞ (fun p : ℝ × Euc r => sqrt (p.1/u p)) D := by
    apply hFrac.sqrt
    intro p hp
    change 0<p.1 at hp
    unfold u
    positivity
  let f := fun i : Fin r => fun p : ℝ × Euc r =>
    (orthantSign (j i)*p.2 i/u p/h,orthantSign (j i)*sqrt (p.1/u p)/h)
  have hf (i : Fin r) : ContDiffOn ℝ ∞ (f i) D := by
    have hz : ContDiffOn ℝ ∞ (fun p : ℝ × Euc r => p.2 i) D := by fun_prop
    have hFirst := (((contDiffOn_const (c:=orthantSign (j i))).mul hz).div hU hZ).div_const h
    have hLast := ((contDiffOn_const (c:=orthantSign (j i))).mul hRoot).div_const h
    exact hFirst.prodMk hLast
  have hAll (U : Finset (Fin r)) : ContDiffOn ℝ ∞ (fun p : ℝ × Euc r => ∏ i∈U,
      sineCutoffGaussianMoment 0 0 (f i p)) D := by
    classical
    induction U using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiffOn_const (c:=(1:ℝ)))
    | @insert i U hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((sineCutoffGaussianMoment_smooth 0 0).comp_contDiffOn (hf i)).mul ih
  apply (hAll Finset.univ).congr
  intro p hp
  change 0<p.1 at hp
  rw [sineBridgeWeight_product_moments hp]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  unfold f u
  rw [div_div]

end
end DiffusionLower.Revision20261203
