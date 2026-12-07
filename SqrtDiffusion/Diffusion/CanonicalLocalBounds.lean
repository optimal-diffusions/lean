import SqrtDiffusion.Diffusion.CanonicalSpatialExit
import SqrtDiffusion.Diffusion.CanonicalWeakLaw
import SqrtDiffusion.Algorithm.V3GeneralDriftComparison

/-! Original local boundedness supplies actual uniform bounds on compact
state balls and hence the literal canonical spatial-exit LocalBound. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open SqrtDiffusion.Algorithm.V3General
variable {ι : Type*} [Fintype ι] {h : ℝ}

/-- Genuine local boundedness on the relative time/state domain gives a bound
on every compact state ball, with no continuity or growth assumption on f. -/
theorem IsLocallyBoundedDrift.bound_on_ball
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsLocallyBoundedDrift h f) (R : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ t : Icc 0 h,∀ y : EuclideanSpace ℝ ι,‖y‖≤R → ‖f t y‖≤C := by
  classical
  let S : Set (Icc 0 h × EuclideanSpace ℝ ι) := univ ×ˢ Metric.closedBall 0 R
  have hS : IsCompact S := isCompact_univ.prod (isCompact_closedBall 0 R)
  choose U hU hmem C hC hbound using hf
  have hcover : S⊆⋃ p,U p := by
    intro p _
    exact mem_iUnion.mpr ⟨p,hmem p⟩
  obtain ⟨N,hN⟩ := hS.elim_finite_subcover U hU hcover
  refine ⟨∑ i∈N,C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro t y hy
  have hmemS : (t,y)∈S := ⟨mem_univ _,by simpa only [Metric.mem_closedBall,dist_zero_right] using hy⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hN hmemS)
  obtain ⟨hiN,hiy⟩ := mem_iUnion.mp hi
  exact (hbound i (t,y) hiy).trans (Finset.single_le_sum (fun j _ => hC j) hiN)

/-- The actual common spatial exit family supplies a genuine LocalBound for
the normalized original locally bounded drift. No bound or exit certificate is
supplied: compact bounds and the strict before-exit state bound are derived. -/
def canonicalDriftLocalBound (hh : 0≤h) (eta : ℝ) (_heta : 0<eta)
    (x : EuclideanSpace ℝ ι) (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hf : IsLocallyBoundedDrift h f) :
    LocalBound (fun n : ℕ => canonicalSpatialExit hh ((n : ℝ)+1))
      (canonicalDriftCoefficient eta x f) := by
  classical
  choose C hC hbound using fun n : ℕ =>
    hf.bound_on_ball (‖x‖+Real.sqrt (2*eta)*((n : ℝ)+1))
  refine ⟨fun n => |(Real.sqrt (2*eta))⁻¹| *C n,
    fun n => mul_nonneg (abs_nonneg _) (hC n),?_⟩
  intro n t omega ht
  have hbefore := canonicalSpatialExit_before hh (by positivity : 0<(n : ℝ)+1) t omega ht
  have hstate : ‖canonicalStatePath eta x omega.2 t‖≤‖x‖+Real.sqrt (2*eta)*((n : ℝ)+1) := by
    change ‖x+Real.sqrt (2*eta) • omega.2 t‖≤_
    calc
      _ ≤ ‖x‖+‖Real.sqrt (2*eta) • omega.2 t‖ := norm_add_le _ _
      _ = ‖x‖+Real.sqrt (2*eta)*‖omega.2 t‖ := by
        rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hbefore.le (Real.sqrt_nonneg _)) _
  change ‖(Real.sqrt (2*eta))⁻¹ • f t (canonicalStatePath eta x omega.2 t)‖≤_
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hbound n t _ hstate) (abs_nonneg _)

end SqrtDiffusion.Diffusion
