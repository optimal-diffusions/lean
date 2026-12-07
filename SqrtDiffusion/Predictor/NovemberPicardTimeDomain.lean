import SqrtDiffusion.Predictor.NovemberPicardHolomorphic
import Mathlib.Analysis.Real.Pi.Bounds

/-! The actual tapered complex time domain from the November predictor. -/
noncomputable section
open Set Metric
namespace SqrtDiffusion.Predictor.NovemberCausal

/-- The closed union of disks centered at the real times `τ ∈ [0,H]`. -/
def centeredPicardTimeDomain (H γ τ₀ : ℝ) : Set ℂ :=
  {t | ∃ τ ∈ Icc (0:ℝ) H, t ∈ closedBall (τ:ℂ) (2*γ*(τ+τ₀))}

theorem convex_centeredPicardTimeDomain (H γ τ₀ : ℝ) :
    Convex ℝ (centeredPicardTimeDomain H γ τ₀) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨u,hu,hx'⟩ := hx
  obtain ⟨v,hv,hy'⟩ := hy
  refine ⟨a*u+b*v,⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1),?_⟩,?_⟩
  · calc
      _ ≤ a*H+b*H := add_le_add (mul_le_mul_of_nonneg_left hu.2 ha)
        (mul_le_mul_of_nonneg_left hv.2 hb)
      _ = H := by rw [← add_mul,hab,one_mul]
  have he : a•x+b•y - ((a*u+b*v:ℝ):ℂ) = a•(x-(u:ℂ))+b•(y-(v:ℂ)) := by
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  rw [mem_closedBall, dist_eq_norm, he]
  calc
    _ ≤ ‖a•(x-(u:ℂ))‖+‖b•(y-(v:ℂ))‖ := norm_add_le _ _
    _ = a*‖x-(u:ℂ)‖+b*‖y-(v:ℂ)‖ := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    _ ≤ a*(2*γ*(u+τ₀))+b*(2*γ*(v+τ₀)) := by
      rw [mem_closedBall,dist_eq_norm] at hx' hy'
      exact add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    _ = 2*γ*(a*u+b*v+τ₀) := by linear_combination (2*γ*τ₀)*hab

/-- The actual Cauchy disks at paid real query times lie strictly
inside the manuscript's taper, with the correct time-dependent radius. -/
theorem closedBall_subset_interior_centeredPicardTimeDomain {H γ τ₀ τ : ℝ}
    (hγ : 0 < γ) (hτ₀ : 0 < τ₀) (hτ : τ ∈ Icc (0:ℝ) H) :
    closedBall (τ:ℂ) (γ*(τ+τ₀)) ⊆ interior (centeredPicardTimeDomain H γ τ₀) := by
  have hr : 0 < γ*(τ+τ₀) := mul_pos hγ (add_pos_of_nonneg_of_pos hτ.1 hτ₀)
  have hball : ball (τ:ℂ) (2*γ*(τ+τ₀)) ⊆ centeredPicardTimeDomain H γ τ₀ := by
    intro t ht
    exact ⟨τ,hτ,ball_subset_closedBall ht⟩
  intro t ht
  apply interior_maximal hball isOpen_ball
  exact mem_ball.mpr ((mem_closedBall.mp ht).trans_lt (by linarith))

theorem norm_le_of_mem_centeredPicardTimeDomain {H γ τ₀ : ℝ} (hγ : 0 ≤ γ)
    {t : ℂ} (ht : t ∈ centeredPicardTimeDomain H γ τ₀) :
    ‖t‖ ≤ H+2*γ*(H+τ₀) := by
  obtain ⟨τ,hτ,h⟩ := ht
  have heq : t = (t-(τ:ℂ))+(τ:ℂ) := by ring
  calc
    ‖t‖ ≤ ‖t-(τ:ℂ)‖+‖(τ:ℂ)‖ := by nth_rw 1 [heq]; exact norm_add_le _ _
    _ ≤ 2*γ*(τ+τ₀)+τ := by
      rw [Complex.norm_real,Real.norm_of_nonneg hτ.1]
      exact add_le_add (by simpa only [mem_closedBall,dist_eq_norm] using h) le_rfl
    _ ≤ H+2*γ*(H+τ₀) := by
      have hle := mul_le_mul_of_nonneg_left (add_le_add_right hτ.2 τ₀) (by positivity : 0 ≤ 2*γ)
      linarith only [hle,hτ.2]

/-- Both the actual closed taper and its interior are radial about zero. -/
theorem centeredPicardTimeDomain_radial (H γ τ₀ : ℝ)
    (hH : 0 ≤ H) (hγ : 0 < γ) (hτ₀ : 0 < τ₀) :
    let T := centeredPicardTimeDomain H γ τ₀
    0 ∈ interior T ∧
      (∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T) ∧
      (∀ t ∈ interior T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ interior T) := by
  let T := centeredPicardTimeDomain H γ τ₀
  have h0 : (0:ℂ) ∈ interior T := by
    have h := closedBall_subset_interior_centeredPicardTimeDomain hγ hτ₀
      (show (0:ℝ) ∈ Icc 0 H from ⟨le_rfl,hH⟩)
    apply h
    simpa using (mem_closedBall_self (show 0 ≤ γ*τ₀ by positivity) :
      (0:ℂ) ∈ closedBall 0 (γ*τ₀))
  have hr (S : Set ℂ) (hS : Convex ℝ S) (h0' : (0:ℂ) ∈ S) (t : ℂ) (ht : t ∈ S)
      (r : ℝ) (h : r ∈ Icc (0:ℝ) 1) : (r:ℂ)*t ∈ S := by
    have hh := hS h0' ht (sub_nonneg.mpr h.2) h.1 (show 1-r+r=1 by ring)
    simpa only [smul_zero,zero_add,Complex.real_smul] using hh
  exact ⟨h0,hr T (convex_centeredPicardTimeDomain _ _ _) (interior_subset h0),
    hr (interior T) (convex_centeredPicardTimeDomain _ _ _).interior h0⟩


/-- A short complex time has strictly positive damping in the original
prior, regardless of the spatial displacement. -/
theorem exp_square_re_pos_of_norm_le_quarter {t : ℂ} (ht : ‖t‖ ≤ (1:ℝ)/4) :
    0 < ((Complex.exp t)^2).re := by
  rw [pow_two, ← Complex.exp_add, Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  have hi := (Complex.abs_im_le_norm t).trans ht
  have ht' := abs_le.mp hi
  simp only [Complex.add_im]
  constructor <;> linarith [Real.pi_gt_three]

theorem centeredPicardTimeDomain_posDamping {H γ τ₀ : ℝ}
    (hγ : 0 ≤ γ) (hshort : H+2*γ*(H+τ₀) ≤ (1:ℝ)/4)
    {t : ℂ} (ht : t ∈ centeredPicardTimeDomain H γ τ₀) :
    0 < ((Complex.exp t)^2).re :=
  exp_square_re_pos_of_norm_le_quarter
    ((norm_le_of_mem_centeredPicardTimeDomain hγ ht).trans hshort)


open MeasureTheory SqrtDiffusion.Posterior
open scoped Topology

variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Once the finite retained-start event holds, the actual Picard limit
solves the complex ODE and satisfies the query-centered Cauchy estimates.
The proof does not claim the probability of that retained event. -/
theorem centeredPicardTimeDomain_solution_of_retained (s : ℝ) (z : EuclideanSpace ℝ ι)
    {H γ τ₀ p ℓ R A B M : ℝ} (hH : 0 ≤ H) (hγ : 0 < γ) (hτ₀ : 0 < τ₀)
    (hp : 0 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (N : ℕ) :
    let T := centeredPicardTimeDomain H γ τ₀
    let H' := H+2*γ*(H+τ₀)
    H' ≤ (1:ℝ)/4 → B*H' < 1 → A*H' ≤ R →
    M*((A*H')*((B*H')^N/(1-B*H'))) ≤ 1 →
    (∀ n ≤ N, ∀ t ∈ T, centeredPicardIterate prior s z n t ∈
      centeredPicardSlice prior s z t p (ℓ-2) R) →
    (∀ t ∈ T, ∀ Δ ∈ centeredPicardSlice prior s z t p ℓ R,
      ‖centeredVelocity prior s z (t,Δ)‖ ≤ A) →
    (∀ t ∈ T, ∀ Δ ∈ centeredPicardSlice prior s z t p ℓ R,
      channelComplexTiltPartition prior s z (t,Δ) ≠ 0 ∧
        complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (t,Δ)) ≤ B) →
    (∀ t ∈ T, ∀ Δ, ‖Δ‖ ≤ R →
      Integrable (fun x => Real.exp (centeredPotentialIntegrand prior s z (t,Δ) p x))
        (Channel.posterior prior s z)) →
    (∀ t ∈ T, ∀ Δ Δ', ‖Δ‖ ≤ R → ‖Δ'‖ ≤ R →
      |centeredPotential prior s z (t,Δ) p - centeredPotential prior s z (t,Δ') p| ≤ M*‖Δ-Δ'‖) →
    ∃ P : ℂ → EuclideanSpace ℂ ι,
      TendstoUniformlyOn (centeredPicardIterate prior s z) P Filter.atTop T ∧
      P 0 = 0 ∧
      (∀ t ∈ interior T, HasDerivAt P (centeredVelocity prior s z (t,P t)) t) ∧
      (∀ τ ∈ Icc (0:ℝ) H, ∀ n : ℕ,
        ‖iteratedDeriv n (fun t => centeredVelocity prior s z (t,P t)) (τ:ℂ)‖ ≤
          n.factorial*A/(γ*(τ+τ₀))^n) := by
  dsimp only
  intro hshort hq hSize hSlack hInit hV hJ hEnv hMod
  let T := centeredPicardTimeDomain H γ τ₀
  let H' := H+2*γ*(H+τ₀)
  obtain ⟨h0,hR,hRi⟩ := centeredPicardTimeDomain_radial H γ τ₀ hH hγ hτ₀
  have hTime (t : ℂ) (ht : t ∈ T) : ‖t‖ ≤ H' ∧ 0 < ((Complex.exp t)^2).re :=
    ⟨norm_le_of_mem_centeredPicardTimeDomain hγ.le ht,centeredPicardTimeDomain_posDamping hγ.le hshort ht⟩
  have hAll' := centeredPicardIterate_bootstrap prior s z T p ℓ R hp hA hB
    (by dsimp [H']; positivity) hR hTime hV hJ N hM hq hSize hSlack hInit hEnv hMod
  have hAll n t (ht : t ∈ T) : centeredPicardIterate prior s z n t ∈
      centeredPicardSlice prior s z t p ℓ R :=
    centeredPicardSlice_mono prior s z t p R (show ℓ-1 ≤ ℓ by linarith) (hAll' n t ht)
  obtain ⟨P,hP,_,hIn,hFix⟩ := centeredPicardIterate_uniform_fixedPoint prior s z T p ℓ R
    hp hA hB (by dsimp [H']; positivity) hR hTime hV hJ hM hq hAll hEnv hMod
  have hPD : DifferentiableOn ℂ P (interior T) :=
    differentiableOn_centeredPicardLimit prior s z isOpen_interior hRi
      (fun t ht n => ⟨(hTime t (interior_subset ht)).2,
        (hJ t (interior_subset ht) _ (hAll n t (interior_subset ht))).1⟩)
      (hP.mono interior_subset)
  have hD (t : ℂ) (ht : t ∈ interior T) : 0 < ((Complex.exp t)^2).re ∧
      channelComplexTiltPartition prior s z (t,P t) ≠ 0 :=
    ⟨(hTime t (interior_subset ht)).2,(hJ t (interior_subset ht) _ (hIn t (interior_subset ht))).1⟩
  refine ⟨P,hP,?_,?_,?_⟩
  · rw [← hFix 0 (interior_subset h0), centeredPicardStep_zero]
  · intro t ht
    exact hasDerivAt_centeredPicardFixedPoint prior s z isOpen_interior hRi hPD hD
      (fun u hu => hFix u (interior_subset hu)) ht
  · intro τ hτ n
    have hDs := closedBall_subset_interior_centeredPicardTimeDomain hγ hτ₀ hτ
    exact norm_iteratedDeriv_centeredPicardVelocity_le prior s z isOpen_interior hPD hD
      (mul_pos hγ (add_pos_of_nonneg_of_pos hτ.1 hτ₀)) hDs
      (fun u hu => hV u (interior_subset (hDs (sphere_subset_closedBall hu))) _
        (hIn u (interior_subset (hDs (sphere_subset_closedBall hu))))) n

end SqrtDiffusion.Predictor.NovemberCausal
