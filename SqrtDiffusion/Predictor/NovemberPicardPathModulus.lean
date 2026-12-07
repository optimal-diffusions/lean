import SqrtDiffusion.Predictor.NovemberPicardMomentCaps

/-! The derivative bounds imply a time modulus on the full closed taper,
including the boundary points used by the finite net. -/
noncomputable section
open Set Metric MeasureTheory SqrtDiffusion.Posterior
open scoped NNReal
namespace SqrtDiffusion.Predictor.NovemberCausal

theorem isCompact_centeredPicardTimeDomain (H γ τ₀ : ℝ)
    (hγ : 0 < γ) (hτ₀ : 0 < τ₀) :
    IsCompact (centeredPicardTimeDomain H γ τ₀) := by
  let F := fun w : ℝ × ℂ => (w.1:ℂ) + ((2*γ*(w.1+τ₀):ℝ):ℂ)*w.2
  have hF : Continuous F := by unfold F; fun_prop
  have heq : F '' (Icc (0:ℝ) H ×ˢ closedBall (0:ℂ) 1) = centeredPicardTimeDomain H γ τ₀ := by
    ext t
    constructor
    · rintro ⟨⟨τ,x⟩,⟨hτ,hx⟩,rfl⟩
      refine ⟨τ,hτ,?_⟩
      have ha : 0 ≤ 2*γ*(τ+τ₀) := by have := hτ.1; positivity
      simp only [mem_closedBall,dist_eq_norm,sub_zero] at hx
      rw [mem_closedBall,dist_eq_norm]
      change ‖(τ:ℂ)+((2*γ*(τ+τ₀):ℝ):ℂ)*x-(τ:ℂ)‖ ≤ 2*γ*(τ+τ₀)
      rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hx ha
    · rintro ⟨τ,hτ,ht⟩
      let a := 2*γ*(τ+τ₀)
      have ha : 0 < a := by have := hτ.1; dsimp [a]; positivity
      have hz : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      refine ⟨⟨τ,(t-(τ:ℂ))/(a:ℂ)⟩,⟨hτ,?_⟩,?_⟩
      · rw [mem_closedBall,dist_eq_norm,sub_zero,norm_div,Complex.norm_real,Real.norm_of_nonneg ha.le]
        apply (div_le_iff₀ ha).2
        rw [one_mul]
        simpa only [a,dist_eq_norm] using mem_closedBall.mp ht
      · change (τ:ℂ)+(a:ℂ)*((t-(τ:ℂ))/(a:ℂ)) = t
        field_simp [hz]
        ring
  rw [← heq]
  exact (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) 1)).image hF

variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The finite ideal iterates are time-Lipschitz on the entire taper when
the preceding iterates are retained. The input retains the true normalizer. -/
theorem lipschitzOnWith_centeredPicardIterate (s : ℝ) (z : EuclideanSpace ℝ ι)
    {H γ τ₀ p ℓ R : ℝ} (hH : 0 ≤ H) (hγ : 0 < γ) (hτ₀ : 0 < τ₀)
    (hShort : H+2*γ*(H+τ₀) ≤ (1:ℝ)/4)
    (A : ℝ≥0) (N : ℕ) :
    let T := centeredPicardTimeDomain H γ τ₀
    (∀ n ≤ N, ∀ t ∈ T, centeredPicardIterate prior s z n t ∈
      centeredPicardSlice prior s z t p ℓ R) →
    (∀ t ∈ T, ∀ Δ ∈ centeredPicardSlice prior s z t p ℓ R,
      channelComplexTiltPartition prior s z (t,Δ) ≠ 0 ∧
        ‖centeredVelocity prior s z (t,Δ)‖ ≤ A) →
    ∀ n ≤ N+1, LipschitzOnWith A (centeredPicardIterate prior s z n) T := by
  dsimp only
  intro hS hV n hn
  let T := centeredPicardTimeDomain H γ τ₀
  obtain ⟨h0,hR,hRi⟩ := centeredPicardTimeDomain_radial H γ τ₀ hH hγ hτ₀
  have hTC : Convex ℝ T := convex_centeredPicardTimeDomain _ _ _
  have hc : closure (interior T) = T :=
    (hTC.closure_interior_eq_closure_of_nonempty_interior ⟨0,h0⟩).trans
      (isCompact_centeredPicardTimeDomain H γ τ₀ hγ hτ₀).isClosed.closure_eq
  have hTime (t : ℂ) (ht : t ∈ T) : 0 < ((Complex.exp t)^2).re :=
    centeredPicardTimeDomain_posDamping hγ.le hShort ht
  have hCont := continuousOn_centeredPicardIterate_retained prior s z T p ℓ R N hR hTime hS hV n hn
  have hDer (t : ℂ) (ht : t ∈ interior T) :
      ∃ v : EuclideanSpace ℂ ι, HasDerivAt (centeredPicardIterate prior s z n) v t ∧ ‖v‖ ≤ A := by
    cases n with
    | zero =>
      exact ⟨0,hasDerivAt_const t 0,by simp⟩
    | succ n =>
      have hn' : n ≤ N := by omega
      let P := centeredPicardIterate prior s z n
      have hI (u : ℂ) (hu : u ∈ interior T) (k : ℕ) (hk : k ≤ N) :
          0 < ((Complex.exp u)^2).re ∧
            channelComplexTiltPartition prior s z (u,centeredPicardIterate prior s z k u) ≠ 0 :=
        ⟨hTime u (interior_subset hu),
          (hV u (interior_subset hu) _ (hS k hk u (interior_subset hu))).1⟩
      have hP := differentiableOn_centeredPicardIterate_retained prior s z (interior T)
        isOpen_interior hRi N hI n (by omega)
      have h := hasDerivAt_centeredPicardStep prior s z P (interior T)
        isOpen_interior hRi hP (fun u hu => hI u hu n hn') ht
      exact ⟨_,h,(hV t (interior_subset ht) _ (hS n hn' t (interior_subset ht))).2⟩
  have hLip : LipschitzOnWith A (centeredPicardIterate prior s z n) (interior T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact hTC.interior.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
      (fun t ht => ((hDer t ht).choose_spec.1).differentiableAt)
      (fun t ht => by
        obtain ⟨v,hv,hvb⟩ := hDer t ht
        rw [hv.hasFDerivAt.fderiv,ContinuousLinearMap.norm_toSpanSingleton]
        exact hvb)
      hy hx
  have hCl := LipschitzOnWith.closure (by rw [hc]; exact hCont) hLip
  rw [hc] at hCl
  exact hCl


theorem centeredPicardIterate_zero (s : ℝ) (z : EuclideanSpace ℝ ι) (n : ℕ) :
    centeredPicardIterate prior s z n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact centeredPicardStep_zero prior s z _

/-- The net argument can use the true potential along every finite iterate,
even the next candidate before its own retention test. -/
theorem centeredPotential_iterate_time_modulus (s : ℝ) (z : EuclideanSpace ℝ ι)
    {H γ τ₀ p ℓ c K : ℝ} (hH : 0 ≤ H) (hγ : 0 < γ) (hτ₀ : 0 < τ₀)
    (hp : 0 ≤ p) (hc : 0 < c) (hK : 0 ≤ K)
    (A : ℝ≥0) (N : ℕ)
    (hTrace : |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ K)
    (hE : Integrable (fun x => Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x)))
      (Channel.posterior prior s z))
    (hBd : (∫ x, Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x))
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    let T := centeredPicardTimeDomain H γ τ₀
    let H' := H+2*γ*(H+τ₀)
    H' ≤ (1:ℝ)/4 → 2*p*(Real.exp 1+(Real.exp 1)^2)*H' ≤ c/4 →
    (A:ℝ) ≤ Real.sqrt K →
    (∀ n ≤ N, ∀ t ∈ T, centeredPicardIterate prior s z n t ∈
      centeredPicardSlice prior s z t p ℓ (H'*Real.sqrt K)) →
    (∀ t ∈ T, ∀ Δ ∈ centeredPicardSlice prior s z t p ℓ (H'*Real.sqrt K),
      channelComplexTiltPartition prior s z (t,Δ) ≠ 0 ∧
        ‖centeredVelocity prior s z (t,Δ)‖ ≤ A) →
    ∀ n ≤ N+1, ∀ t ∈ T, ∀ u ∈ T,
      |centeredPotential prior s z (t,centeredPicardIterate prior s z n t) p -
        centeredPotential prior s z (u,centeredPicardIterate prior s z n u) p| ≤
        ((12/c+12)*p*K*(2*Real.exp 1+(Real.exp 1)^2))*‖t-u‖ := by
  dsimp only
  intro hshort hsmall hA hS hV n hn t ht u hu
  let T := centeredPicardTimeDomain H γ τ₀
  let H' := H+2*γ*(H+τ₀)
  let P := centeredPicardIterate prior s z n
  have h0 := interior_subset (centeredPicardTimeDomain_radial H γ τ₀ hH hγ hτ₀).1
  have hLip := lipschitzOnWith_centeredPicardIterate prior s z hH hγ hτ₀ hshort A N hS hV n hn
  have hLp (t : ℂ) (ht : t ∈ T) (u : ℂ) (hu : u ∈ T) :
      ‖P t - P u‖ ≤ Real.sqrt K * ‖t-u‖ := by
    have hl := (lipschitzOnWith_iff_dist_le_mul.mp hLip) t ht u hu
    rw [dist_eq_norm,dist_eq_norm] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hr (t : ℂ) (ht : t ∈ T) : ‖t‖ ≤ H' ∧ ‖P t‖ ≤ H'*Real.sqrt K := by
    have ht' := norm_le_of_mem_centeredPicardTimeDomain hγ.le ht
    refine ⟨ht',?_⟩
    have hl := hLp t ht 0 h0
    rw [show P 0 = 0 from centeredPicardIterate_zero prior s z n, sub_zero,sub_zero] at hl
    exact hl.trans (by rw [mul_comm H']; exact mul_le_mul_of_nonneg_left ht' (Real.sqrt_nonneg _))
  apply centeredPotential_time_lipschitz_on_disk prior s z (t,P t) (u,P u)
    hp hc hK (show 0 ≤ H' by dsimp [H']; positivity) (hshort.trans (by norm_num))
    hTrace _ (hLp t ht u hu) hsmall hE hBd
  intro w hw
  simp only [mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl|rfl
  · exact hr t ht
  · exact hr u hu

end SqrtDiffusion.Predictor.NovemberCausal
