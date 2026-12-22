import DiffusionLower.Revision20261203.PreprocessingGaussianCenteredMGF

/-! A two-sided dimensional-free deviation estimate for the soft
bridge-threshold statistic. This uses the checked Gaussian rotation
rather than assuming Gaussian concentration in the source. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2200000

variable {m : ℕ}

theorem gaussian_centered_chernoff {f : Euc m → ℝ} (D : Euc m → Euc m)
    (hD : Continuous D) (hf : ∀ x, HasFDerivAt f (innerSL ℝ (D x)) x)
    (hI : Integrable f (stdGaussian (Euc m))) {K ℓ : ℝ} (hK : 0<K) (hℓ : 0≤ℓ)
    (hBound : ∀ x, ‖D x‖≤K) :
    let G := stdGaussian (Euc m)
    let c := ∫ x, f x ∂G
    G {x | c+ℓ≤f x} ≤ ENNReal.ofReal (exp (-ℓ^2/(2*(K*(π/2))^2))) := by
  intro G c
  let V := (K*(π/2))^2
  have hV : 0<V := by unfold V; positivity
  let a := ℓ/V
  have ha : 0≤a := div_nonneg hℓ hV.le
  let F := fun y => ENNReal.ofReal (exp (a*(f y-c)))
  have hC : Continuous f := continuous_iff_continuousAt.2 (fun x => (hf x).continuousAt)
  have hF : Measurable F := by unfold F; fun_prop
  have hMGF := gaussian_circular_centered_mgf f D hD hf hI hK.le hBound a
  have hThreshold : ENNReal.ofReal (exp (a*ℓ))≠0 := (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
  have hSubset : {x : Euc m | c+ℓ≤f x}⊆{x | ENNReal.ofReal (exp (a*ℓ))≤F x} := by
    intro x hx
    change c+ℓ≤f x at hx
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith only [hx]) ha))
  refine (measure_mono hSubset).trans ((meas_ge_le_lintegral_div
    (μ:=G) hF.aemeasurable hThreshold ENNReal.ofReal_ne_top).trans ?_)
  have hDiv := mul_le_mul' hMGF (le_rfl : (ENNReal.ofReal (exp (a*ℓ)))⁻¹≤_)
  change _ / ENNReal.ofReal (exp (a*ℓ)) ≤ _ / ENNReal.ofReal (exp (a*ℓ)) at hDiv
  apply hDiv.trans_eq
  rw [← ENNReal.ofReal_div_of_pos (exp_pos _),← exp_sub]
  congr 2
  have ha' : a*V=ℓ := by unfold a; field_simp [hV.ne']
  have hh : K^2*(a*(π/2))^2/2-a*ℓ = -ℓ^2/(2*V) := by
    have hm : K^2*(a*(π/2))^2 = a^2*V := by unfold V; ring
    rw [hm,show -ℓ^2/(2*V)=-(a*ℓ)/2 by unfold a; ring]
    linear_combination (a/2)*ha'
  exact hh

theorem gaussian_centered_two_sided_chernoff {f : Euc m → ℝ} (D : Euc m → Euc m)
    (hD : Continuous D) (hf : ∀ x, HasFDerivAt f (innerSL ℝ (D x)) x)
    (hI : Integrable f (stdGaussian (Euc m))) {K ℓ : ℝ} (hK : 0<K) (hℓ : 0≤ℓ)
    (hBound : ∀ x, ‖D x‖≤K) :
    let G := stdGaussian (Euc m)
    let c := ∫ x, f x ∂G
    G {x | ℓ≤|f x-c|} ≤ 2*ENNReal.ofReal (exp (-ℓ^2/(2*(K*(π/2))^2))) := by
  intro G c
  have hU := gaussian_centered_chernoff D hD hf hI hK hℓ hBound
  have hD' : Continuous (fun x => -D x) := hD.neg
  have hf' : ∀ x, HasFDerivAt (fun x => -f x) (innerSL ℝ (-D x)) x := by
    intro x
    rw [map_neg]
    change HasFDerivAt (-f) _ x
    exact (hf x).neg
  have hg := gaussian_centered_chernoff (fun x => -D x) hD' hf' hI.neg hK hℓ
    (fun x => by simpa only [norm_neg] using hBound x)
  simp only [integral_neg] at hg
  let E := {x : Euc m | c+ℓ≤f x}
  let F := {x : Euc m | -c+ℓ≤ -f x}
  have hS : {x : Euc m | ℓ≤|f x-c|} ⊆ E ∪ F := by
    intro x hx
    change ℓ≤|f x-c| at hx
    by_cases H : c≤f x
    · apply Or.inl
      rw [abs_of_nonneg (sub_nonneg.2 H)] at hx
      change c+ℓ≤f x
      linarith only [hx]
    · apply Or.inr
      rw [abs_of_neg (sub_neg.2 (lt_of_not_ge H))] at hx
      change -c+ℓ≤ -f x
      linarith only [hx]
  exact (measure_mono hS).trans ((measure_union_le E F).trans
    ((add_le_add hU hg).trans_eq (by exact (two_mul _).symm)))

end
end DiffusionLower.Revision20261203
