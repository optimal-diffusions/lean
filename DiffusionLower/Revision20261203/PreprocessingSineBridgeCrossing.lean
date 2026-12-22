import DiffusionLower.Revision20261203.PreprocessingSineActualBorel
import DiffusionLower.Revision20261203.CompactGaussianTailEvents

/-! An off-orthant physical posterior mask can activate only by crossing
the actual Gaussian bridge gap h. This is the rare-state bound needed
in the pointwise small-terminal-variance oracle comparison. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

variable {r : ℕ}

theorem positive_orthantMask_implies_each_margin {h : ℝ} (hh : 0<h)
    (j : Orthant r) (z : Euc r) (hPos : 0<orthantMask h j z) (i : Fin r) :
    h<orthantSign (j i)*z i := by
  by_contra! hs
  have hz : Dense.cutoff (orthantSign (j i)*z i/h)=0 :=
    Dense.cutoff_of_le_one ((div_le_iff₀ hh).2 (by simpa only [one_mul] using hs))
  have h0 : orthantMask h j z=0 := by
    unfold orthantMask
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz
  exact hPos.ne' h0

theorem wrong_orthant_activation_requires_coordinate_gap {h a σ : ℝ}
    (hh : 0<h) (ha : 0≤a) (hσ : 0<σ) (z g : Euc r) (j : Orthant r)
    (hj : j≠trueOrthant z) (hPos : 0<orthantMask h j (a • z+σ • g)) :
    ∃ i : Fin r, h/σ≤|g i| := by
  have hNe : ∃ i, j i≠trueOrthant z i := by
    by_contra! h
    exact hj (funext h)
  obtain ⟨i,hi⟩ := hNe
  have hSigned : orthantSign (j i)*z i≤0 := by
    unfold trueOrthant at hi
    by_cases H : 0≤z i
    · have hFalse : j i=false := Bool.eq_false_of_not_eq_true
        (by simpa only [decide_eq_true H] using hi)
      simp [orthantSign,hFalse,H]
    · have hTrue : j i=true := Bool.eq_true_of_not_eq_false
        (by simpa only [decide_eq_false H] using hi)
      simp [orthantSign,hTrue,le_of_lt (lt_of_not_ge H)]
  have hm := positive_orthantMask_implies_each_margin hh j (a • z+σ • g) hPos i
  change h<orthantSign (j i)*(a*z i+σ*g i) at hm
  have h₁ : orthantSign (j i)*g i≤|g i| := by
    cases j i <;> simp [orthantSign,le_abs_self,neg_le_abs]
  have h₂ := mul_nonpos_of_nonneg_of_nonpos ha hSigned
  have h₃ := mul_le_mul_of_nonneg_left h₁ hσ.le
  exact ⟨i,(div_le_iff₀ hσ).2 (by nlinarith only [hm,h₂,h₃])⟩

theorem sineWireGate_below_one_requires_small_mean {h t : ℝ}
    (hh : 0<h) (ht : 0≤t) (z : Euc r)
    (hGate : sineWireGate h t (trueOrthant z) z<1) :
    ∃ i : Fin r, orthantSign (trueOrthant z i)*z i/(1+t)<h/2 := by
  by_contra! H
  have hDen : 0<(1+t)*h/4 := by positivity
  have h : sineWireGate h t (trueOrthant z) z=1 := by
    unfold sineWireGate orthantMask
    apply Finset.prod_eq_one
    intro i _
    apply Dense.cutoff_of_two_le
    apply (le_div_iff₀ hDen).2
    have h₀ := (le_div_iff₀ (by positivity : 0<1+t)).1 (H i)
    nlinarith only [h₀]
  exact hGate.ne h

theorem sineWireGate_small_mean_requires_half_gap {h t σ : ℝ}
    (hh : 0<h) (ht : 0≤t) (hσ : 0<σ) (z g : Euc r)
    (hGate : sineWireGate h t (trueOrthant z) z<1)
    (hMask : 0<orthantMask h (trueOrthant z) ((1/(1+t)) • z+σ • g)) :
    ∃ i : Fin r, h/(2*σ)≤|g i| := by
  obtain ⟨i,hi⟩ := sineWireGate_below_one_requires_small_mean hh ht z hGate
  have hm := positive_orthantMask_implies_each_margin hh (trueOrthant z) _ hMask i
  change h<orthantSign (trueOrthant z i)*((1/(1+t))*z i+σ*g i) at hm
  have h₁ : orthantSign (trueOrthant z i)*g i≤|g i| := by
    cases trueOrthant z i <;> simp [orthantSign,le_abs_self,neg_le_abs]
  have h₂ := mul_le_mul_of_nonneg_left h₁ hσ.le
  rw [show orthantSign (trueOrthant z i)*((1/(1+t))*z i+σ*g i)=
      orthantSign (trueOrthant z i)*z i/(1+t)+σ*(orthantSign (trueOrthant z i)*g i) by ring] at hm
  exact ⟨i,(div_le_iff₀ (by positivity)).2 (by nlinarith only [hi,hm,h₂])⟩

end
end DiffusionLower.Revision20261203
