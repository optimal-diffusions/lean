import SqrtDiffusion.CurrentUpper.SourceGridGeometry

/-! The inverse squared local tolerances sum as lengths, not as the
number of lengths times the largest reciprocal tolerance. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open Set Finset
open SqrtDiffusion.Algorithm.UniformDyadicSelector SqrtDiffusion.NovemberGridPadding
open scoped BigOperators
local instance (N J i j : ℕ) : Decidable (Allowed N J i j):=Classical.propDecidable _

theorem source_tolerance_ratio {eta sigma h esc : ℝ}
    (heta : 0<eta) (hsigma : 0<sigma) (hh : 0<h) :
    esc^2/(Real.sqrt (eta*(4*sigma/h)))^2=(esc^2/(4*eta*sigma))*h := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp

theorem source_site_predictor_budget {N J : ℕ} {hf sigma eta C E esc : ℝ}
    (hhf : 0<hf) (hsigma : 0<sigma) (heta : 0<eta) (hC : 0≤C) (hE : 0≤E)
    (s : Site N) :
    (∑ j : Level J,if Allowed N J s.val j.val then
      C*(E+esc^2/(Real.sqrt (eta*(4*sigma/step hf j.val)))^2) else 0)≤
      C*(((J+1:ℕ):ℝ)*E+esc^2*availableWeight J hf s/(2*eta*sigma)) := by
  classical
  let K:=esc^2/(4*eta*sigma)
  have hK : 0≤K:=by dsimp [K]; positivity
  have hpoint (j : Level J) :
      (if Allowed N J s.val j.val then C*(E+esc^2/(Real.sqrt (eta*(4*sigma/step hf j.val)))^2) else 0)≤
        C*(E+K*candidateWeight hf s j):=by
    by_cases hj : Allowed N J s.val j.val
    · simp only [hj,ite_true,candidateWeight]
      rw [source_tolerance_ratio heta hsigma (step_pos hhf j.val)]
    · simp only [hj,ite_false,candidateWeight,mul_zero,add_zero]
      exact mul_nonneg hC hE
  have H:=Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Level J))) => hpoint j)
  have hsum : (∑ j : Level J,C*(E+K*candidateWeight hf s j))=
      C*(((J+1:ℕ):ℝ)*E+K*∑ j : Level J,candidateWeight hf s j):=by
    simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←Finset.mul_sum]
    ring
  rw [hsum] at H
  refine H.trans ?_
  have hg:=sum_candidateWeight_le_twice_available (J:=J) hhf.le s
  have hk:=mul_le_mul_of_nonneg_left hg hK
  have hp:=mul_le_mul_of_nonneg_left (add_le_add_left hk (((J+1:ℕ):ℝ)*E)) hC
  convert hp using 1 <;> dsimp only [K] <;> ring

end SqrtDiffusion.CurrentUpper
