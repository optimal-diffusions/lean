import SqrtDiffusion.Predictor.PanelLocalAnalyticIntegral
import SqrtDiffusion.Predictor.HullGeometry

/-! # Exact complex integrated-basis expansion of the original nodal operator -/
noncomputable section
namespace SqrtDiffusion.Predictor
open scoped BigOperators
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem directCoarseNodalIntegralC_eq_sum_basis {N : ℕ} (hN : 0<N) (s : ℝ) {h : ℝ} (hh : 0<h)
    (v : Fin (N+1) → Fin (N+1) → V) (q : Fin (N+1)) (u : ℂ) :
    directCoarseNodalIntegralC hN s h v q u =
      ∑ j : Fin (N+1),∑ r : Fin (N+1), integratedChebyshevBasis (N+1) s h q j r u •
        lobattoChebyshevCoefficient N (v j) r := by
  have hprefix : directCoarseIntegralPrefix (by omega : 2≤N+1) s h v q =
      ∑ k : Fin (N+1), if k<q then ∑ r : Fin (N+1),
        (((directPanelAntiderivative (N+1) s h k r).eval (directCoarseEndpoint (N+1) s h k.succ):ℝ):ℂ) •
          lobattoChebyshevCoefficient N (v k) r else 0 := by
    unfold directCoarseIntegralPrefix primitivePrefix
    apply Finset.sum_congr rfl
    intro k _
    split_ifs
    · rw [directCoarsePanelPrimitive_self,sub_zero]
      unfold directCoarsePanelPrimitive
      rw [integratedLobatto_eq_integratedChebyshev hN
        (sub_pos.mp (directCoarsePanel_width_pos (N+1) s hh k))]
      simp only [integratedChebyshev,Complex.coe_smul]
      rfl
    · rfl
  have hterm (k : Fin (N+1)) :
      (∑ r : Fin (N+1),integratedChebyshevBasis (N+1) s h q k r u • lobattoChebyshevCoefficient N (v k) r)=
      (if k<q then ∑ r : Fin (N+1),
        (((directPanelAntiderivative (N+1) s h k r).eval (directCoarseEndpoint (N+1) s h k.succ):ℝ):ℂ) •
          lobattoChebyshevCoefficient N (v k) r else 0)+
      (if k=q then ∑ r : Fin (N+1),
        ((directPanelAntiderivative (N+1) s h k r).map (algebraMap ℝ ℂ)).eval u •
          lobattoChebyshevCoefficient N (v k) r else 0) := by
    unfold integratedChebyshevBasis
    by_cases h₁ : k<q
    · simp [h₁,ne_of_lt h₁]
    · by_cases h₂ : k=q
      · subst h₂; simp
      · simp [h₁,h₂]
  rw [Finset.sum_congr rfl (fun k _ => hterm k),Finset.sum_add_distrib,← hprefix]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

end SqrtDiffusion.Predictor
