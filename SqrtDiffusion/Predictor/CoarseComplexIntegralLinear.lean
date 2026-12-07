import SqrtDiffusion.Predictor.PanelLocalAnalyticIntegral

/-! Finite linearity of the actual complex coarse integral. -/
noncomputable section
namespace SqrtDiffusion.Predictor
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {J : ℕ}

/-- Subtraction commutes with the literal finite complex nodal operator. -/
theorem coarseNodalIntegralC_sub (hJ : 2≤J) (s : ℝ) {h : ℝ} (hh : 0<h)
    (v w : Fin J → Fin J → V) (q : Fin J) (u : ℂ) :
    coarseNodalIntegralC hJ s h (v-w) q u=
      coarseNodalIntegralC hJ s h v q u-coarseNodalIntegralC hJ s h w q u := by
  obtain ⟨N,rfl⟩ : ∃ N,J=N+1 := ⟨J-1,by omega⟩
  have hN : 0<N := by omega
  simp only [coarseNodalIntegralC,Fin.cast_eq_self]
  rw [directCoarseNodalIntegralC_eq_sum hN s hh,directCoarseNodalIntegralC_eq_sum hN s hh,
    directCoarseNodalIntegralC_eq_sum hN s hh,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hs := congrFun ((lobattoChebyshevCoefficientLinear (E := V) N).map_sub (v j) (w j)) r
  simp only [lobattoChebyshevCoefficientLinear,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply] at hs
  change directIntegratedChebyshevBasis N s h q j r u • lobattoChebyshevCoefficient N (v j-w j) r =
    directIntegratedChebyshevBasis N s h q j r u • lobattoChebyshevCoefficient N (v j) r-
      directIntegratedChebyshevBasis N s h q j r u • lobattoChebyshevCoefficient N (w j) r
  rw [hs,smul_sub]

end SqrtDiffusion.Predictor
