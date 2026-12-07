import SqrtDiffusion.Posterior.ForwardMoments

/-! The common radial cutoff already required by the predictor also
dominates the starting-posterior cutoff needed at unit dissipation. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Posterior

theorem paper_corrector_unit_cut_from_shared_radius
    {c Kt k₀ a rL D : ℝ} (hc : 0 < c) (hk : 0 ≤ k₀) (hD : 0 ≤ D)
    (hTube : forwardMomentsConst c*(k₀+2*a^2) ≤ Kt)
    (hCut : 8*((17+forwardMomentsExp c)*Kt)/(forwardMomentsExp c/6) ≤ rL^2) :
    8*(k₀*D)/c ≤ (rL*Real.sqrt D)^2 := by
  let u := forwardMomentsExp c
  have hu : 0 < u := forwardMomentsExp_pos hc
  have huc : u/6 ≤ c := by
    have H := forwardMomentsStartExp_le_quarter c
    dsimp only [u,forwardMomentsExp]
    linarith only [H,hc]
  have hF : 1 ≤ forwardMomentsConst c := by
    unfold forwardMomentsConst
    exact (by linarith only [forwardMomentsStartConst_two_le c] : 1 ≤ 3*forwardMomentsStartConst c+1).trans
      (le_max_left _ _)
  have hKt : k₀ ≤ Kt := by
    calc
      _ ≤ 1*(k₀+2*a^2) := by linarith only [sq_nonneg a]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hF (by positivity)).trans hTube
  have hTop : 8*k₀ ≤ 8*((17+u)*Kt) := by
    have hKt0 : 0 ≤ Kt := hk.trans hKt
    nlinarith only [hKt,mul_le_mul_of_nonneg_right (show 1 ≤ 17+u by linarith) hKt0]
  have hR : 8*k₀/c ≤ rL^2 :=
    ((div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < u/6) huc).trans
      (div_le_div_of_nonneg_right hTop (by positivity))).trans hCut
  rw [mul_pow,Real.sq_sqrt hD,show 8*(k₀*D)/c = (8*k₀/c)*D by ring]
  exact mul_le_mul_of_nonneg_right hR hD

end SqrtDiffusion.NovemberGridPadding.SinglePath
