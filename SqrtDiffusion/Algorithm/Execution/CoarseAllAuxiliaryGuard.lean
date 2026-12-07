import SqrtDiffusion.Algorithm.Execution.CoarseAllAuxiliaryCoefficient

/-! # Original derivative DCT coefficients for every old certified row
The panel-local holomorphic supplier is derived from G_m; no decay callback is assumed. -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Fixed-ellipse decay pays the actual source-scaled auxiliary derivative. -/
theorem coarseAllAuxiliary_frobenius_guard (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J) :
    Real.sqrt (clmFrobeniusSq (coarseAuxPerturbationDeriv prior hJ s h Cstar (k0,a) (z w)))≤1/2 ∧
    clmFrobeniusSq (coarseAuxPerturbationDeriv prior hJ s h Cstar (k0,a) (z w))≤1/4 := by
  have hcoef := coarseAuxiliaryCoefficientDerivative_prefix prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a.1.1 a.1.2
  have hscale : ‖hullAuxSign a.2*(Cstar*h*(J:ℝ)^2*(26/25:ℝ)^a.1.2.val)‖=
      Cstar*h*(J:ℝ)^2*(26/25:ℝ)^a.1.2.val := by
    cases a.2 <;> simp [hullAuxSign,Real.norm_eq_abs,
      abs_of_nonneg p.auxiliary_nonneg,abs_of_pos p.step_pos]
  have hhalf : Real.sqrt (clmFrobeniusSq
      (coarseAuxPerturbationDeriv prior hJ s h Cstar (k0,a) (z w)))≤1/2 := by
    rw [← norm_clmComplexEuclidean,coarseAuxPerturbationDeriv_eq_coefficient,map_smul,
      norm_smul,hscale,norm_clmComplexEuclidean]
    calc
      _ = (Cstar*h*(J:ℝ)^2)*((26/25:ℝ)^a.1.2.val*Real.sqrt
          (clmFrobeniusSq (coarsePotentialCoefficientDeriv prior hJ s h k0 (z w) a.1.1 a.1.2))) := by ring
      _ ≤ (Cstar*h*(J:ℝ)^2)*(1080000*L) := mul_le_mul_of_nonneg_left hcoef (by
        have := p.auxiliary_nonneg; have := p.step_pos; positivity)
      _ ≤ 1/2 := by convert p.firstAuxiliary_derivative_margin using 1; ring
  have hs := Real.sq_sqrt (show 0≤clmFrobeniusSq
    (coarseAuxPerturbationDeriv prior hJ s h Cstar (k0,a) (z w)) from frobeniusSq_nonneg _)
  have hn := Real.sqrt_nonneg (clmFrobeniusSq (coarseAuxPerturbationDeriv prior hJ s h Cstar (k0,a) (z w)))
  exact ⟨hhalf,by nlinarith⟩

end SqrtDiffusion.Algorithm.Execution
