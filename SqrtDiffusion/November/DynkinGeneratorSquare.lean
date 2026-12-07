import SqrtDiffusion.November.ReverseSpacetimeDynkin
import Mathlib.Analysis.Calculus.FDeriv.Mul

open MeasureTheory Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "X" => ℝ × E

def dynkinEnergy (η : ℝ) (φ : X → ℝ) (p : X) : ℝ :=
  2*η*∑ i, (fderiv ℝ φ p (0,EuclideanSpace.basisFun ι ℝ i))^2

theorem spacetimeGenerator_square (π₀ : Measure E) [IsProbabilityMeasure π₀] (η : ℝ)
    (φ : X → ℝ) (hf : ContDiff ℝ 2 φ) (p : X) :
    spacetimeGenerator π₀ η (fun x ↦ (φ x)^2) p = 2*φ p*spacetimeGenerator π₀ η φ p+dynkinEnergy η φ p := by
  let L := fderiv ℝ φ
  have hf' y := (hf.differentiable (by norm_num) y).hasFDerivAt
  have hL : ContDiff ℝ 1 L := hf.fderiv_right (by norm_num)
  have eq : fderiv ℝ (fun x ↦ (φ x)^2) = fun x ↦ (2*φ x) • L x := by
    funext x
    simp only [pow_two,fderiv_fun_mul (hf' x).differentiableAt (hf' x).differentiableAt]
    rw [two_mul,add_smul]
  have dd := (((hf' p).const_mul 2).smul ((hL.differentiable one_ne_zero p).hasFDerivAt)).fderiv
  have hess (e : X) : fderiv ℝ (fderiv ℝ (fun x ↦ (φ x)^2)) p e e =
      2*φ p*fderiv ℝ L p e e+2*(L p e)^2 := by
    rw [eq]
    rw [show fderiv ℝ (fun x ↦ (2*φ x) • L x) p = _ from dd]
    simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
    change 2*φ p*(fderiv ℝ L p e e)+(2*L p e)*(L p e)=_
    ring
  unfold spacetimeGenerator dynkinEnergy
  simp_rw [hess,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [eq]
  simp only [smul_apply,smul_eq_mul]
  dsimp only [L]
  ring

theorem spacetimeGenerator_continuous_compact (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (η : ℝ) (φ : X → ℝ) (hf : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Continuous (spacetimeGenerator π₀ η φ) ∧ HasCompactSupport (spacetimeGenerator π₀ η φ) := by
  have h := regularDynkinTest_of_compact π₀ h₂ η φ hf hc
  refine ⟨spacetimeGenerator_eq π₀ η φ hf ▸ ?_,hc.mono' ?_⟩
  · exact h.continuous_time.add (h.continuous_frozen.comp (continuous_fst.prodMk continuous_id))
  · intro p hp
    by_contra hx
    have h1 := fderiv_of_notMem_tsupport ℝ hx
    have h2 := fderiv_of_notMem_tsupport ℝ (fun hh ↦ hx (tsupport_fderiv_subset (f := φ) ℝ hh))
    apply hp
    simp [spacetimeGenerator,h1,h2]

end SqrtDiffusion.November
