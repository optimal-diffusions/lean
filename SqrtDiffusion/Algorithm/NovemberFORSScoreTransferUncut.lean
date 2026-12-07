import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferPhysical
import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLPaid

/-! Exact identification of the real uncut accepted-row law with the
Gaussian law tilted by the expected clipped weight. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory ProbabilityTheory SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Simulation CCDR
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem physicalFORSPotential_eq_expectedMark (u τ : ℝ)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (g D x : V) :
    physicalFORSPotential 1 u τ score g D x =
      2*(expectedMark (factorLaw d) (physicalFORSWeight 1 u τ score g D) x : ℝ)-1 := by
  let w := physicalFORSWeight 1 u τ score g D
  have hw := physicalFORSWeight_measurable 1 u τ score hs g D
  have hb := physicalFORSWeight_mem 1 u τ (by norm_num) score g D
  have hm : Measurable (w x) := hw.of_uncurry_left
  have hi := fors_integrable_of_bound (factorLaw d) hm (b:=1)
    (fun z => by rw [abs_of_nonneg (hb x z).1]; exact (hb x z).2)
  change (∫ z, (2*(1:ℝ)*w x z-1) ∂factorLaw d) = _
  rw [expectedMark_spec _ _ hb,integral_sub (hi.const_mul _) (integrable_const (1:ℝ)),
    integral_const_mul,integral_const,probReal_univ,one_smul,mul_one]

/-- This uses the actual Poisson gate and therefore relates the analytic
tilt to the very same center, hot response, and queried weights as the cap. -/
theorem uncutPhysicalFORSRow_eq_tilted (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (t : ℝ × ℝ) (y : V) :
    uncutPhysicalFORSRow score t y = (CCDR.forsGaussian (implementedCenter score t y)
      (pairVariance t.1 t.2)).tilted (physicalFORSPotential 1 t.2 (pairVariance t.1 t.2) score
        (implementedCenter score t y) (implementedHotDenoiser score t y)) := by
  let τ := pairVariance t.1 t.2
  let g := implementedCenter score t y
  let D := implementedHotDenoiser score t y
  let q := implementedProposal score t y
  let w := implementedWeight score t y
  let h := physicalFORSPotential 1 t.2 τ score g D
  let e := fun x => Real.exp (h x-1)
  let Z := ∫ x, e x ∂q
  let Z₀ := ∫ x,Real.exp (h x) ∂q
  let R := factorLaw d
  let S := q.prod (countSeedLaw R)
  have hm : Measurable h := physicalFORSPotential_measurable 1 t.2 τ (by norm_num) score hs g D
  have hb (x : V) : |h x|≤1 := physicalFORSPotential_abs_le 1 t.2 τ (by norm_num) score hs g D x
  have he : Measurable e := (hm.sub measurable_const).exp
  have h0I : Integrable (fun x => Real.exp (h x)) q :=
    CCDR.fors_integrable_exp_of_bound q hm (fun x => (abs_le.mp (hb x)).2)
  have heI : Integrable e q :=
    CCDR.fors_integrable_exp_of_bound q (hm.sub measurable_const)
      (fun x => sub_nonpos.mpr (abs_le.mp (hb x)).2)
  have hZ : 0 < Z := integral_exp_pos heI
  have hZ₀ : 0 < Z₀ := integral_exp_pos h0I
  have hraw : singleAccepted S (uncutAccept w) (Prod.fst : V × CountSeed (FactorTape d) → V) =
      q.withDensity (fun x => ENNReal.ofReal (e x)) := by
    rw [raw_attempt_exact q R w
      (physicalFORSWeight_measurable 1 t.2 τ score hs g D)
      (physicalFORSWeight_mem 1 t.2 τ (by norm_num) score g D), poissonAccepted]
    congr 1
    funext x
    congr 1
    change Real.exp (-2+2*(expectedMark R w x : ℝ)) = Real.exp (h x-1)
    have hE : h x = 2*(expectedMark R w x : ℝ)-1 :=
      physicalFORSPotential_eq_expectedMark t.2 τ score hs g D x
    rw [hE]
    change Real.exp (-2+2*(expectedMark R w x : ℝ)) =
      Real.exp (2*(expectedMark R w x : ℝ)-1-1)
    congr 1
    ring
  have hmass : q.withDensity (fun x => ENNReal.ofReal (e x)) Set.univ=ENNReal.ofReal Z := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal heI (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)]
  have hzrel : Z = Real.exp (-1)*Z₀ := by
    dsimp only [Z,Z₀,e]
    simp_rw [Real.exp_sub,div_eq_mul_inv,←Real.exp_neg,mul_comm (Real.exp (h _)),integral_const_mul]
  change normalizedAccepted S (uncutAccept w) (Prod.fst : V × CountSeed (FactorTape d) → V) = q.tilted h
  rw [normalizedAccepted,←singleAccepted_univ S (uncutAccept w) Prod.fst measurable_fst,hraw,hmass,
    ←withDensity_smul _ he.ennreal_ofReal,Measure.tilted]
  congr 1
  funext x
  change (ENNReal.ofReal Z)⁻¹*ENNReal.ofReal (e x) =
    ENNReal.ofReal (Real.exp (h x)/Z₀)
  rw [mul_comm,←div_eq_mul_inv,←ENNReal.ofReal_div_of_pos hZ]
  congr 1
  dsimp only [e]
  rw [hzrel, show Real.exp (h x-1)=Real.exp (-1)*Real.exp (h x) by
    rw [←Real.exp_add]; congr 1; ring]
  field_simp [hZ₀.ne', (Real.exp_pos (-1)).ne']

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
