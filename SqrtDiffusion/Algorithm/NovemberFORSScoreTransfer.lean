import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferSamePotential
import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferGaussian

/-! Pointwise entropy transfer for the exact bounded Gaussian tilts in
Chen--Chewi--Daskalakis--Rakhlin, arXiv:2602.01338v2, Appendix F.3.
The common variance is physical, not a normalized time step. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal
namespace SqrtDiffusion.Simulation.CCDR
variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

set_option maxHeartbeats 2500000 in
/-- If the incoming forward KL is finite, the destination forward KL is
also finite. The quantitative statement keeps the separate potential
and mean-shift constants; no additive constant for clipping appears. -/
theorem fors_kl_gaussian_tilt_transfer_finite
    (P : Measure V) [IsProbabilityMeasure P]
    (m₀ m₁ : V) {τ : ℝ} (hτ : 0<τ)
    (h₀ h₁ : V → ℝ) (hm₀ : Measurable h₀) (hm₁ : Measurable h₁)
    {B : ℝ} (hB : 0≤B) (hb₀ : ∀ x, |h₀ x|≤B) (hb₁ : ∀ x, |h₁ x|≤B)
    (hfin : klDiv P ((forsGaussian m₀ τ).tilted h₀) ≠ ∞) :
    let ν₀ := (forsGaussian m₀ τ).tilted h₀
    let ν₁ := (forsGaussian m₁ τ).tilted h₁
    klDiv P ν₁ ≠ ∞ ∧
      (klDiv P ν₁).toReal ≤ 4*(klDiv P ν₀).toReal+
        4*Real.exp (2*B)*(∫ x,(h₁ x-h₀ x)^2 ∂ν₀) + Real.exp (4*B)*(‖m₀-m₁‖^2/τ) := by
  intro ν₀ ν₁
  let G₀ := forsGaussian m₀ τ
  let G₁ := forsGaussian m₁ τ
  let R := G₀.tilted h₁
  let u := h₁-h₀
  let r := forsGaussianShiftWeight m₀ m₁ τ
  have hu : Measurable u := hm₁.sub hm₀
  have hub (x : V) : |u x|≤2*B := by
    change |h₁ x-h₀ x| ≤ 2*B
    exact (abs_sub _ _).trans ((add_le_add (hb₁ x) (hb₀ x)).trans_eq (two_mul B).symm)
  have h₀I := fors_integrable_exp_of_bound G₀ hm₀ (fun x => (abs_le.mp (hb₀ x)).2)
  let : IsProbabilityMeasure ν₀ := isProbabilityMeasure_tilted h₀I
  have hfun : h₀+u=h₁ := by
    dsimp only [u]
    abel
  have ht : ν₀.tilted u = R := by
    change (G₀.tilted h₀).tilted u = G₀.tilted h₁
    rw [tilted_tilted h₀I, hfun]
  obtain ⟨hRfin,hR⟩ := fors_kl_bounded_tilt P ν₀ u hu (by positivity) hub hfin
  rw [ht] at hRfin hR
  have hf : G₀ = G₁.withDensity (fun x => ENNReal.ofReal (r x)) :=
    forsGaussian_eq_withDensity_shift m₀ m₁ hτ
  have hr := forsGaussianShiftWeight_measurable m₀ m₁ τ
  have hr0 (x : V) : 0≤r x := (forsGaussianShiftWeight_pos m₀ m₁ τ x).le
  have hMr := integrable_forsGaussianShiftWeight_sq m₀ m₁ hτ
  have hMeq := integral_forsGaussianShiftWeight_sq m₀ m₁ hτ
  have hD : 0≤‖m₀-m₁‖^2/τ := by positivity
  obtain ⟨hfin₁,hν₁⟩ := fors_kl_shared_bounded_potential_shift P G₀ G₁ r hr hr0
    hf hMr hD hMeq.le h₁ hm₁ hB hb₁ hRfin
  have hR' : (klDiv P R).toReal ≤
      2*(klDiv P ν₀).toReal+2*Real.exp (2*B)*(∫ x,(h₁ x-h₀ x)^2 ∂ν₀) := hR
  exact ⟨hfin₁,by linarith only [hν₁,hR']⟩

set_option maxHeartbeats 2300000 in
/-- The pointwise claim preceding Proposition F.2, for every input measure.
The extended-real formulation also covers infinite input KL and preserves
the source's stated common coefficient `8 exp(4B)`. -/
theorem fors_kl_gaussian_tilt_transfer
    (P : Measure V) [IsProbabilityMeasure P]
    (m₀ m₁ : V) {τ : ℝ} (hτ : 0<τ)
    (h₀ h₁ : V → ℝ) (hm₀ : Measurable h₀) (hm₁ : Measurable h₁)
    {B : ℝ} (hB : 0≤B) (hb₀ : ∀ x, |h₀ x|≤B) (hb₁ : ∀ x, |h₁ x|≤B) :
    let ν₀ := (forsGaussian m₀ τ).tilted h₀
    let ν₁ := (forsGaussian m₁ τ).tilted h₁
    klDiv P ν₁ ≤ ENNReal.ofReal (8*Real.exp (4*B))*
      (klDiv P ν₀+ENNReal.ofReal (∫ x,(h₁ x-h₀ x)^2 ∂ν₀)+
        ENNReal.ofReal (‖m₀-m₁‖^2/τ)) := by
  intro ν₀ ν₁
  let C := 8*Real.exp (4*B)
  have hC0 : 0<C := by dsimp only [C]; positivity
  by_cases hf : klDiv P ν₀ = ∞
  · have hne : ENNReal.ofReal C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hC0
    simp only [hf, top_add]
    change klDiv P ν₁ ≤ ENNReal.ofReal C*∞
    rw [ENNReal.mul_top hne]
    exact le_top
  let U := ∫ x,(h₁ x-h₀ x)^2 ∂ν₀
  let D := ‖m₀-m₁‖^2/τ
  have hU : 0≤U := integral_nonneg (fun _ => sq_nonneg _)
  have hD : 0≤D := by dsimp only [D]; positivity
  have hK : 0≤(klDiv P ν₀).toReal := ENNReal.toReal_nonneg
  have hE : 1 ≤ Real.exp (4*B) := Real.one_le_exp (by positivity)
  have hE' : Real.exp (2*B) ≤ Real.exp (4*B) := Real.exp_le_exp.mpr (by linarith only [hB])
  obtain ⟨hf1,h⟩ := fors_kl_gaussian_tilt_transfer_finite P m₀ m₁ hτ h₀ h₁ hm₀ hm₁ hB hb₀ hb₁ hf
  change (klDiv P ν₁).toReal ≤ 4*(klDiv P ν₀).toReal+4*Real.exp (2*B)*U+Real.exp (4*B)*D at h
  have hCK : 4 ≤ C := by dsimp only [C]; linarith only [hE]
  have hCU : 4*Real.exp (2*B) ≤ C := by dsimp only [C]; linarith only [hE,hE']
  have hCD : Real.exp (4*B) ≤ C := by dsimp only [C]; linarith only [hE]
  have H : (klDiv P ν₁).toReal ≤ C*((klDiv P ν₀).toReal+U+D) := by
    calc
      _ ≤ _ := h
      _ ≤ C*(klDiv P ν₀).toReal+C*U+C*D := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hCK hK) (mul_le_mul_of_nonneg_right hCU hU))
        (mul_le_mul_of_nonneg_right hCD hD)
      _ = _ := by ring
  change klDiv P ν₁ ≤ ENNReal.ofReal C*(klDiv P ν₀+ENNReal.ofReal U+ENNReal.ofReal D)
  rw [←ENNReal.ofReal_toReal hf1,←ENNReal.ofReal_toReal hf,
    ←ENNReal.ofReal_add hK hU, ←ENNReal.ofReal_add (add_nonneg hK hU) hD,←ENNReal.ofReal_mul hC0.le]
  exact ENNReal.ofReal_le_ofReal H

end SqrtDiffusion.Simulation.CCDR
