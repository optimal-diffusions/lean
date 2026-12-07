import SqrtDiffusion.Corrector.NovemberCanonicalReversion
import SqrtDiffusion.Probability.HellingerMap

/-! Source-facing stopped drift comparison with physical normalization
1/(2 eta), sufficient for the revised November exact-vs-clipped step. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November

variable {ι Ω Ξ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]
local notation "E" => EuclideanSpace ℝ ι
variable {h eta : ℝ} {hh : 0 ≤ h} {x : EuclideanSpace ℝ ι}
variable {f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
variable {G : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ξ)}
variable {P : Measure Ω} {Q : Measure Ξ}
variable {B X : Ω → VectorPath 0 h ι} {C Y : Ξ → VectorPath 0 h ι}

private theorem squaredHellinger_congr {α : Type*} [MeasurableSpace α]
    {P₁ P₂ Q₁ Q₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hp : P₁ = P₂) (hq : Q₁ = Q₂) :
    squaredHellinger P₁ Q₁ = squaredHellinger P₂ Q₂ := by
  subst P₂
  subst Q₂
  rfl

set_option maxHeartbeats 2000000 in
/-- The actual capped Hellinger comparison for relative-Borel physical
weak solutions, with the expectation under the first, chosen reference law.
Swap the laws for the other orientation. -/
theorem weakSolutions_capped_hellinger
    (heta : 0 < eta)
    (hfm : Measurable (fun p : Icc 0 h × E => f p.1 p.2))
    (hgm : Measurable (fun p : Icc 0 h × E => g p.1 p.2))
    (hf : IsLocallyBoundedDrift h f) (hg : IsLocallyBoundedDrift h g)
    (hP : IsWeakAdditiveSolution hh eta x f F P B X)
    (hQ : IsWeakAdditiveSolution hh eta x g G Q C Y) :
    let _ : IsProbabilityMeasure P := hP.brownian.probability
    let _ : IsProbabilityMeasure Q := hQ.brownian.probability
    squaredHellinger (P.map X) (Q.map Y) ≤ (9/2)*(∫ w,
      min 1 ((1/(2*eta))*pathDriftEnergyReal g f w) ∂P.map X) := by
  let : IsProbabilityMeasure P := hP.brownian.probability
  let : IsProbabilityMeasure Q := hQ.brownian.probability
  let f' := intervalDriftExtension (h := h) f
  let g' := intervalDriftExtension (h := h) g
  have hf' := hf.with_intervalDriftExtension
  have hg' := hg.with_intervalDriftExtension
  have hfm' := measurable_intervalDriftExtension f hfm
  have hgm' := measurable_intervalDriftExtension g hgm
  let P' := P.map (fun w => ((),normalizedWeakSolutionPath eta x X w))
  let Q' := Q.map (fun w => ((),normalizedWeakSolutionPath eta x Y w))
  let θ := canonicalDriftCoefficient (h := h) eta x f'
  let ξ := canonicalDriftCoefficient (h := h) eta x g'
  let φ := fun w : Unit × VectorPath 0 h ι => canonicalStatePath eta x w.2
  have hφ : Measurable φ := measurable_const.add (measurable_snd.const_smul (Real.sqrt (2*eta)))
  have hPm : P'.map φ = P.map X := by
    rw [Measure.map_map hφ (measurable_const.prodMk hP.measurable_normalizedPath)]
    congr 1
    funext w
    exact canonicalStatePath_normalized eta heta x X w
  have hQm : Q'.map φ = Q.map Y := by
    rw [Measure.map_map hφ (measurable_const.prodMk hQ.measurable_normalizedPath)]
    congr 1
    funext w
    exact canonicalStatePath_normalized eta heta x Y w
  have hP' := hP.with_intervalDriftExtension.canonical_filteredBrownian hh eta heta x f' hfm' hf'
  have hQ' := hQ.with_intervalDriftExtension.canonical_filteredBrownian hh eta heta x g' hgm' hg'
  let : IsProbabilityMeasure P' := hP'.probability
  let : IsProbabilityMeasure Q' := hQ'.probability
  have hs : (Real.sqrt (2*eta))^2 = 2*eta := Real.sq_sqrt (by positivity)
  let D := fun (t : Icc 0 h) (p : VectorPath 0 h ι) => g' t (p t)-f' t (p t)
  have hpoint (w : Unit × VectorPath 0 h ι) (u : ℝ) :
      ‖intervalZero (fun t w => ξ t w-θ t w) u w‖^2 =
        (1/(2*eta))*‖intervalZero D u (φ w)‖^2 := by
    by_cases hu : u ∈ Icc 0 h
    · simp only [intervalZero,hu,dite_true,ξ,θ,canonicalDriftCoefficient,φ,D,
        ← smul_sub,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_pow,inv_pow,hs]
      ring
    · simp only [intervalZero,hu,dite_false,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero]
  have hsq (w : Unit × VectorPath 0 h ι) : IntegrableOn
      (fun u => ‖intervalZero (fun t w => ξ t w-θ t w) u w‖^2) (Icc 0 h) := by
    simp_rw [hpoint]
    exact (integrable_physicalDriftDifference_sq g' f' hgm' hfm' hg' hf' (φ w)).const_mul _
  have hcap := canonical_capped_hellinger hh θ ξ
    (isProgressive_canonicalDriftCoefficient hh eta x f' hfm')
    (isProgressive_canonicalDriftCoefficient hh eta x g' hgm')
    (integrable_canonicalDriftCoefficient hh eta x f' hfm' hf')
    (integrable_canonicalDriftCoefficient hh eta x g' hgm' hg')
    (canonicalDriftLocalBound hh eta heta x f' hf')
    (canonicalDriftLocalBound hh eta heta x g' hg') hsq P' Q' hP' hQ'
  have he (w : Unit × VectorPath 0 h ι) :
      filteredFieldEnergy (a := 0) (b := h) (intervalZero (fun t w => ξ t w-θ t w)) w =
        (1/(2*eta))*pathDriftEnergyReal g f (φ w) := by
    unfold filteredFieldEnergy
    simp_rw [hpoint]
    rw [integral_const_mul]
    change (1/(2*eta))*pathDriftEnergyReal g' f' (φ w) = _
    rw [pathDriftEnergyReal_intervalDriftExtension g f]
  let loss := fun w : VectorPath 0 h ι => min 1 ((1/(2*eta))*pathDriftEnergyReal g f w)
  have hloss : Measurable loss := measurable_const.min
    (measurable_const.mul (by
      unfold pathDriftEnergyReal
      have heval : Measurable (fun p : Icc 0 h × VectorPath 0 h ι => p.2 p.1) :=
        continuous_eval.measurable.comp (measurable_snd.prodMk measurable_fst)
      have hj := measurable_fst.prodMk heval
      exact ((measurable_intervalZero _ ((hgm.comp hj).sub (hfm.comp hj))).norm.pow_const 2).stronglyMeasurable.integral_prod_left.measurable))
  have hm : (∫ w, loss (φ w) ∂P') = ∫ w, loss w ∂P.map X := by
    rw [← hPm, integral_map hφ.aemeasurable hloss.aestronglyMeasurable]
  have hspos : 0 < Real.sqrt (2*eta) := Real.sqrt_pos.2 (by positivity)
  let Symm := fun w : VectorPath 0 h ι => ((),normalizedWeakSolutionPath eta x id w)
  let e : (Unit × VectorPath 0 h ι) ≃ᵐ VectorPath 0 h ι :=
    { toFun := φ
      invFun := Symm
      left_inv := by
        rintro ⟨⟨⟩,w⟩
        apply Prod.ext
        · rfl
        · change (Real.sqrt (2*eta))⁻¹ •
            ((ContinuousMap.const _ x + Real.sqrt (2*eta) • w) - ContinuousMap.const _ x) = w
          rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hspos.ne', one_smul]
      right_inv := canonicalStatePath_normalized eta heta x id
      measurable_toFun := hφ
      measurable_invFun := measurable_const.prodMk
        ((measurable_id.sub measurable_const).const_smul ((Real.sqrt (2*eta))⁻¹)) }
  have hEmbed : MeasurableEmbedding φ := e.measurableEmbedding
  have hhContr := squaredHellinger_map P' Q' hEmbed
  have hhPhys := (squaredHellinger_congr hPm hQm).symm.trans hhContr
  simp_rw [he] at hcap
  change squaredHellinger P' Q' ≤ (9/2)*(∫ w, loss (φ w) ∂P') at hcap
  rw [hm] at hcap
  exact hhPhys.le.trans hcap

end SqrtDiffusion.Corrector.November
