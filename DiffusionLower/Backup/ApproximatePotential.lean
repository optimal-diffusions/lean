import DiffusionLower.Backup.IdealAuxiliary
import DiffusionLower.Backup.ClippingMean
import DiffusionLower.Backup.GaussianTiltComparison
import SqrtDiffusion.Probability.TotalVariationDensity
import DiffusionLower.Backup.IdealSeed

/-!
# Approximate physical potential and bounded auxiliary-center change

The finer source-dependencies Section 15 interface passed independent review
by `backup_reuse` and coordinator release on 2026-10-17. Bounded measurable
tests of genuine Gaussian mean shifts require no smoothness of the score.
-/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
namespace DiffusionLower.Backup

theorem abs_integral_sub_le_bounded_tv {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (_hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B) :
    |(∫ x, f x ∂P)-(∫ x, f x ∂Q)| ≤
      2*B*SqrtDiffusion.totalVariationDistance P Q := by
  let ρ := P+Q
  have hP : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hiP := (integrable_toReal_rnDeriv_mul_iff hP).mpr (integrable_of_abs_bounded P hf hb)
  have hiQ := (integrable_toReal_rnDeriv_mul_iff hQ).mpr (integrable_of_abs_bounded Q hf hb)
  let D : Ω → ℝ := fun x => (P.rnDeriv ρ x).toReal-(Q.rnDeriv ρ x).toReal
  have hiD : Integrable D ρ :=
    (SqrtDiffusion.Probability.integrable_toReal_rnDeriv ρ P).sub
      (SqrtDiffusion.Probability.integrable_toReal_rnDeriv ρ Q)
  have hi : Integrable (fun x => D x*f x) ρ := by
    convert hiP.sub hiQ using 1
    funext x
    simp only [D,Pi.sub_apply]
    ring
  have he : (∫ x, f x ∂P)-(∫ x, f x ∂Q) = ∫ x, D x*f x ∂ρ := by
    rw [← integral_toReal_rnDeriv_mul hP,← integral_toReal_rnDeriv_mul hQ,
      ← integral_sub hiP hiQ]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by dsimp [D]; ring
  rw [he]
  calc
    _ ≤ ∫ x, |D x*f x| ∂ρ := abs_integral_le_integral_abs
    _ ≤ ∫ x, B*|D x| ∂ρ := by
      apply integral_mono hi.abs (hiD.abs.const_mul B)
      intro x
      dsimp only
      rw [abs_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
    _ = _ := by
      rw [integral_const_mul,SqrtDiffusion.totalVariationDistance_eq_integral_abs P Q ρ hP hQ]
      dsimp [D]
      ring

variable {d : ℕ}

/-- A common independent seed is averaged before comparing the actual Gaussian means. -/
theorem bounded_test_gaussian_mean_sq {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] (m0 m1 : Euc d) {v B : ℝ}
    (hv : 0 < v) (hB : 0 ≤ B) {F : Euc d × A → ℝ}
    (hF : Measurable F) (hb : ∀ p, |F p| ≤ B) :
    |(∫ p, F p ∂(arcGaussian m1 (v/2)).prod ν)-
      (∫ p, F p ∂(arcGaussian m0 (v/2)).prod ν)|^2 ≤
        8*B^2*‖m1-m0‖^2/v := by
  let f : Euc d → ℝ := fun x => ∫ a, F (x,a) ∂ν
  have hfm : Measurable f := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hfb (x : Euc d) : |f x| ≤ B := by
    calc
      _ ≤ ∫ a, |F (x,a)| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _ : A, B ∂ν := integral_mono
        (integrable_of_abs_bounded ν (hF.comp (measurable_const.prodMk measurable_id))
          (fun a => hb (x,a))).abs (integrable_const B) (fun a => hb (x,a))
      _ = B := by simp
  have hi (m : Euc d) : Integrable F ((arcGaussian m (v/2)).prod ν) :=
    integrable_of_abs_bounded _ hF hb
  rw [integral_prod _ (hi m1),integral_prod _ (hi m0)]
  have htest := abs_integral_sub_le_bounded_tv (arcGaussian m1 (v/2))
    (arcGaussian m0 (v/2)) hfm hB hfb
  have hac := (arcGaussian_mutually_ac m1 m0 (by positivity : 0 < v/2)).1
  have hA : 0 ≤ 2*‖m1-m0‖^2/v := by positivity
  have hRN : rnSquare (arcGaussian m1 (v/2)) (arcGaussian m0 (v/2)) ≤
      ENNReal.ofReal (Real.exp (2*‖m1-m0‖^2/v)) := by
    rw [arcGaussian_rnSquare m1 m0 (by positivity)]
    have he : ‖m1-m0‖^2/(v/2) = 2*‖m1-m0‖^2/v := by ring
    rw [he]
  have hKL := SqrtDiffusion.Algorithm.V3KL.klDiv_le_two_mul_add_of_rnSquare_le
    (arcGaussian m1 (v/2)) (arcGaussian m1 (v/2)) (arcGaussian m0 (v/2))
    0 (2*‖m1-m0‖^2/v) (by simp) (by simp) hac hRN
  simp only [mul_zero,zero_add] at hKL
  have htv := (SqrtDiffusion.ofReal_totalVariationDistance_sq_le_klDiv
    (arcGaussian m1 (v/2)) (arcGaussian m0 (v/2))).trans hKL
  have htv' := (ENNReal.ofReal_le_ofReal_iff hA).mp htv
  have hnonneg := SqrtDiffusion.totalVariationDistance_nonneg
    (arcGaussian m1 (v/2)) (arcGaussian m0 (v/2))
  have hsq := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 2*B*
    SqrtDiffusion.totalVariationDistance (arcGaussian m1 (v/2)) (arcGaussian m0 (v/2)) by positivity)).mpr htest
  rw [sq_abs] at hsq
  have hmul := mul_le_mul_of_nonneg_left htv' (show 0 ≤ 4*B^2 by positivity)
  change |(∫ x, f x ∂arcGaussian m1 (v/2))-(∫ x, f x ∂arcGaussian m0 (v/2))|^2 ≤ _
  rw [sq_abs]
  have he : 4*B^2*(2*‖m1-m0‖^2/v) = 8*B^2*‖m1-m0‖^2/v := by ring
  rw [he] at hmul
  nlinarith

def approxPhysicalMean (f : Query d → Euc d) (t : ℝ) (x : Euc d) : Euc d :=
  x+t • f (t,x)

theorem measurable_approxPhysicalMean {f : Query d → Euc d} (hf : Measurable f) (t : ℝ) :
    Measurable (approxPhysicalMean f t) :=
  measurable_id.add ((hf.comp (measurable_const.prodMk measurable_id)).const_smul t)

def approxClippedWeight (f : Query d → Euc d) (t delta B : ℝ) (y : Euc d)
    (r : ℝ) (p : Euc d × (Euc d × Euc d)) : ℝ :=
  ClippingMean.clip B (t⁻¹*⟪gaussianArcVelocity r p,
    approxPhysicalMean f t (gaussianArc r p)-approxPhysicalMean f (t+delta) y⟫)

theorem measurable_approxClippedWeight {f : Query d → Euc d} (hf : Measurable f)
    (t delta B : ℝ) : Measurable (fun p : Euc d × (ℝ × (Euc d × (Euc d × Euc d))) =>
      approxClippedWeight f t delta B p.1 p.2.1 p.2.2) := by
  have ha : Measurable (fun p : Euc d × (ℝ × (Euc d × (Euc d × Euc d))) =>
      gaussianArc p.2.1 p.2.2) := by
    unfold gaussianArc arcA arcB arcTheta
    fun_prop
  have hv : Measurable (fun p : Euc d × (ℝ × (Euc d × (Euc d × Euc d))) =>
      gaussianArcVelocity p.2.1 p.2.2) := by
    unfold gaussianArcVelocity arcADot arcBDot arcTheta
    fun_prop
  exact (ClippingMean.measurable_clip B).comp (measurable_const.mul
    (hv.inner (((measurable_approxPhysicalMean hf t).comp ha).sub
      ((measurable_approxPhysicalMean hf (t+delta)).comp measurable_fst))))

theorem approxClippedWeight_abs_le (f : Query d → Euc d) (t delta : ℝ) {B : ℝ}
    (hB : 0 ≤ B) (y : Euc d) (r : ℝ) (p : Euc d × (Euc d × Euc d)) :
    |approxClippedWeight f t delta B y r p| ≤ B := ClippingMean.abs_clip_le hB

theorem measurable_approxClippedWeight_comp {Ω : Type*} [MeasurableSpace Ω]
    {f : Query d → Euc d} (hf : Measurable f) (t delta B : ℝ)
    {y : Ω → Euc d} {r : Ω → ℝ} {p : Ω → Euc d × (Euc d × Euc d)}
    (hy : Measurable y) (hr : Measurable r) (hp : Measurable p) :
    Measurable (fun ω => approxClippedWeight f t delta B (y ω) (r ω) (p ω)) := by
  have ha : Measurable (fun ω => gaussianArc (r ω) (p ω)) := by
    unfold gaussianArc arcA arcB arcTheta
    fun_prop
  have hv : Measurable (fun ω => gaussianArcVelocity (r ω) (p ω)) := by
    unfold gaussianArcVelocity arcADot arcBDot arcTheta
    fun_prop
  exact (ClippingMean.measurable_clip B).comp (measurable_const.mul
    (hv.inner (((measurable_approxPhysicalMean hf t).comp ha).sub
      ((measurable_approxPhysicalMean hf (t+delta)).comp hy))))

def approxPotential (f : Query d → Euc d) (t delta B : ℝ) (y h x : Euc d) : ℝ :=
  ∫ seed, approxClippedWeight f t delta B y seed.1 (x,seed.2)
    ∂idealRowSeedLaw h (reverseVariance t delta)

theorem approxClippedWeight_integrable {f : Query d → Euc d} (hf : Measurable f)
    (t delta : ℝ) {B : ℝ} (hB : 0 ≤ B) (y h x : Euc d) :
    Integrable (fun seed : IdealRowSeed d => approxClippedWeight f t delta B y seed.1 (x,seed.2))
      (idealRowSeedLaw h (reverseVariance t delta)) := by
  have hm : Measurable (fun seed : IdealRowSeed d => approxClippedWeight f t delta B y seed.1 (x,seed.2)) :=
    measurable_approxClippedWeight_comp hf t delta B measurable_const measurable_fst
      (measurable_const.prodMk measurable_snd)
  exact integrable_of_abs_bounded (idealRowSeedLaw h (reverseVariance t delta)) hm
    (fun seed => approxClippedWeight_abs_le f t delta hB y seed.1 (x,seed.2))

theorem approxPotential_abs_le {f : Query d → Euc d} (hf : Measurable f)
    (t delta : ℝ) {B : ℝ} (hB : 0 ≤ B) (y h x : Euc d) :
    |approxPotential f t delta B y h x| ≤ B := by
  calc
    _ ≤ ∫ seed, |approxClippedWeight f t delta B y seed.1 (x,seed.2)|
        ∂idealRowSeedLaw h (reverseVariance t delta) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : IdealRowSeed d, B ∂idealRowSeedLaw h (reverseVariance t delta) :=
      integral_mono (approxClippedWeight_integrable hf t delta hB y h x).abs (integrable_const B)
        (fun seed => approxClippedWeight_abs_le f t delta hB y seed.1 (x,seed.2))
    _ = B := by simp

theorem measurable_approxPotential {f : Query d → Euc d} (hf : Measurable f)
    (t delta B : ℝ) : Measurable (fun p : Euc d × (Euc d × Euc d) =>
      approxPotential f t delta B p.1 p.2.1 p.2.2) := by
  exact measurable_integral_idealRowSeedLaw (measurable_fst.comp measurable_snd)
    (reverseVariance t delta) ((measurable_approxClippedWeight hf t delta B).comp
      (show Measurable (fun p : (Euc d × (Euc d × Euc d)) × IdealRowSeed d =>
        (p.1.1,(p.2.1,(p.1.2.2,p.2.2)))) by fun_prop))

/-- Bounded genuine triple-product integrals allow the required seed-order permutation. -/
theorem integral_swap_first_two_bounded {A C D : Type*}
    [MeasurableSpace A] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure C) (ρ : Measure D)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {F : A × (C × D) → ℝ} (hF : Measurable F) {B : ℝ} (hb : ∀ p, |F p| ≤ B) :
    (∫ p, F p ∂μ.prod (ν.prod ρ)) =
      ∫ p, F (p.2.1,(p.1,p.2.2)) ∂ν.prod (μ.prod ρ) := by
  let g : A × C → ℝ := fun p => ∫ z, F (p.1,(p.2,z)) ∂ρ
  have hg : Measurable g := ((hF.comp (show Measurable
    (fun p : (A × C) × D => (p.1.1,(p.1.2,p.2))) by fun_prop)).stronglyMeasurable.integral_prod_right').measurable
  have hgb (p : A × C) : |g p| ≤ B := by
    calc
      _ ≤ ∫ z, |F (p.1,(p.2,z))| ∂ρ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : D, B ∂ρ := integral_mono
        (integrable_of_abs_bounded ρ (hF.comp (show Measurable (fun z : D => (p.1,(p.2,z))) by fun_prop)) (fun z => hb (p.1,(p.2,z)))).abs
        (integrable_const B) (fun z => hb _)
      _ = B := by simp
  have hgi : Integrable g (μ.prod ν) := integrable_of_abs_bounded _ hg hgb
  have hswap : Measurable (fun p : C × (A × D) => F (p.2.1,(p.1,p.2.2))) := hF.comp (by fun_prop)
  calc
    _ = ∫ a, ∫ b, ∫ z, F (a,(b,z)) ∂ρ ∂ν ∂μ := by
      rw [integral_prod _ (integrable_of_abs_bounded _ hF hb)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun a => integral_prod _
        (integrable_of_abs_bounded _ (hF.comp (measurable_const.prodMk measurable_id))
          (fun p => hb (a,p)))
    _ = ∫ b, ∫ a, ∫ z, F (a,(b,z)) ∂ρ ∂μ ∂ν := integral_integral_swap hgi
    _ = _ := by
      rw [integral_prod _ (integrable_of_abs_bounded _ hswap (fun p => hb _))]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun b => (integral_prod _
        (integrable_of_abs_bounded _ (hswap.comp (measurable_const.prodMk measurable_id))
          (fun p => hb _))).symm

/-- Actual auxiliary-center change; the approximate score is merely measurable. -/
theorem approxPotential_center_change {f : Query d → Euc d} (hf : Measurable f)
    {t delta B : ℝ} (ht : 0 < t) (hd : 0 < delta) (hB : 0 ≤ B)
    (y x m0 m1 : Euc d) :
    |approxPotential f t delta B y m1 x-approxPotential f t delta B y m0 x|^2 ≤
      8*B^2*‖m1-m0‖^2/reverseVariance t delta := by
  let v := reverseVariance t delta
  let ν := PoissonRejection.unitUniform.prod (arcGaussian (0 : Euc d) (v/2))
  let F : Euc d × (ℝ × Euc d) → ℝ := fun p =>
    approxClippedWeight f t delta B y p.2.1 (x,(p.1,p.2.2))
  have hF : Measurable F := by
    change Measurable (fun p : Euc d × (ℝ × Euc d) =>
      approxClippedWeight f t delta B y p.2.1 (x,(p.1,p.2.2)))
    exact measurable_approxClippedWeight_comp hf t delta B measurable_const
      (measurable_fst.comp measurable_snd)
      (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hb (p : Euc d × (ℝ × Euc d)) : |F p| ≤ B :=
    approxClippedWeight_abs_le f t delta hB y p.2.1 (x,(p.1,p.2.2))
  have he (m : Euc d) : approxPotential f t delta B y m x =
      ∫ p, F p ∂(arcGaussian m (v/2)).prod ν := by
    unfold approxPotential idealRowSeedLaw idealAuxLaw
    exact integral_swap_first_two_bounded _ _ _
      (measurable_approxClippedWeight_comp hf t delta B measurable_const measurable_fst
        (measurable_const.prodMk measurable_snd))
      (fun seed => approxClippedWeight_abs_le f t delta hB y seed.1 (x,seed.2))
  rw [he m1,he m0]
  exact bounded_test_gaussian_mean_sq ν m0 m1 (reverseVariance_pos ht hd) hB hF hb

end DiffusionLower.Backup
