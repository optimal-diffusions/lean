import DiffusionLower.Ambiguity.WithinPair
import DiffusionLower.Ambiguity.GeometricScales
import DiffusionLower.Ambiguity.LabelEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue

/-! # Weak posterior sign means at large noise variance -/

open MeasureTheory InnerProductSpace
open scoped ENNReal BigOperators RealInnerProductSpace

namespace DiffusionLower.Ambiguity
noncomputable section

theorem hasDerivAt_tanh_real (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x ^ 2)⁻¹) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert h using 1
  · exact funext Real.tanh_eq_sinh_div_cosh
  · rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq, one_div]

theorem abs_tanh_le_abs (x : ℝ) : |Real.tanh x| ≤ |x| := by
  have hLip : LipschitzWith 1 Real.tanh := lipschitzWith_of_nnnorm_deriv_le
    (fun y => (hasDerivAt_tanh_real y).differentiableAt) (fun y => by
      rw [(hasDerivAt_tanh_real y).deriv]
      change |(Real.cosh y ^ 2)⁻¹| ≤ 1
      rw [abs_of_nonneg (by positivity)]
      apply inv_le_one_of_one_le₀
      nlinarith [Real.one_le_cosh y])
  simpa only [Real.tanh_zero, sub_zero, NNReal.coe_one, one_mul, Real.norm_eq_abs]
    using hLip.norm_sub_le x 0

theorem norm_sub_line_sq {d : ℕ} (hd : 0 < d) (x : Euc d) (a : ℝ) :
    ‖x - line hd a‖ ^ 2 = ‖x‖ ^ 2 - 2 * a * x ⟨0, hd⟩ + a ^ 2 := by
  rw [norm_sub_sq_real, norm_line, sq_abs]
  simp only [line, EuclideanSpace.inner_single_right, conj_trivial]
  ring

theorem gaussianKernel_pair_shift {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (x : Euc d) (c r : ℝ) (s : Bool) :
    gaussianKernel d t (x - line hd (c + sign s * r)) =
      (gaussianKernel d t (x - line hd c) * Real.exp (-(r ^ 2) / (2 * t))) *
        Real.exp (sign s * (r * (x ⟨0, hd⟩ - c) / t)) := by
  unfold gaussianKernel
  rw [norm_sub_line_sq, norm_sub_line_sq]
  simp only [mul_assoc]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 2
  cases s <;> simp only [sign_false, sign_true] <;> field_simp <;> ring

theorem actual_pairSignMean_tanh {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (R : ℝ) (radii : Fin n → ℝ) {β t : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 < t) (x : Euc d) (j : Fin n) :
    pairSignMean ((pairMixture hd hn R radii β hβ.le hβ1).posteriorWeight t x) j =
      Real.tanh (radii j * (x ⟨0, hd⟩ - ((j.val : ℝ) + 1) * R) / t) := by
  let P := pairMixture hd hn R radii β hβ.le hβ1
  let c := ((j.val : ℝ) + 1) * R
  let u := radii j * (x ⟨0, hd⟩ - c) / t
  let F := gaussianKernel d t (x - line hd c) * Real.exp (-(radii j ^ 2) / (2 * t))
  have hD : P.density t x ≠ 0 := (P.density_pos ht x).ne'
  have hF : F ≠ 0 := (mul_pos (gaussianKernel_pos ht _) (Real.exp_pos _)).ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : Real.exp u + Real.exp (-u) ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  change pairSignMean (P.posteriorWeight t x) j = Real.tanh u
  rw [pairSignMean, pairMass, Real.tanh_eq]
  simp only [FiniteMixture.posteriorWeight]
  have hW (s : Bool) : P.weight (some (j,s)) = β / (2 * n) := by
    simp [P, pairMixture]
  have hA (s : Bool) : P.atom (some (j,s)) = line hd (c + sign s * radii j) := rfl
  rw [hW true, hW false, hA true, hA false]
  rw [gaussianKernel_pair_shift hd ht x c (radii j) true,
    gaussianKernel_pair_shift hd ht x c (radii j) false]
  simp only [sign_true, sign_false, one_mul, neg_one_mul]
  change ((β / (2 * n) * (F * Real.exp u) / P.density t x) -
      (β / (2 * n) * (F * Real.exp (-u)) / P.density t x)) /
    ((β / (2 * n) * (F * Real.exp u) / P.density t x) +
      (β / (2 * n) * (F * Real.exp (-u)) / P.density t x)) = _
  field_simp

theorem integral_gaussian_affine_sq (a σ : ℝ) :
    (∫ g, (a + σ * g) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1) = a ^ 2 + σ ^ 2 := by
  have hX : MemLp (fun g : ℝ => a + σ * g) 2 (ProbabilityTheory.gaussianReal 0 1) :=
    (memLp_const a).add ((ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).const_mul σ)
  have hv := ProbabilityTheory.variance_eq_sub hX
  have hig : Integrable (fun g : ℝ => σ * g) (ProbabilityTheory.gaussianReal 0 1) := by
    simpa only [id_eq] using (((ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable one_le_two).const_mul σ)
  have hm : (∫ g : ℝ, a + σ * g ∂ProbabilityTheory.gaussianReal 0 1) = a := by
    rw [integral_add (integrable_const a) hig,
      integral_const_mul, ProbabilityTheory.integral_id_gaussianReal]
    simp
  rw [hm, ProbabilityTheory.variance_const_add (by fun_prop),
    ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_id_gaussianReal] at hv
  norm_num at hv
  linarith

theorem memLp_smoothed_dirac_first_affine {d : ℕ} (hd : 0 < d) (y t a b : ℝ) :
    MemLp (fun x => a + b * x ⟨0, hd⟩) 2 (smoothed (Measure.dirac (line hd y)) t) := by
  have hG : MemLp (fun g : ℝ => a + b * (y + Real.sqrt t * g)) 2
      (ProbabilityTheory.gaussianReal 0 1) := by
    convert (memLp_const (a + b * y) : MemLp (fun _ : ℝ => a + b * y) (2 : ℝ≥0∞)
      (ProbabilityTheory.gaussianReal 0 1)).add
      ((ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).const_mul (b * Real.sqrt t)) using 1
    funext g
    simp only [id_eq, Pi.add_apply]
    ring
  have hMap : MemLp (fun z : ℝ => a + b * z) 2
      ((smoothed (Measure.dirac (line hd y)) t).map (fun x => x ⟨0, hd⟩)) := by
    rw [smoothed_dirac_map_first]
    exact (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 hG
  exact (memLp_map_measure_iff (f := fun x : Euc d => x ⟨0, hd⟩)
    (g := fun z : ℝ => a + b * z) (by fun_prop) (by fun_prop)).1 hMap

theorem integrable_smoothed_pair_argument_sq {d : ℕ} (hd : 0 < d)
    (y t c r : ℝ) :
    Integrable (fun x => (r * (x ⟨0, hd⟩ - c) / t) ^ 2)
      (smoothed (Measure.dirac (line hd y)) t) := by
  convert (memLp_smoothed_dirac_first_affine hd y t (-r * c / t) (r / t)).integrable_sq using 1
  funext x
  congr 1
  ring

theorem integral_smoothed_pair_argument_sq {d : ℕ} (hd : 0 < d)
    {t : ℝ} (ht : 0 < t) (c r : ℝ) (s : Bool) :
    (∫ x, (r * (x ⟨0, hd⟩ - c) / t) ^ 2
      ∂smoothed (Measure.dirac (line hd (c + sign s * r))) t) =
      r ^ 2 / t + r ^ 4 / t ^ 2 := by
  rw [integral_smoothed_dirac_first hd _ _ (fun z => (r * (z - c) / t) ^ 2) (by fun_prop)]
  have hfun : (fun g : ℝ => (r * (c + sign s * r + Real.sqrt t * g - c) / t) ^ 2) =
      fun g => (sign s * r ^ 2 / t + (r * Real.sqrt t / t) * g) ^ 2 := by
    funext g
    congr 1
    ring
  rw [hfun, integral_gaussian_affine_sq]
  simp only [div_pow, mul_pow, sign_sq, one_mul, Real.sq_sqrt ht.le]
  field_simp
  ring

theorem integrable_posterior_pair_mul {d n : ℕ} (P : FiniteMixture (Atom n) d)
    {t : ℝ} (ht : 0 < t) (j : Fin n) (f : Euc d → ℝ)
    (hf : ∀ s, Integrable f (smoothed (Measure.dirac (P.atom (some (j,s)))) t)) :
    Integrable (fun x => pairMass (P.posteriorWeight t x) j * f x) (smoothed P.prior t) := by
  have hp := P.integrable_posteriorWeight_smul ht (some (j,true)) f (hf true)
  have hn := P.integrable_posteriorWeight_smul ht (some (j,false)) f (hf false)
  convert hp.add hn using 1
  funext x
  simp only [pairMass, smul_eq_mul, add_mul, Pi.add_apply]

theorem integral_posterior_pair_mul {d n : ℕ} (P : FiniteMixture (Atom n) d)
    {t : ℝ} (ht : 0 < t) (j : Fin n) (f : Euc d → ℝ)
    (hf : ∀ s, Integrable f (smoothed (Measure.dirac (P.atom (some (j,s)))) t)) :
    (∫ x, pairMass (P.posteriorWeight t x) j * f x ∂smoothed P.prior t) =
      P.weight (some (j,true)) * (∫ x, f x ∂smoothed (Measure.dirac (P.atom (some (j,true)))) t) +
      P.weight (some (j,false)) * (∫ x, f x ∂smoothed (Measure.dirac (P.atom (some (j,false)))) t) := by
  have hp := P.integrable_posteriorWeight_smul ht (some (j,true)) f (hf true)
  have hn := P.integrable_posteriorWeight_smul ht (some (j,false)) f (hf false)
  simp only [smul_eq_mul] at hp hn
  simp only [pairMass, add_mul]
  rw [integral_add hp hn]
  simpa only [smul_eq_mul] using congrArg₂ (fun a b : ℝ => a + b)
    (P.integral_posteriorWeight_smul ht (some (j,true)) f)
    (P.integral_posteriorWeight_smul ht (some (j,false)) f)

theorem integral_pair_sign_sq_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (R : ℝ) (radii : Fin n → ℝ) {β t : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 < t) (j : Fin n) :
    let P := pairMixture hd hn R radii β hβ.le hβ1
    (∫ x, pairMass (P.posteriorWeight t x) j * pairSignMean (P.posteriorWeight t x) j ^ 2
      ∂smoothed P.prior t) ≤ (β / n) * (radii j ^ 2 / t + radii j ^ 4 / t ^ 2) := by
  dsimp only
  let P := pairMixture hd hn R radii β hβ.le hβ1
  let c := ((j.val : ℝ) + 1) * R
  let F : Euc d → ℝ := fun x => pairSignMean (P.posteriorWeight t x) j ^ 2
  let G : Euc d → ℝ := fun x => (radii j * (x ⟨0, hd⟩ - c) / t) ^ 2
  have hm : Measurable F := by
    unfold F pairSignMean pairMass FiniteMixture.posteriorWeight FiniteMixture.density gaussianKernel
    fun_prop
  have hF (s : Bool) : Integrable F (smoothed (Measure.dirac (P.atom (some (j,s)))) t) := by
    let : IsProbabilityMeasure (smoothed (Measure.dirac (P.atom (some (j,s)))) t) := isProbabilityMeasure_smoothed _ _
    apply (MemLp.of_bound hm.aestronglyMeasurable 1 _ : MemLp F 2 _).integrable one_le_two
    apply Filter.Eventually.of_forall
    intro x
    have h := (sq_le_one_iff_abs_le_one _).mpr (abs_pairSignMean_le_one (P.posteriorWeight t x)
      (fun i => P.posteriorWeight_nonneg ht x i) j)
    simpa only [F, Real.norm_eq_abs, abs_sq] using h
  have hG (s : Bool) : Integrable G (smoothed (Measure.dirac (P.atom (some (j,s)))) t) :=
    integrable_smoothed_pair_argument_sq hd (c + sign s * radii j) t c (radii j)
  have hmono := integral_mono (integrable_posterior_pair_mul P ht j F hF)
    (integrable_posterior_pair_mul P ht j G hG) (fun x => by
      apply mul_le_mul_of_nonneg_left _ (pairMass_nonneg (P.posteriorWeight t x)
        (fun i => P.posteriorWeight_nonneg ht x i) j)
      change pairSignMean (P.posteriorWeight t x) j ^ 2 ≤ _
      rw [actual_pairSignMean_tanh hd hn R radii hβ hβ1 ht x j]
      exact sq_le_sq.mpr (abs_tanh_le_abs _))
  rw [integral_posterior_pair_mul P ht j G hG] at hmono
  have he (s : Bool) : (∫ x, G x ∂smoothed (Measure.dirac (P.atom (some (j,s)))) t) =
      radii j ^ 2 / t + radii j ^ 4 / t ^ 2 :=
    integral_smoothed_pair_argument_sq hd ht c (radii j) s
  rw [he true, he false] at hmono
  apply hmono.trans_eq
  simp only [P, pairMixture, weight_some, zero_mul, add_zero, mul_one]
  ring

theorem integrable_posterior_pair_sign_sq {d n : ℕ} (P : FiniteMixture (Atom n) d)
    {t : ℝ} (ht : 0 < t) (j : Fin n) :
    Integrable (fun x => pairMass (P.posteriorWeight t x) j * pairSignMean (P.posteriorWeight t x) j ^ 2)
      (smoothed P.prior t) := by
  apply integrable_posterior_pair_mul P ht j
  intro s
  let : IsProbabilityMeasure (smoothed (Measure.dirac (P.atom (some (j,s)))) t) := isProbabilityMeasure_smoothed _ _
  have hm : Measurable (fun x => pairSignMean (P.posteriorWeight t x) j ^ 2) := by
    unfold pairSignMean pairMass FiniteMixture.posteriorWeight FiniteMixture.density gaussianKernel
    fun_prop
  apply (MemLp.of_bound hm.aestronglyMeasurable 1 _ : MemLp _ 2 _).integrable one_le_two
  apply Filter.Eventually.of_forall
  intro x
  have h := (sq_le_one_iff_abs_le_one _).mpr (abs_pairSignMean_le_one (P.posteriorWeight t x)
    (fun i => P.posteriorWeight_nonneg ht x i) j)
  simpa only [Real.norm_eq_abs, abs_sq] using h

theorem large_noise_sign_square_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (R : ℝ)
    {δ β t : ℝ} (hδ : 0 ≤ δ) (hβ : 0 < β) (hβ1 : β ≤ 1) (ht : 0 < t)
    (hlarge : largestRadius δ n ^ 2 ≤ t) :
    let radii := fun j : Fin n => pairRadius δ j.val
    let P := pairMixture hd hn R radii β hβ.le hβ1
    (∫ x, ∑ j, pairMass (P.posteriorWeight t x) j * pairSignMean (P.posteriorWeight t x) j ^ 2
      ∂smoothed P.prior t) ≤ (8 / 3) * β * largestRadius δ n ^ 2 / (n * t) := by
  dsimp only
  let radii := fun j : Fin n => pairRadius δ j.val
  let P := pairMixture hd hn R radii β hβ.le hβ1
  rw [integral_finsetSum Finset.univ (fun j _ => integrable_posterior_pair_sign_sq P ht j)]
  have hsum : (∑ j : Fin n, (radii j ^ 2 / t + radii j ^ 4 / t ^ 2)) ≤
      (8 / 3) * largestRadius δ n ^ 2 / t := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    have h2 := sum_pairRadius_sq_le hδ hn
    have h4 := sum_pairRadius_fourth_le (δ := δ) (n := n)
    have hS : 0 ≤ ∑ j : Fin n, radii j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h4' : (∑ j : Fin n, radii j ^ 4) ≤ t * (∑ j : Fin n, radii j ^ 2) :=
      h4.trans (mul_le_mul_of_nonneg_right hlarge hS)
    have h4t : (∑ j : Fin n, radii j ^ 4) / t ^ 2 ≤ (∑ j : Fin n, radii j ^ 2) / t := by
      apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
      convert h4' using 1
      field_simp
    have h2t := div_le_div_of_nonneg_right h2 ht.le
    change (∑ j : Fin n, radii j ^ 2) / t ≤ (4 / 3) * largestRadius δ n ^ 2 / t at h2t
    calc
      _ ≤ 2 * ((∑ j : Fin n, radii j ^ 2) / t) := by linarith
      _ ≤ 2 * ((4 / 3) * largestRadius δ n ^ 2 / t) := mul_le_mul_of_nonneg_left h2t (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ ∑ j : Fin n, (β / n) * (radii j ^ 2 / t + radii j ^ 4 / t ^ 2) :=
      Finset.sum_le_sum (fun j _ => integral_pair_sign_sq_le hd hn R radii hβ hβ1 ht j)
    _ = (β / n) * ∑ j : Fin n, (radii j ^ 2 / t + radii j ^ 4 / t ^ 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ (β / n) * ((8 / 3) * largestRadius δ n ^ 2 / t) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem source_large_noise_label_energy {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) {A δ β t : ℝ}
    (hA : 128 ≤ A) (hδ : 0 < δ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 < t) (htM : atomBound A n δ β * largestRadius δ n ≤ t) :
    let R := centerSpacing A n δ β
    let radii : Fin n → ℝ := fun j => pairRadius δ j.val
    let P := pairMixture hd hn R radii β hβ.le hβ1
    (∫ x, labelCovariance (P.posteriorWeight t x) R radii ^ 2 ∂smoothed P.prior t) / t ≤
      (8 / 3) * β / n := by
  intro R radii P
  let M := atomBound A n δ β
  have hr : 0 < largestRadius δ n := pairRadius_pos hδ (n - 1)
  have hR : 0 < R := lt_of_lt_of_le (mul_pos (by linarith : 0 < A) hr)
    (spacing_ge_mul_radius (by linarith) hn hβ hβ1)
  have hsep : 4 * largestRadius δ n ≤ R :=
    (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ A) hr.le).trans
      (spacing_ge_mul_radius (by linarith) hn hβ hβ1)
  have hM : 0 ≤ M := by unfold M atomBound; positivity
  have hV := integrable_actual_labelCovariance_sq hd hn radii hβ.le hβ1 hr.le hR.le ht
    (fun j => pairRadius_nonneg δ j.val) pairRadius_le_largest hsep
  have hS := integrable_finsetSum Finset.univ (fun j _ => integrable_posterior_pair_sign_sq P ht j)
  have hmono := integral_mono hV (hS.const_mul (M ^ 2)) (fun x =>
    labelCovariance_sq_le_signSquare (P.posteriorWeight t x) (P.posteriorWeight_nonneg ht x)
      (P.posteriorWeight_sum ht x) R radii hM
      (abs_groupedMu_le hn _ (P.posteriorWeight_nonneg ht x) hr.le hR.le hsep radii
        (fun j => pairRadius_nonneg δ j.val) pairRadius_le_largest))
  rw [integral_const_mul] at hmono
  have htlarge : largestRadius δ n ^ 2 ≤ t :=
    large_noise_radius_sq_le hn (by linarith) hβ hβ1 htM
  have hsign := large_noise_sign_square_le hd hn R hδ.le hβ hβ1 ht htlarge
  have hVbound := hmono.trans (mul_le_mul_of_nonneg_left hsign (sq_nonneg M))
  have hprod : M ^ 2 * largestRadius δ n ^ 2 ≤ t ^ 2 := by
    have hm : 0 ≤ M * largestRadius δ n := mul_nonneg hM hr.le
    have hsq := sq_le_sq₀ hm ht.le |>.2 htM
    nlinarith only [hsq]
  have hratio : M ^ 2 * largestRadius δ n ^ 2 / t ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos ht)).mpr hprod
  calc
    _ ≤ (M ^ 2 * ((8 / 3) * β * largestRadius δ n ^ 2 / (n * t))) / t :=
      div_le_div_of_nonneg_right hVbound ht.le
    _ = ((8 / 3) * β / n) * (M ^ 2 * largestRadius δ n ^ 2 / t ^ 2) := by ring
    _ ≤ ((8 / 3) * β / n) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring

end
end DiffusionLower.Ambiguity
