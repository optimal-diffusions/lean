import DiffusionLower.Ambiguity.WithinPair
import DiffusionLower.Ambiguity.GeometricScales

/-! # Integrated within-pair energy in the actual Gaussian experiment -/

open MeasureTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.Ambiguity
noncomputable section

/-- A pair's conditional sign variance is small both by boundedness and by
the concrete Gaussian sign decoder. The ambient experiment and posterior are
the actual physical ones; other atoms can be arbitrary. -/
theorem integral_pair_variance_le {d n : ℕ} (P : FiniteMixture (Atom n) d)
    (hd : 0 < d) (j : Fin n) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (c : ℝ)
    (ha : ∀ s, P.atom (some (j,s)) = line hd (c + sign s * r)) :
    (∫ x, pairMass (P.posteriorWeight t x) j *
      (1 - pairSignMean (P.posteriorWeight t x) j ^ 2) ^ 2 ∂smoothed P.prior t) ≤
      (P.weight (some (j,true)) + P.weight (some (j,false))) *
        min 1 (4 * Real.exp (-(r ^ 2 / t) / 2)) := by
  let V : Euc d → ℝ := fun x => (1 - pairSignMean (P.posteriorWeight t x) j ^ 2) ^ 2
  have hmV : Measurable V := by
    unfold V pairSignMean pairMass FiniteMixture.posteriorWeight FiniteMixture.density gaussianKernel
    fun_prop
  have hV0 (x : Euc d) : 0 ≤ V x := sq_nonneg _
  have hV1 (x : Euc d) : V x ≤ 1 := by
    have hv := pairSignVariance_sq_le (P.posteriorWeight t x)
      (fun i => P.posteriorWeight_nonneg ht x i) j
    dsimp only [V]
    nlinarith [sq_nonneg (pairSignMean (P.posteriorWeight t x) j)]
  have hIV (i : Atom n) : Integrable V (smoothed (Measure.dirac (P.atom i)) t) := by
    let : IsProbabilityMeasure (smoothed (Measure.dirac (P.atom i)) t) := isProbabilityMeasure_smoothed _ _
    exact (MemLp.of_bound hmV.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hV0 x)] using hV1 x)) :
        MemLp V 2 _).integrable one_le_two
  have hPV (i : Atom n) := P.integrable_posteriorWeight_smul ht i V (hIV i)
  simp only [smul_eq_mul] at hPV
  have hIW := integrable_posterior_pair_variance P ht j
  have hsumV : (∫ x, pairMass (P.posteriorWeight t x) j * V x ∂smoothed P.prior t) =
      P.weight (some (j,true)) * (∫ x, V x ∂smoothed (Measure.dirac (P.atom (some (j,true)))) t) +
      P.weight (some (j,false)) * (∫ x, V x ∂smoothed (Measure.dirac (P.atom (some (j,false)))) t) := by
    simp only [pairMass, add_mul]
    rw [integral_add (hPV _ ) (hPV _)]
    simpa only [smul_eq_mul] using congrArg₂ (fun a b : ℝ => a + b)
      (P.integral_posteriorWeight_smul ht (some (j,true)) V)
      (P.integral_posteriorWeight_smul ht (some (j,false)) V)
  have htriv : (∫ x, pairMass (P.posteriorWeight t x) j * V x ∂smoothed P.prior t) ≤
      P.weight (some (j,true)) + P.weight (some (j,false)) := by
    rw [hsumV]
    have hi (s : Bool) : (∫ x, V x ∂smoothed (Measure.dirac (P.atom (some (j,s)))) t) ≤ 1 := by
      let : IsProbabilityMeasure (smoothed (Measure.dirac (P.atom (some (j,s)))) t) :=
        isProbabilityMeasure_smoothed _ _
      simpa using integral_mono (hIV (some (j,s))) (integrable_const (1 : ℝ)) hV1
    calc
      _ ≤ P.weight (some (j,true)) * 1 + P.weight (some (j,false)) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hi true) (P.weight_nonneg _))
          (mul_le_mul_of_nonneg_left (hi false) (P.weight_nonneg _))
      _ = _ := by ring
  let D : Bool → Euc d → ℝ := fun s x => (sign s - pairSignDecoder c (x ⟨0, hd⟩)) ^ 2
  have hID (s : Bool) := integrable_pairSignDecoder_loss hd t c s (P.atom (some (j,s)))
  have hPD (s : Bool) := P.integrable_posteriorWeight_smul ht (some (j,s)) (D s) (hID s)
  simp only [smul_eq_mul] at hPD
  have hmono : (∫ x, pairMass (P.posteriorWeight t x) j * V x ∂smoothed P.prior t) ≤
      ∫ x, P.posteriorWeight t x (some (j,true)) * D true x +
        P.posteriorWeight t x (some (j,false)) * D false x ∂smoothed P.prior t := by
    apply integral_mono hIW ((hPD true).add (hPD false))
    intro x
    have hv := pairSignVariance_sq_le (P.posteriorWeight t x)
      (fun i => P.posteriorWeight_nonneg ht x i) j
    have hmul := mul_le_mul_of_nonneg_left hv
      (pairMass_nonneg (P.posteriorWeight t x) (fun i => P.posteriorWeight_nonneg ht x i) j)
    exact hmul.trans (pairSignVariance_le_decoder (P.posteriorWeight t x)
      (fun i => P.posteriorWeight_nonneg ht x i) j (pairSignDecoder c (x ⟨0, hd⟩)))
  have htail : (∫ x, pairMass (P.posteriorWeight t x) j * V x ∂smoothed P.prior t) ≤
      (P.weight (some (j,true)) + P.weight (some (j,false))) *
        (4 * Real.exp (-(r ^ 2 / t) / 2)) := by
    have he (s : Bool) : (∫ x, D s x ∂smoothed (Measure.dirac (P.atom (some (j,s)))) t) ≤
        4 * Real.exp (-(r ^ 2 / t) / 2) := by
      rw [ha s]
      exact smoothed_pairSignDecoder_loss_le hd hr ht c s
    rw [integral_add (hPD true) (hPD false)] at hmono
    have heq (s : Bool) := P.integral_posteriorWeight_smul ht (some (j,s)) (D s)
    simp only [smul_eq_mul] at heq
    rw [heq true, heq false] at hmono
    exact hmono.trans (by
      calc
        _ ≤ P.weight (some (j,true)) * (4 * Real.exp (-(r ^ 2 / t) / 2)) +
            P.weight (some (j,false)) * (4 * Real.exp (-(r ^ 2 / t) / 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left (he true) (P.weight_nonneg _))
            (mul_le_mul_of_nonneg_left (he false) (P.weight_nonneg _))
        _ = _ := by ring)
  rw [mul_min_of_nonneg _ _ (add_nonneg (P.weight_nonneg _) (P.weight_nonneg _)), mul_one]
  exact le_min htriv htail

theorem integrable_withinCovariance_sq {d n : ℕ} (P : FiniteMixture (Atom n) d)
    {t : ℝ} (ht : 0 < t) (radii : Fin n → ℝ) :
    Integrable (fun x => withinCovariance (P.posteriorWeight t x) radii ^ 2)
      (smoothed P.prior t) := by
  let : IsProbabilityMeasure (smoothed P.prior t) := isProbabilityMeasure_smoothed _ _
  have hm : Measurable (fun x => withinCovariance (P.posteriorWeight t x) radii) := by
    unfold withinCovariance pairSignMean pairMass FiniteMixture.posteriorWeight FiniteMixture.density gaussianKernel
    fun_prop
  have hb (x : Euc d) : |withinCovariance (P.posteriorWeight t x) radii| ≤ ∑ j, |radii j| := by
    let q := P.posteriorWeight t x
    have hq := fun i => P.posteriorWeight_nonneg ht x i
    have hs := sum_pairMass_le_one q hq (P.posteriorWeight_sum ht x)
    calc
      _ ≤ ∑ j, |pairMass q j * radii j * (1 - pairSignMean q j ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |radii j| := by
        apply Finset.sum_le_sum
        intro j _
        have hw : pairMass q j ≤ 1 :=
          (Finset.single_le_sum (fun k _ => pairMass_nonneg q hq k) (Finset.mem_univ j)).trans hs
        have hv0 := pairSignVariance_nonneg q hq j
        have hv1 : 1 - pairSignMean q j ^ 2 ≤ 1 := by nlinarith [sq_nonneg (pairSignMean q j)]
        rw [abs_mul, abs_mul, abs_of_nonneg (pairMass_nonneg q hq j), abs_of_nonneg hv0]
        calc
          _ ≤ (1 * |radii j|) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hw (abs_nonneg _)) hv1 hv0 (by positivity)
          _ = _ := by ring
  exact (MemLp.of_bound hm.aestronglyMeasurable (∑ j, |radii j|)
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hb x)) :
      MemLp _ 2 _).integrable_sq

theorem integral_withinCovariance_sq_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (R : ℝ) (radii : Fin n → ℝ) (hr : ∀ j, 0 ≤ radii j)
    {β t : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ht : 0 < t) :
    let P := pairMixture hd hn R radii β hβ hβ1
    (∫ x, withinCovariance (P.posteriorWeight t x) radii ^ 2 ∂smoothed P.prior t) ≤
      (β / n) * ∑ j, radii j ^ 2 * min 1 (4 * Real.exp (-(radii j ^ 2 / t) / 2)) := by
  dsimp only
  let P := pairMixture hd hn R radii β hβ hβ1
  have hI := integrable_withinCovariance_sq P ht radii
  have hJ (j : Fin n) := (integrable_posterior_pair_variance P ht j).const_mul (radii j ^ 2)
  have hmono := integral_mono hI (integrable_finsetSum Finset.univ (fun j _ => hJ j))
    (fun x => by
      simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using (withinCovariance_sq_le (P.posteriorWeight t x)
        (fun i => P.posteriorWeight_nonneg ht x i) (P.posteriorWeight_sum ht x) radii))
  rw [integral_finsetSum Finset.univ (fun j _ => hJ j)] at hmono
  simp only [integral_const_mul] at hmono
  rw [Finset.mul_sum]
  apply hmono.trans
  apply Finset.sum_le_sum
  intro j _
  have h := integral_pair_variance_le P hd j (hr j) ht (((j.val : ℝ) + 1) * R) (fun _ => rfl)
  have hw : P.weight (some (j,true)) + P.weight (some (j,false)) = β / n := by
    simp only [P, pairMixture, weight_some, zero_mul, add_zero, mul_one]
    ring
  rw [hw] at h
  calc
    _ ≤ radii j ^ 2 * ((β / n) * min 1 (4 * Real.exp (-(radii j ^ 2 / t) / 2))) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

/-- Every positive variance has within-pair normalized energy at most
`64 * beta / n`, for the original geometric radii. -/
theorem within_pair_energy_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (R : ℝ)
    {δ β t : ℝ} (hδ : 0 < δ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ht : 0 < t) :
    let radii := fun j : Fin n => pairRadius δ j.val
    let P := pairMixture hd hn R radii β hβ hβ1
    (∫ x, withinCovariance (P.posteriorWeight t x) radii ^ 2 ∂smoothed P.prior t) / t ≤
      64 * β / n := by
  dsimp only
  have h := integral_withinCovariance_sq_le hd hn R (fun j : Fin n => pairRadius δ j.val)
    (fun j => by unfold pairRadius; positivity) hβ hβ1 ht
  have hdiv := div_le_div_of_nonneg_right h ht.le
  have hsum : ((β / n) * ∑ j : Fin n, pairRadius δ j.val ^ 2 *
      min 1 (4 * Real.exp (-(pairRadius δ j.val ^ 2 / t) / 2))) / t =
      (β / n) * ∑ j : Fin n, geometricEnergyTerm ((δ / t) * 4 ^ j.val) := by
    simp only [Finset.mul_sum, Finset.sum_div, pairRadius_sq hδ.le, geometricEnergyTerm]
    apply Finset.sum_congr rfl
    intro j _
    have hv : δ * 4 ^ j.val / t = (δ / t) * 4 ^ j.val := by ring
    rw [hv]
    ring
  rw [hsum] at hdiv
  calc
    _ ≤ (β / n) * ∑ j : Fin n, geometricEnergyTerm ((δ / t) * 4 ^ j.val) := hdiv
    _ ≤ (β / n) * 64 := mul_le_mul_of_nonneg_left (geometric_energy_sum_le (δ / t) (div_pos hδ ht) n) (by positivity)
    _ = _ := by ring

end
end DiffusionLower.Ambiguity
