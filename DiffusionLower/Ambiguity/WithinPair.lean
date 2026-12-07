import DiffusionLower.Ambiguity.Oracle
import DiffusionLower.Ambiguity.MixtureDensity
import DiffusionLower.Ambiguity.Geometry
import DiffusionLower.Ambiguity.TerminalExperiment

/-!
# Actual paired carrier and within-pair covariance

This specializes the generic physical mixture to the literal source prior.
The posterior pair masses and means below are computed from the actual
finite Gaussian-mixture posterior weights.
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Ambiguity
noncomputable section

def pairMixture {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (R : ℝ)
    (radii : Fin n → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    FiniteMixture (Atom n) d where
  weight := weight β 0
  weight_nonneg := weight_nonneg hβ hβ1 (by norm_num)
  weight_sum := sum_weight hn β 0
  atom := location hd R radii

def pairLabel {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (R : ℝ)
    (radii : Fin n → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    LabelTilt (pairMixture hd hn R radii β hβ hβ1) where
  label := atomSign
  bounded i := by cases i with
    | none => norm_num [atomSign]
    | some p => simp [atomSign]
  centered := by
    simp only [pairMixture, Fintype.sum_option, Fintype.sum_prod_type,
      Fintype.sum_bool, weight_none, weight_some, atomSign, sign_false, sign_true]
    simp

theorem pairMixture_prior {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (R : ℝ)
    (radii : Fin n → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    (pairMixture hd hn R radii β hβ hβ1).prior = prior hd R radii β 0 := rfl

theorem pairLabel_tilted_prior {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (R : ℝ)
    (radii : Fin n → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (α : ℝ) (hα : |α| ≤ 1 / 2) :
    ((pairLabel hd hn R radii β hβ hβ1).tilted α hα).prior =
      prior hd R radii β α := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  cases i with
  | none => simp [LabelTilt.tilted, pairLabel, pairMixture, atomSign]
  | some p =>
    rcases p with ⟨j,s⟩
    simp [LabelTilt.tilted, pairLabel, pairMixture, atomSign]

/-- Concrete sign estimator at a pair center, with a fixed tie convention. -/
def pairSignDecoder (c x : ℝ) : ℝ := if c ≤ x then 1 else -1

theorem measurable_pairSignDecoder (c : ℝ) : Measurable (pairSignDecoder c) := by
  unfold pairSignDecoder
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

theorem pairSignDecoder_loss_le_four (c x : ℝ) (s : Bool) :
    |(sign s - pairSignDecoder c x) ^ 2| ≤ 4 := by
  cases s <;> unfold pairSignDecoder <;> split_ifs <;> norm_num [sign]

/-- Actual standard-Gaussian sign-test loss, with all integrability discharged. -/
theorem gaussian_pairSignDecoder_loss_le {r σ : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ)
    (c : ℝ) (s : Bool) :
    (∫ g, (sign s - pairSignDecoder c (c + sign s * r + σ * g)) ^ 2
      ∂ProbabilityTheory.gaussianReal 0 1) ≤ 4 * Real.exp (-((r / σ) ^ 2) / 2) := by
  let E : Set ℝ := if s then {g | g ≤ -(r / σ)} else {g | r / σ ≤ g}
  have hm : MeasurableSet E := by
    cases s
    · exact measurableSet_le measurable_const measurable_id
    · exact measurableSet_le measurable_id measurable_const
  have hfm : Measurable (fun g => (sign s - pairSignDecoder c (c + sign s * r + σ * g)) ^ 2) :=
    (measurable_const.sub ((measurable_pairSignDecoder c).comp (by fun_prop))).pow_const 2
  have hfi : Integrable (fun g => (sign s - pairSignDecoder c (c + sign s * r + σ * g)) ^ 2)
      (ProbabilityTheory.gaussianReal 0 1) :=
    (MemLp.of_bound hfm.aestronglyMeasurable 4 (Filter.Eventually.of_forall (fun g => by
      simpa only [Real.norm_eq_abs] using pairSignDecoder_loss_le_four c (c + sign s * r + σ * g) s)) :
        MemLp _ 2 _).integrable one_le_two
  have hsr : σ * (r / σ) = r := by field_simp
  have hi : Integrable (fun g => 4 * E.indicator (fun _ : ℝ => (1 : ℝ)) g)
      (ProbabilityTheory.gaussianReal 0 1) := ((integrable_const 1).indicator hm).const_mul 4
  have hcomp := integral_mono hfi hi (fun g => show
      (sign s - pairSignDecoder c (c + sign s * r + σ * g)) ^ 2 ≤
        4 * E.indicator (fun _ : ℝ => (1 : ℝ)) g from by
    by_cases hg : g ∈ E
    · rw [Set.indicator_of_mem hg]
      have hb := pairSignDecoder_loss_le_four c (c + sign s * r + σ * g) s
      simpa only [abs_sq, mul_one] using hb
    · rw [Set.indicator_of_notMem hg]
      cases s with
      | false =>
        have hg' : g < r / σ := by simpa [E] using hg
        have hh : σ * g < r := by exact (mul_lt_mul_of_pos_left hg' hσ).trans_eq hsr
        have hx : ¬c ≤ c + sign false * r + σ * g := by simp only [sign_false]; linarith
        simp only [sign_false, neg_one_mul] at hx ⊢
        simp [pairSignDecoder, hx]
      | true =>
        have hg' : -(r / σ) < g := by simpa [E] using hg
        have hh := mul_lt_mul_of_pos_left hg' hσ
        have hx : c ≤ c + sign true * r + σ * g := by simp only [sign_true]; nlinarith
        simp only [sign_true, one_mul] at hx ⊢
        simp [pairSignDecoder, hx])
  rw [integral_const_mul, integral_indicator_const 1 hm] at hcomp
  simp only [smul_eq_mul, mul_one] at hcomp
  apply hcomp.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  cases s
  · exact gaussian_upper_tail_le (div_nonneg hr hσ.le)
  · exact gaussian_lower_tail_le (div_nonneg hr hσ.le)

theorem smoothed_dirac_map_first {d : ℕ} (hd : 0 < d) (y t : ℝ) :
    (smoothed (Measure.dirac (line hd y)) t).map (fun x => x ⟨0, hd⟩) =
      (ProbabilityTheory.gaussianReal 0 1).map (fun g => y + Real.sqrt t * g) := by
  rw [smoothed_dirac, Measure.map_map (by fun_prop) (by fun_prop),
    ← stdGaussian_map_coordinate ⟨0, hd⟩, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

theorem integral_smoothed_dirac_first {d : ℕ} (hd : 0 < d) (y t : ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f (x ⟨0, hd⟩) ∂smoothed (Measure.dirac (line hd y)) t) =
      ∫ g, f (y + Real.sqrt t * g) ∂ProbabilityTheory.gaussianReal 0 1 := by
  rw [← integral_map (by fun_prop : AEMeasurable (fun x : Euc d => x ⟨0, hd⟩) _)
    hf.aestronglyMeasurable, smoothed_dirac_map_first,
    integral_map (by fun_prop) hf.aestronglyMeasurable]

/-- The sign-test energy bound under the actual d-dimensional noisy atom. -/
theorem smoothed_pairSignDecoder_loss_le {d : ℕ} (hd : 0 < d)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (c : ℝ) (s : Bool) :
    (∫ x, (sign s - pairSignDecoder c (x ⟨0, hd⟩)) ^ 2
      ∂smoothed (Measure.dirac (line hd (c + sign s * r))) t) ≤
      4 * Real.exp (-(r ^ 2 / t) / 2) := by
  rw [integral_smoothed_dirac_first hd _ _ (fun x => (sign s - pairSignDecoder c x) ^ 2)
    ((measurable_const.sub (measurable_pairSignDecoder c)).pow_const 2)]
  have h := gaussian_pairSignDecoder_loss_le hr (Real.sqrt_pos.mpr ht) c s
  simpa only [div_pow, Real.sq_sqrt ht.le] using h

theorem integrable_pairSignDecoder_loss {d : ℕ} (hd : 0 < d) (t c : ℝ)
    (s : Bool) (y : Euc d) :
    Integrable (fun x => (sign s - pairSignDecoder c (x ⟨0, hd⟩)) ^ 2)
      (smoothed (Measure.dirac y) t) := by
  let : IsProbabilityMeasure (smoothed (Measure.dirac y) t) := isProbabilityMeasure_smoothed _ _
  have hm : Measurable (fun x : Euc d => (sign s - pairSignDecoder c (x ⟨0, hd⟩)) ^ 2) :=
    (measurable_const.sub ((measurable_pairSignDecoder c).comp (by fun_prop))).pow_const 2
  exact (MemLp.of_bound hm.aestronglyMeasurable 4 (Filter.Eventually.of_forall (fun x => by
    simpa only [Real.norm_eq_abs] using pairSignDecoder_loss_le_four c (x ⟨0, hd⟩) s)) :
      MemLp _ 2 _).integrable one_le_two

section PosteriorPairAlgebra

variable {n : ℕ} (q : Atom n → ℝ) (hq : ∀ i, 0 ≤ q i)

def pairMass (j : Fin n) : ℝ := q (some (j, true)) + q (some (j, false))

def pairSignMean (j : Fin n) : ℝ :=
  (q (some (j, true)) - q (some (j, false))) / pairMass q j

include hq

theorem pairMass_nonneg (j : Fin n) : 0 ≤ pairMass q j := add_nonneg (hq _) (hq _)

theorem pairMass_mul_signMean (j : Fin n) :
    pairMass q j * pairSignMean q j = q (some (j, true)) - q (some (j, false)) := by
  by_cases hw : pairMass q j = 0
  · have hp : q (some (j, true)) = 0 := by
      have := hq (some (j, false)); unfold pairMass at hw; linarith [hq (some (j, true))]
    have hm : q (some (j, false)) = 0 := by
      unfold pairMass at hw; linarith [hq (some (j, false))]
    simp [hw, hp, hm]
  · unfold pairSignMean
    field_simp

theorem abs_pairSignMean_le_one (j : Fin n) : |pairSignMean q j| ≤ 1 := by
  by_cases hw : pairMass q j = 0
  · simp [pairSignMean, hw]
  · have hw' : 0 < pairMass q j := lt_of_le_of_ne (pairMass_nonneg q hq j) (Ne.symm hw)
    rw [pairSignMean, abs_div, abs_of_pos hw', div_le_one hw']
    apply abs_le.mpr
    constructor <;> unfold pairMass <;> linarith [hq (some (j, true)), hq (some (j, false))]

theorem pairSignVariance_nonneg (j : Fin n) : 0 ≤ 1 - pairSignMean q j ^ 2 := by
  have h := abs_le.mp (abs_pairSignMean_le_one q hq j)
  nlinarith

theorem pairSignVariance_sq_le (j : Fin n) :
    (1 - pairSignMean q j ^ 2) ^ 2 ≤ 1 - pairSignMean q j ^ 2 := by
  have h := pairSignVariance_nonneg q hq j
  nlinarith [sq_nonneg (pairSignMean q j)]

/-- Conditional least squares: any decoder supplies an upper bound on the
posterior sign variance. No optimal-decoder assertion is assumed. -/
theorem pairSignVariance_le_decoder (j : Fin n) (a : ℝ) :
    pairMass q j * (1 - pairSignMean q j ^ 2) ≤
      q (some (j, true)) * (1 - a) ^ 2 + q (some (j, false)) * (-1 - a) ^ 2 := by
  have hw := pairMass_mul_signMean q hq j
  have heq : q (some (j, true)) * (1 - a) ^ 2 + q (some (j, false)) * (-1 - a) ^ 2 -
      pairMass q j * (1 - pairSignMean q j ^ 2) =
      pairMass q j * (pairSignMean q j - a) ^ 2 := by
    have hw' := congrArg (fun v : ℝ => 2 * a * v) hw
    have hsum : q (some (j, true)) + q (some (j, false)) = pairMass q j := rfl
    nlinarith
  have hp := mul_nonneg (pairMass_nonneg q hq j) (sq_nonneg (pairSignMean q j - a))
  linarith

def pairSignalMean (R : ℝ) (radii : Fin n → ℝ) (j : Fin n) : ℝ :=
  ((j.val : ℝ) + 1) * R + radii j * pairSignMean q j

def withinCovariance (radii : Fin n → ℝ) : ℝ :=
  ∑ j, pairMass q j * radii j * (1 - pairSignMean q j ^ 2)

def labelCovariance (R : ℝ) (radii : Fin n → ℝ) : ℝ :=
  (∑ j, pairMass q j * pairSignMean q j * pairSignalMean q R radii j) -
    (∑ j, pairMass q j * pairSignMean q j) * (∑ j, pairMass q j * pairSignalMean q R radii j)

def signalCovariance (R : ℝ) (radii : Fin n → ℝ) : ℝ :=
  (∑ i, q i * atomSign i * scalarLocation R radii i) -
    (∑ i, q i * atomSign i) * (∑ i, q i * scalarLocation R radii i)

theorem sum_pairMass_le_one (hsum : ∑ i, q i = 1) : ∑ j, pairMass q j ≤ 1 := by
  have h := hq none
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool] at hsum
  simpa only [pairMass] using (show (∑ j, (q (some (j, true)) + q (some (j, false)))) ≤ 1 by linarith)

theorem withinCovariance_sq_le (hsum : ∑ i, q i = 1) (radii : Fin n → ℝ) :
    withinCovariance q radii ^ 2 ≤
      ∑ j, pairMass q j * (radii j * (1 - pairSignMean q j ^ 2)) ^ 2 := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (r := fun j => pairMass q j * (radii j * (1 - pairSignMean q j ^ 2)))
    (f := pairMass q)
    (g := fun j => pairMass q j * (radii j * (1 - pairSignMean q j ^ 2)) ^ 2)
    (fun j _ => pairMass_nonneg q hq j) (fun j _ => mul_nonneg (pairMass_nonneg q hq j) (sq_nonneg _))
    (fun j _ => by nlinarith [sq_nonneg (radii j * (1 - pairSignMean q j ^ 2))])
  have hg : 0 ≤ ∑ j, pairMass q j * (radii j * (1 - pairSignMean q j ^ 2)) ^ 2 :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (pairMass_nonneg q hq j) (sq_nonneg _))
  have hs := sum_pairMass_le_one q hq hsum
  apply le_trans (show withinCovariance q radii ^ 2 ≤
      (∑ j, pairMass q j) * ∑ j, pairMass q j * (radii j * (1 - pairSignMean q j ^ 2)) ^ 2 from ?_) ?_
  · simpa only [withinCovariance, mul_assoc] using hc
  · exact mul_le_of_le_one_left hg hs

theorem withinCovariance_sq_le_decoder (hsum : ∑ i, q i = 1)
    (radii : Fin n → ℝ) (a : Fin n → ℝ) :
    withinCovariance q radii ^ 2 ≤ ∑ j, radii j ^ 2 *
      (q (some (j, true)) * (1 - a j) ^ 2 + q (some (j, false)) * (-1 - a j) ^ 2) := by
  apply (withinCovariance_sq_le q hq hsum radii).trans
  apply Finset.sum_le_sum
  intro j _
  have hv := pairSignVariance_sq_le q hq j
  have hd := pairSignVariance_le_decoder q hq j (a j)
  calc
    pairMass q j * (radii j * (1 - pairSignMean q j ^ 2)) ^ 2 =
        radii j ^ 2 * (pairMass q j * (1 - pairSignMean q j ^ 2) ^ 2) := by ring
    _ ≤ radii j ^ 2 * (pairMass q j * (1 - pairSignMean q j ^ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hv (pairMass_nonneg q hq j)) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (sq_nonneg _)

theorem sum_label_eq_pairMean :
    ∑ i, q i * atomSign i = ∑ j, pairMass q j * pairSignMean q j := by
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, atomSign,
    sign_false, sign_true, mul_zero, mul_one, mul_neg_one, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [pairMass_mul_signMean q hq j]
  ring

theorem sum_position_eq_pairMean (R : ℝ) (radii : Fin n → ℝ) :
    ∑ i, q i * scalarLocation R radii i = ∑ j, pairMass q j * pairSignalMean q R radii j := by
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
    scalarLocation, sign_false, sign_true, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  simp only [pairSignalMean, mul_add, ← mul_assoc]
  rw [mul_right_comm (pairMass q j) (radii j), pairMass_mul_signMean q hq j]
  unfold pairMass
  ring

theorem sum_label_position_eq (R : ℝ) (radii : Fin n → ℝ) :
    ∑ i, q i * atomSign i * scalarLocation R radii i =
      ∑ j, pairMass q j * (((j.val : ℝ) + 1) * R * pairSignMean q j + radii j) := by
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
    scalarLocation, atomSign, sign_false, sign_true, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [show pairMass q j * (((j.val : ℝ) + 1) * R * pairSignMean q j + radii j) =
      (((j.val : ℝ) + 1) * R) * (pairMass q j * pairSignMean q j) + pairMass q j * radii j by ring,
    pairMass_mul_signMean q hq j]
  unfold pairMass
  ring

/-- The source decomposition into within-pair uncertainty and pair-label
uncertainty, proved for every nonnegative posterior vector, including pairs
of zero posterior mass. -/
theorem signalCovariance_eq_within_add_label (R : ℝ) (radii : Fin n → ℝ) :
    signalCovariance q R radii = withinCovariance q radii + labelCovariance q R radii := by
  unfold signalCovariance withinCovariance labelCovariance
  rw [sum_label_eq_pairMean q hq, sum_position_eq_pairMean q hq R radii,
    sum_label_position_eq q hq R radii]
  rw [← add_sub_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold pairSignalMean
  ring

end PosteriorPairAlgebra

theorem integrable_posterior_pair_variance {d n : ℕ} (P : FiniteMixture (Atom n) d)
    {t : ℝ} (ht : 0 < t) (j : Fin n) :
    Integrable (fun x => pairMass (P.posteriorWeight t x) j *
      (1 - pairSignMean (P.posteriorWeight t x) j ^ 2) ^ 2) (smoothed P.prior t) := by
  let V : Euc d → ℝ := fun x => (1 - pairSignMean (P.posteriorWeight t x) j ^ 2) ^ 2
  have hm : Measurable V := by
    unfold V pairSignMean pairMass
    have hp : Measurable (fun x : Euc d => P.posteriorWeight t x (some (j,true))) :=
      (P.measurable_posteriorWeight (some (j,true))).comp
      (measurable_const.prodMk measurable_id)
    have hn : Measurable (fun x : Euc d => P.posteriorWeight t x (some (j,false))) :=
      (P.measurable_posteriorWeight (some (j,false))).comp
      (measurable_const.prodMk measurable_id)
    exact (measurable_const.sub (((hp.sub hn).div (hp.add hn)).pow_const 2)).pow_const 2
  have hV (x : Euc d) : |V x| ≤ 1 := by
    have hb := abs_le.mp (abs_pairSignMean_le_one (P.posteriorWeight t x)
      (fun i => P.posteriorWeight_nonneg ht x i) j)
    dsimp only [V]
    rw [abs_sq]
    have hv := pairSignVariance_sq_le (P.posteriorWeight t x)
      (fun i => P.posteriorWeight_nonneg ht x i) j
    nlinarith [sq_nonneg (pairSignMean (P.posteriorWeight t x) j)]
  have hi (i : Atom n) : Integrable V (smoothed (Measure.dirac (P.atom i)) t) := by
    let : IsProbabilityMeasure (smoothed (Measure.dirac (P.atom i)) t) := isProbabilityMeasure_smoothed _ _
    exact (MemLp.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hV x)) :
        MemLp V 2 _).integrable one_le_two
  have hp := P.integrable_posteriorWeight_smul ht (some (j,true)) V (hi _)
  have hn := P.integrable_posteriorWeight_smul ht (some (j,false)) V (hi _)
  convert hp.add hn using 1
  funext x
  simp only [pairMass, V, smul_eq_mul, add_mul, Pi.add_apply]

theorem actual_covariance_decomposition {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (R : ℝ) (radii : Fin n → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    let P := pairMixture hd hn R radii β hβ hβ1
    let q := P.posteriorWeight t x
    (pairLabel hd hn R radii β hβ hβ1).covariance t x =
      (withinCovariance q radii + labelCovariance q R radii) • line hd 1 := by
  dsimp only
  rw [← signalCovariance_eq_within_add_label _ (fun i =>
    (pairMixture hd hn R radii β hβ hβ1).posteriorWeight_nonneg ht x i)]
  apply (pairLabel hd hn R radii β hβ hβ1).covariance_line
  intro i
  change location hd R radii i = scalarLocation R radii i • line hd 1
  rw [location_eq_line_scalar]
  ext k
  by_cases hk : k = ⟨0, hd⟩ <;> simp [line, hk]

theorem actual_gradient_decomposition {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (R : ℝ) (radii : Fin n → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    let P := pairMixture hd hn R radii β hβ hβ1
    let q := P.posteriorWeight t x
    t • gradient ((pairLabel hd hn R radii β hβ hβ1).labelMean t) x =
      (withinCovariance q radii + labelCovariance q R radii) • line hd 1 := by
  dsimp only
  rw [(pairLabel hd hn R radii β hβ hβ1).gradient_labelMean ht x,
    actual_covariance_decomposition hd hn R radii β hβ hβ1 ht x]
end
end DiffusionLower.Ambiguity
