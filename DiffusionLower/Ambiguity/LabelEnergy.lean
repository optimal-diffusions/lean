import DiffusionLower.Ambiguity.SourceSeparation
import DiffusionLower.Ambiguity.WithinPair
import DiffusionLower.Ambiguity.GeometricScales
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Small-noise energy of posterior label uncertainty

Finite weighted covariance is controlled by the error of any reference-label
choice, before averaging the actual nearest-center Gaussian experiment.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace DiffusionLower.Ambiguity

section FiniteCovariance

variable {ι : Type*} [Fintype ι]

/-- The finite weighted covariance of two scalar label quantities. -/
def finiteLabelCovariance (w θ μ : ι → ℝ) : ℝ :=
  (∑ i, w i * θ i * μ i) - (∑ i, w i * θ i) * (∑ i, w i * μ i)

/-- Finite weighted Cauchy--Schwarz, including zero weights. -/
theorem weighted_sum_mul_sq_le (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * f i * g i) ^ 2 ≤
      (∑ i, w i * f i ^ 2) * (∑ i, w i * g i ^ 2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (s := Finset.univ) (f := fun i => w i * f i ^ 2) (g := fun i => w i * g i ^ 2)
  · intro i _; exact mul_nonneg (hw i) (sq_nonneg _)
  · intro i _; exact mul_nonneg (hw i) (sq_nonneg _)
  · intro i _; nlinarith [sq_nonneg (w i * f i * g i)]

/-- Centering a finite probability vector has the genuine variance identity. -/
theorem weighted_centered_sq (w f : ι → ℝ) (hsum : ∑ i, w i = 1) :
    (∑ i, w i * (f i - ∑ j, w j * f j) ^ 2) =
      (∑ i, w i * f i ^ 2) - (∑ i, w i * f i) ^ 2 := by
  let m := ∑ j, w j * f j
  calc
    _ = ∑ i, (w i * f i ^ 2 - 2 * m * (w i * f i) + m ^ 2 * w i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [m]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
      dsimp [m]
      ring

/-- Reference centering in the signal coordinate leaves covariance unchanged. -/
theorem finiteLabelCovariance_eq_centered (w θ μ : ι → ℝ)
    (hsum : ∑ i, w i = 1) (k : ι) :
    finiteLabelCovariance w θ μ =
      ∑ i, w i * (θ i - ∑ j, w j * θ j) * (μ i - μ k) := by
  let m := ∑ j, w j * θ j
  have heq : (∑ i, w i * (θ i - ∑ j, w j * θ j) * (μ i - μ k)) =
      ∑ i, (w i * θ i * μ i - m * (w i * μ i) - μ k * (w i * θ i) +
        m * μ k * w i) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [m]
    ring
  rw [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  dsimp [finiteLabelCovariance, m]
  ring

/-- A bounded sign statistic has weighted variance at most one. -/
theorem weighted_sign_variance_le_one (w θ : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hθ : ∀ i, |θ i| ≤ 1) :
    (∑ i, w i * (θ i - ∑ j, w j * θ j) ^ 2) ≤ 1 := by
  rw [weighted_centered_sq w θ hsum]
  have hs : (∑ i, w i * θ i ^ 2) ≤ ∑ i, w i := by
    apply Finset.sum_le_sum
    intro i _
    have hi := abs_le.mp (hθ i)
    have hsq : θ i ^ 2 ≤ 1 := by nlinarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq (hw i)
  rw [hsum] at hs
  nlinarith [sq_nonneg (∑ i, w i * θ i)]

/-- All signal means are at most distance 2M from a reference signal mean. -/
theorem weighted_signal_reference_sq_le (w μ : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) {M : ℝ} (_hM : 0 ≤ M) (hμ : ∀ i, |μ i| ≤ M) (k : ι) :
    (∑ i, w i * (μ i - μ k) ^ 2) ≤ 4 * M ^ 2 * (1 - w k) := by
  classical
  have hs : (∑ i, w i * (μ i - μ k) ^ 2) ≤
      ∑ i, (4 * M ^ 2 * w i - if i = k then 4 * M ^ 2 * w k else 0) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = k
    · simp [hi]
    · simp only [hi, ite_false, sub_zero]
      have hiμ := abs_le.mp (hμ i)
      have hkμ := abs_le.mp (hμ k)
      have hsq : (μ i - μ k) ^ 2 ≤ 4 * M ^ 2 := by
        nlinarith [sq_nonneg (2 * M - (μ i - μ k)), sq_nonneg (2 * M + (μ i - μ k))]
      nlinarith [mul_le_mul_of_nonneg_left hsq (hw i)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum] at hs
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one, mul_sub] using hs

/-- A finite posterior covariance is controlled by the error of any chosen
label, including a maximizing posterior label or a concrete decoder. -/
theorem finiteLabelCovariance_sq_le_reference_error (w θ μ : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hθ : ∀ i, |θ i| ≤ 1) {M : ℝ} (hM : 0 ≤ M) (hμ : ∀ i, |μ i| ≤ M) (k : ι) :
    finiteLabelCovariance w θ μ ^ 2 ≤ 4 * M ^ 2 * (1 - w k) := by
  rw [finiteLabelCovariance_eq_centered w θ μ hsum k]
  have hcs := weighted_sum_mul_sq_le w
    (fun i => θ i - ∑ j, w j * θ j) (fun i => μ i - μ k) hw
  have hvθ := weighted_sign_variance_le_one w θ hw hsum hθ
  have hvμ := weighted_signal_reference_sq_le w μ hw hsum hM hμ k
  have hμnonneg : 0 ≤ ∑ i, w i * (μ i - μ k) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hm := mul_le_mul_of_nonneg_right hvθ hμnonneg
  nlinarith

end FiniteCovariance

/-- Pair labels, with a distinguished background label. -/
abbrev PairIndex (n : ℕ) := Option (Fin n)

/-- A fixed finite tie order for pair-center decoding. -/
noncomputable abbrev pairIndexLinearOrder (n : ℕ) : LinearOrder (PairIndex n) :=
  LinearOrder.lift' (Fintype.equivFin (PairIndex n)) (Fintype.equivFin (PairIndex n)).injective

/-- Forget the sign of an atom, retaining its pair label. -/
def atomPairIndex {n : ℕ} : Atom n → PairIndex n
  | none => none
  | some (j, _) => some j

/-- The center of each source pair, including center zero for the background. -/
def pairCenter {n : ℕ} (R : ℝ) : PairIndex n → ℝ
  | none => 0
  | some j => ((j.val : ℝ) + 1) * R

/-- All distinct source centers are separated by the center spacing. -/
theorem pairCenter_separated {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (i j : PairIndex n) (hij : i ≠ j) : R ≤ |pairCenter (n := n) R i - pairCenter (n := n) R j| := by
  cases i with
  | none =>
    cases j with
    | none => exact False.elim (hij rfl)
    | some j =>
      simp only [pairCenter, zero_sub, abs_neg]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val) hR]
  | some i =>
    cases j with
    | none =>
      simp only [pairCenter, sub_zero]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val) hR]
    | some j =>
      have hne : i ≠ j := fun h => hij (congrArg some h)
      simpa only [pairCenter] using center_separation hR i j hne

/-- The source atom is at most r away from its own center. -/
theorem atom_center_distance_le {n : ℕ} {R r : ℝ} (radii : Fin n → ℝ)
    (hr : 0 ≤ r) (hradii : ∀ j, |radii j| ≤ r) (i : Atom n) :
    |scalarLocation R radii i - pairCenter (n := n) R (atomPairIndex i)| ≤ r := by
  cases i with
  | none => simpa only [scalarLocation, atomPairIndex, pairCenter, sub_self, abs_zero] using hr
  | some p =>
    rcases p with ⟨j, s⟩
    simp only [scalarLocation, atomPairIndex, pairCenter, add_sub_cancel_left, abs_mul, abs_sign, one_mul]
    exact hradii j

/-- A source atom's label is recognized whenever its Gaussian displacement is
less than R/4. This is a statement about the concrete nearest-center decoder. -/
theorem nearest_center_correct {n : ℕ} [LinearOrder (PairIndex n)] {R r x : ℝ} (radii : Fin n → ℝ)
    (hr : 0 ≤ r) (hR : 0 < R) (hradii : ∀ j, |radii j| ≤ r) (hsep : 4 * r ≤ R)
    (i : Atom n) (hx : |x - scalarLocation R radii i| < R / 4) :
    nearestAtom (pairCenter (n := n) R) x = atomPairIndex i := by
  apply nearestAtom_eq_of_close (r := R / 2)
  · intro j hj
    have h := pairCenter_separated hR.le j (atomPairIndex i) hj
    linarith
  · have htri := abs_sub_le x (scalarLocation R radii i) (pairCenter (n := n) R (atomPairIndex i))
    have hd := atom_center_distance_le (R := R) radii hr hradii i
    linarith

/-- Actual Gaussian error probability of the concrete label decoder. -/
theorem gaussian_nearest_center_error {n : ℕ} [LinearOrder (PairIndex n)] {R r σ : ℝ} (radii : Fin n → ℝ)
    (hr : 0 ≤ r) (hR : 0 < R) (hσ : 0 < σ) (hradii : ∀ j, |radii j| ≤ r)
    (hsep : 4 * r ≤ R) (i : Atom n) :
    (gaussianReal 0 1).real {g | nearestAtom (pairCenter (n := n) R)
      (scalarLocation R radii i + σ * g) ≠ atomPairIndex i} ≤
      2 * Real.exp (-((R / (4 * σ)) ^ 2) / 2) := by
  have hs : {g : ℝ | nearestAtom (pairCenter (n := n) R)
      (scalarLocation R radii i + σ * g) ≠ atomPairIndex i} ⊆ {g | R / (4 * σ) ≤ |g|} := by
    intro g hg
    by_contra hn
    have hg' : |g| < R / (4 * σ) := lt_of_not_ge hn
    have hnoise : |scalarLocation R radii i + σ * g - scalarLocation R radii i| < R / 4 := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hσ]
      have h := (lt_div_iff₀ (show 0 < 4 * σ by positivity)).mp hg'
      nlinarith
    exact hg (nearest_center_correct radii hr hR hradii hsep i hnoise)
  exact (measureReal_mono hs).trans (gaussian_abs_tail_le (by positivity))

/-- Posterior mass of each actual pair label, including the background. -/
def groupedWeight {n : ℕ} (q : Atom n → ℝ) : PairIndex n → ℝ
  | none => q none
  | some j => pairMass q j

/-- Posterior sign mean in each actual pair label. -/
noncomputable def groupedTheta {n : ℕ} (q : Atom n → ℝ) : PairIndex n → ℝ
  | none => 0
  | some j => pairSignMean q j

/-- Posterior signal mean in each actual pair label. -/
noncomputable def groupedMu {n : ℕ} (q : Atom n → ℝ) (R : ℝ) (radii : Fin n → ℝ) : PairIndex n → ℝ
  | none => 0
  | some j => pairSignalMean q R radii j

theorem groupedWeight_nonneg {n : ℕ} (q : Atom n → ℝ) (hq : ∀ i, 0 ≤ q i)
    (i : PairIndex n) : 0 ≤ groupedWeight q i := by
  cases i with
  | none => exact hq none
  | some j => exact pairMass_nonneg q hq j

theorem sum_groupedWeight {n : ℕ} (q : Atom n → ℝ) (hsum : ∑ i, q i = 1) :
    ∑ i : PairIndex n, groupedWeight q i = 1 := by
  simpa only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
    groupedWeight, pairMass] using hsum

theorem abs_groupedTheta_le {n : ℕ} (q : Atom n → ℝ) (hq : ∀ i, 0 ≤ q i)
    (i : PairIndex n) : |groupedTheta q i| ≤ 1 := by
  cases i with
  | none => norm_num [groupedTheta]
  | some j => exact abs_pairSignMean_le_one q hq j

theorem finiteLabelCovariance_grouped_eq {n : ℕ} (q : Atom n → ℝ)
    (R : ℝ) (radii : Fin n → ℝ) :
    finiteLabelCovariance (groupedWeight q) (groupedTheta q) (groupedMu q R radii) =
      labelCovariance q R radii := by
  simp only [finiteLabelCovariance, Fintype.sum_option, groupedWeight, groupedTheta,
    groupedMu, mul_zero, zero_add, labelCovariance]

/-- Actual conditional pair means obey the same source atom bound. -/
theorem abs_groupedMu_le {n : ℕ} (hn : 0 < n) (q : Atom n → ℝ) (hq : ∀ i, 0 ≤ q i)
    {R r : ℝ} (_hr : 0 ≤ r) (hR : 0 ≤ R) (hsep : 4 * r ≤ R)
    (radii : Fin n → ℝ) (hr0 : ∀ j, 0 ≤ radii j) (hrhi : ∀ j, radii j ≤ r)
    (i : PairIndex n) : |groupedMu q R radii i| ≤ 2 * (n : ℝ) * R := by
  cases i with
  | none => simp only [groupedMu, abs_zero]; positivity
  | some j =>
    have hθ := abs_pairSignMean_le_one q hq j
    have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hrad : |radii j * pairSignMean q j| ≤ r := by
      rw [abs_mul, abs_of_nonneg (hr0 j)]
      exact (mul_le_mul_of_nonneg_left hθ (hr0 j)).trans (by simpa only [mul_one] using hrhi j)
    have hcenter : 0 ≤ ((j.val : ℝ) + 1) * R := by positivity
    have hb := (abs_add_le (((j.val : ℝ) + 1) * R) (radii j * pairSignMean q j)).trans
      (add_le_add (le_refl |((j.val : ℝ) + 1) * R|) hrad)
    rw [abs_of_nonneg hcenter] at hb
    change |((j.val : ℝ) + 1) * R + radii j * pairSignMean q j| ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hj hR, mul_le_mul_of_nonneg_right hn1 hR]

/-- Pointwise label covariance bound for the actual grouped posterior. -/
theorem labelCovariance_sq_le_decoder_error {n : ℕ} (hn : 0 < n)
    (q : Atom n → ℝ) (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1)
    {R r : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hsep : 4 * r ≤ R)
    (radii : Fin n → ℝ) (hr0 : ∀ j, 0 ≤ radii j) (hrhi : ∀ j, radii j ≤ r)
    (k : PairIndex n) :
    labelCovariance q R radii ^ 2 ≤ 4 * (2 * (n : ℝ) * R) ^ 2 * (1 - groupedWeight q k) := by
  rw [← finiteLabelCovariance_grouped_eq]
  exact finiteLabelCovariance_sq_le_reference_error _ _ _ (groupedWeight_nonneg q hq)
    (sum_groupedWeight q hsum) (abs_groupedTheta_le q hq) (by positivity)
    (abs_groupedMu_le hn q hq hr hR hsep radii hr0 hrhi) k

/-- Concrete zero-one label loss for a decoder. -/
def pairIndexLoss {n : ℕ} {X : Type*} (D : X → PairIndex n) (k : PairIndex n) (x : X) : ℝ :=
  if D x = k then 0 else 1

theorem groupedWeight_eq_sum {n : ℕ} (q : Atom n → ℝ) (k : PairIndex n) :
    groupedWeight q k = ∑ i : Atom n, if atomPairIndex i = k then q i else 0 := by
  cases k with
  | none => simp [groupedWeight, Fintype.sum_option, atomPairIndex]
  | some k => simp [groupedWeight, pairMass, Fintype.sum_option, Fintype.sum_prod_type,
      atomPairIndex, Finset.sum_add_distrib]

/-- The posterior label error is exactly a weighted sum of actual atom losses. -/
theorem one_sub_groupedWeight_eq_loss {n : ℕ} (q : Atom n → ℝ) (hsum : ∑ i, q i = 1)
    (k : PairIndex n) :
    1 - groupedWeight q k = ∑ i : Atom n, q i * (if k = atomPairIndex i then 0 else 1) := by
  conv_lhs => rw [groupedWeight_eq_sum, ← hsum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : atomPairIndex i = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- Actual atom losses are measurable under a measurable finite decoder. -/
theorem measurable_pairIndexLoss {n : ℕ} {X : Type*} [MeasurableSpace X]
    [MeasurableSpace (PairIndex n)] [MeasurableSingletonClass (PairIndex n)]
    (D : X → PairIndex n) (hD : Measurable D) (k : PairIndex n) :
    Measurable (pairIndexLoss D k) := by
  apply Measurable.ite (hD (measurableSet_singleton k)) measurable_const measurable_const

/-- Zero-one loss is genuinely integrable under each actual component Gaussian. -/
theorem integrable_pairIndexLoss_component {d n : ℕ}
    [MeasurableSpace (PairIndex n)] [MeasurableSingletonClass (PairIndex n)]
    (D : Euc d → PairIndex n) (hD : Measurable D) (k : PairIndex n) (a : Euc d) (t : ℝ) :
    Integrable (pairIndexLoss D k) (smoothed (Measure.dirac a) t) := by
  let : IsProbabilityMeasure (smoothed (Measure.dirac a) t) := isProbabilityMeasure_smoothed _ _
  apply (MemLp.of_bound (measurable_pairIndexLoss D hD k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall ?_) : MemLp (pairIndexLoss D k) 2 _).integrable one_le_two
  intro x
  dsimp [pairIndexLoss]
  split <;> norm_num

/-- Posterior label-error averaging against the actual physical smoothed law. -/
theorem integral_posterior_label_error {d n : ℕ}
    [MeasurableSpace (PairIndex n)] [MeasurableSingletonClass (PairIndex n)]
    (P : FiniteMixture (Atom n) d) {t : ℝ} (ht : 0 < t)
    (D : Euc d → PairIndex n) (hD : Measurable D) :
    (∫ x, 1 - groupedWeight (P.posteriorWeight t x) (D x) ∂smoothed P.prior t) =
      ∑ i : Atom n, P.weight i * ∫ x, pairIndexLoss D (atomPairIndex i) x
        ∂smoothed (Measure.dirac (P.atom i)) t := by
  have hI (i : Atom n) : Integrable
      (fun x => P.posteriorWeight t x i * pairIndexLoss D (atomPairIndex i) x) (smoothed P.prior t) := by
    simpa only [smul_eq_mul] using P.integrable_posteriorWeight_smul ht i
      (pairIndexLoss D (atomPairIndex i)) (integrable_pairIndexLoss_component D hD _ _ _)
  have heq : (fun x => 1 - groupedWeight (P.posteriorWeight t x) (D x)) =
      fun x => ∑ i : Atom n, P.posteriorWeight t x i * pairIndexLoss D (atomPairIndex i) x := by
    funext x
    exact one_sub_groupedWeight_eq_loss _ (P.posteriorWeight_sum ht x) (D x)
  rw [heq, integral_finsetSum _ (fun i _ => hI i)]
  apply Finset.sum_congr rfl
  intro i _
  exact P.integral_posteriorWeight_smul ht i (pairIndexLoss D (atomPairIndex i))

/-- The actual posterior label error is integrable, before its expectation is used. -/
theorem integrable_posterior_label_error {d n : ℕ}
    [MeasurableSpace (PairIndex n)] [MeasurableSingletonClass (PairIndex n)]
    (P : FiniteMixture (Atom n) d) {t : ℝ} (ht : 0 < t)
    (D : Euc d → PairIndex n) (hD : Measurable D) :
    Integrable (fun x => 1 - groupedWeight (P.posteriorWeight t x) (D x)) (smoothed P.prior t) := by
  have hI (i : Atom n) : Integrable
      (fun x => P.posteriorWeight t x i * pairIndexLoss D (atomPairIndex i) x) (smoothed P.prior t) := by
    simpa only [smul_eq_mul] using P.integrable_posteriorWeight_smul ht i
      (pairIndexLoss D (atomPairIndex i)) (integrable_pairIndexLoss_component D hD _ _ _)
  have heq : (fun x => 1 - groupedWeight (P.posteriorWeight t x) (D x)) =
      fun x => ∑ i : Atom n, P.posteriorWeight t x i * pairIndexLoss D (atomPairIndex i) x := by
    funext x
    exact one_sub_groupedWeight_eq_loss _ (P.posteriorWeight_sum ht x) (D x)
  rw [heq]
  exact integrable_finsetSum _ (fun i _ => hI i)

/-- Gaussian label error under each actual d-dimensional source atom. -/
theorem component_nearest_center_loss_le {d n : ℕ} [LinearOrder (PairIndex n)]
    (hd : 0 < d) {R r t : ℝ} (radii : Fin n → ℝ)
    (hr : 0 ≤ r) (hR : 0 < R) (ht : 0 < t) (hradii : ∀ j, |radii j| ≤ r)
    (hsep : 4 * r ≤ R) (i : Atom n) :
    (∫ x, pairIndexLoss (fun x : Euc d => nearestAtom (pairCenter (n := n) R) (x ⟨0, hd⟩))
      (atomPairIndex i) x ∂smoothed (Measure.dirac (location hd R radii i)) t) ≤
      2 * Real.exp (-((R / (4 * Real.sqrt t)) ^ 2) / 2) := by
  let : MeasurableSpace (PairIndex n) := ⊤
  let f : ℝ → ℝ := pairIndexLoss (nearestAtom (pairCenter (n := n) R)) (atomPairIndex i)
  have hf : Measurable f := measurable_pairIndexLoss _ (measurable_nearestAtom _) _
  rw [location_eq_line_scalar]
  change (∫ x, f (x ⟨0, hd⟩) ∂smoothed
    (Measure.dirac (line hd (scalarLocation R radii i))) t) ≤ _
  rw [integral_smoothed_dirac_first hd _ _ f hf]
  let E : Set ℝ := {g | nearestAtom (pairCenter (n := n) R)
    (scalarLocation R radii i + Real.sqrt t * g) ≠ atomPairIndex i}
  have hG : Measurable (fun g => nearestAtom (pairCenter (n := n) R)
      (scalarLocation R radii i + Real.sqrt t * g)) := (measurable_nearestAtom _).comp (by fun_prop)
  have hE : MeasurableSet E := (hG (measurableSet_singleton (atomPairIndex i))).compl
  have heq : (fun g => f (scalarLocation R radii i + Real.sqrt t * g)) =
      E.indicator (fun _ => (1 : ℝ)) := by
    funext g
    by_cases h : nearestAtom (pairCenter (n := n) R) (scalarLocation R radii i + Real.sqrt t * g) = atomPairIndex i
    · simp [f, pairIndexLoss, E, h]
    · simp [f, pairIndexLoss, E, h]
  rw [heq, integral_indicator_const 1 hE]
  simp only [smul_eq_mul, mul_one]
  exact gaussian_nearest_center_error radii hr hR (Real.sqrt_pos.mpr ht) hradii hsep i

/-- The actual posterior label error is bounded by the concrete Gaussian
nearest-center error, with genuine posterior averaging. -/
theorem actual_posterior_label_error_le {d n : ℕ} [LinearOrder (PairIndex n)]
    (hd : 0 < d) (hn : 0 < n) {R r t β : ℝ} (radii : Fin n → ℝ)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hr : 0 ≤ r) (hR : 0 < R) (ht : 0 < t)
    (hradii : ∀ j, |radii j| ≤ r) (hsep : 4 * r ≤ R) :
    let P := pairMixture hd hn R radii β hβ hβ1
    (∫ x, 1 - groupedWeight (P.posteriorWeight t x)
      (nearestAtom (pairCenter (n := n) R) (x ⟨0, hd⟩)) ∂smoothed P.prior t) ≤
      2 * Real.exp (-((R / (4 * Real.sqrt t)) ^ 2) / 2) := by
  let : MeasurableSpace (PairIndex n) := ⊤
  intro P
  let D : Euc d → PairIndex n := fun x => nearestAtom (pairCenter (n := n) R) (x ⟨0, hd⟩)
  have hD : Measurable D := (measurable_nearestAtom _).comp (by fun_prop)
  rw [integral_posterior_label_error P ht D hD]
  calc
    _ ≤ ∑ i : Atom n, P.weight i * (2 * Real.exp (-((R / (4 * Real.sqrt t)) ^ 2) / 2)) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg i)
      exact component_nearest_center_loss_le hd radii hr hR ht hradii hsep i
    _ = _ := by rw [← Finset.sum_mul, P.weight_sum, one_mul]

/-- The grouped covariance is a genuine measurable function of measurable
atom posterior probabilities; zero pair masses cause no measurability gap. -/
theorem measurable_labelCovariance {n : ℕ} {X : Type*} [MeasurableSpace X]
    (q : X → Atom n → ℝ) (hq : ∀ i, Measurable (fun x => q x i))
    (R : ℝ) (radii : Fin n → ℝ) : Measurable (fun x => labelCovariance (q x) R radii) := by
  unfold labelCovariance pairSignalMean pairSignMean pairMass
  fun_prop

set_option maxHeartbeats 1200000 in
/-- Actual label energy at every positive noise variance. This is the
small-noise Gaussian-decoding bound before source-parameter absorption. -/
theorem actual_label_energy_le_gaussian_tail {d n : ℕ} [LinearOrder (PairIndex n)]
    (hd : 0 < d) (hn : 0 < n) {R r t β : ℝ} (radii : Fin n → ℝ)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hr : 0 ≤ r) (hR : 0 < R) (ht : 0 < t)
    (hr0 : ∀ j, 0 ≤ radii j) (hrhi : ∀ j, radii j ≤ r) (hsep : 4 * r ≤ R) :
    let P := pairMixture hd hn R radii β hβ hβ1
    (∫ x, labelCovariance (P.posteriorWeight t x) R radii ^ 2 ∂smoothed P.prior t) / t ≤
      32 * (n : ℝ) ^ 2 * (R ^ 2 / t) * Real.exp (-(R ^ 2 / t) / 32) := by
  let : MeasurableSpace (PairIndex n) := ⊤
  intro P
  let : IsProbabilityMeasure (smoothed P.prior t) := isProbabilityMeasure_smoothed _ _
  let D : Euc d → PairIndex n := fun x => nearestAtom (pairCenter (n := n) R) (x ⟨0, hd⟩)
  let C : ℝ := 4 * (2 * (n : ℝ) * R) ^ 2
  have hD : Measurable D := (measurable_nearestAtom _).comp (by fun_prop)
  have hqi (i : Atom n) : Measurable (fun x => P.posteriorWeight t x i) :=
    (P.measurable_posteriorWeight i).comp (measurable_const.prodMk measurable_id)
  have hV : Measurable (fun x => labelCovariance (P.posteriorWeight t x) R radii) :=
    measurable_labelCovariance _ hqi R radii
  have hpoint (x : Euc d) : labelCovariance (P.posteriorWeight t x) R radii ^ 2 ≤
      C * (1 - groupedWeight (P.posteriorWeight t x) (D x)) :=
    labelCovariance_sq_le_decoder_error hn _ (P.posteriorWeight_nonneg ht x)
      (P.posteriorWeight_sum ht x) hr hR.le hsep radii hr0 hrhi (D x)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hVbound (x : Euc d) : ‖labelCovariance (P.posteriorWeight t x) R radii ^ 2‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hw := groupedWeight_nonneg _ (P.posteriorWeight_nonneg ht x) (D x)
    nlinarith [hpoint x]
  have hVI : Integrable (fun x => labelCovariance (P.posteriorWeight t x) R radii ^ 2)
      (smoothed P.prior t) :=
    (MemLp.of_bound (hV.pow_const 2).aestronglyMeasurable C
      (Filter.Eventually.of_forall hVbound) : MemLp
        (fun x => labelCovariance (P.posteriorWeight t x) R radii ^ 2) 2 _).integrable one_le_two
  have hEI := integrable_posterior_label_error P ht D hD
  have hE := actual_posterior_label_error_le hd hn radii hβ hβ1 hr hR ht
    (fun j => by simpa only [abs_of_nonneg (hr0 j)] using hrhi j) hsep
  have henergy : (∫ x, labelCovariance (P.posteriorWeight t x) R radii ^ 2 ∂smoothed P.prior t) ≤
      C * (2 * Real.exp (-((R / (4 * Real.sqrt t)) ^ 2) / 2)) := by
    calc
      _ ≤ ∫ x, C * (1 - groupedWeight (P.posteriorWeight t x) (D x)) ∂smoothed P.prior t :=
        integral_mono hVI (hEI.const_mul C) hpoint
      _ = C * ∫ x, 1 - groupedWeight (P.posteriorWeight t x) (D x) ∂smoothed P.prior t :=
        integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hE hC
  have heq : -((R / (4 * Real.sqrt t)) ^ 2) / 2 = -(R ^ 2 / t) / 32 := by
    rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
    field_simp
    ring
  calc
    _ ≤ (C * (2 * Real.exp (-((R / (4 * Real.sqrt t)) ^ 2) / 2))) / t :=
      div_le_div_of_nonneg_right henergy ht.le
    _ = _ := by rw [heq]; dsimp [C]; ring

/-- Center covariance in the sign coordinate and around any scalar reference
in the signal coordinate. -/
theorem finiteLabelCovariance_eq_centered_const {ι : Type*} [Fintype ι]
    (w θ μ : ι → ℝ) (hsum : ∑ i, w i = 1) (c : ℝ) :
    finiteLabelCovariance w θ μ =
      ∑ i, w i * (θ i - ∑ j, w j * θ j) * (μ i - c) := by
  let m := ∑ j, w j * θ j
  have heq : (∑ i, w i * (θ i - ∑ j, w j * θ j) * (μ i - c)) =
      ∑ i, (w i * θ i * μ i - m * (w i * μ i) - c * (w i * θ i) + m * c * w i) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [m]
    ring
  rw [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  dsimp [finiteLabelCovariance, m]
  ring

/-- The large-noise covariance bound retains the weak sign square rather
than the classification error. No bound on the sign values is required. -/
theorem finiteLabelCovariance_sq_le_signSquare {ι : Type*} [Fintype ι]
    (w θ μ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    {M : ℝ} (_hM : 0 ≤ M) (hμ : ∀ i, |μ i| ≤ M) :
    finiteLabelCovariance w θ μ ^ 2 ≤ M ^ 2 * ∑ i, w i * θ i ^ 2 := by
  rw [finiteLabelCovariance_eq_centered_const w θ μ hsum (∑ j, w j * μ j)]
  have hcs := weighted_sum_mul_sq_le w
    (fun i => θ i - ∑ j, w j * θ j) (fun i => μ i - ∑ j, w j * μ j) hw
  have hθ : (∑ i, w i * (θ i - ∑ j, w j * θ j) ^ 2) ≤ ∑ i, w i * θ i ^ 2 := by
    rw [weighted_centered_sq w θ hsum]
    nlinarith [sq_nonneg (∑ i, w i * θ i)]
  have hμsq : (∑ i, w i * μ i ^ 2) ≤ M ^ 2 := by
    calc
      _ ≤ ∑ i, w i * M ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := abs_le.mp (hμ i)
        have hsq : μ i ^ 2 ≤ M ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left hsq (hw i)
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  have hμvar : (∑ i, w i * (μ i - ∑ j, w j * μ j) ^ 2) ≤ M ^ 2 := by
    rw [weighted_centered_sq w μ hsum]
    nlinarith [sq_nonneg (∑ i, w i * μ i)]
  have hvμ : 0 ≤ ∑ i, w i * (μ i - ∑ j, w j * μ j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have heθ : 0 ≤ ∑ i, w i * θ i ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hmul := mul_le_mul hθ hμvar hvμ heθ
  nlinarith

/-- Large-noise covariance comparison for the actual pair grouping. -/
theorem labelCovariance_sq_le_signSquare {n : ℕ} (q : Atom n → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1) (R : ℝ) (radii : Fin n → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hμ : ∀ i, |groupedMu q R radii i| ≤ M) :
    labelCovariance q R radii ^ 2 ≤ M ^ 2 * ∑ j, pairMass q j * pairSignMean q j ^ 2 := by
  rw [← finiteLabelCovariance_grouped_eq]
  simpa only [Fintype.sum_option, groupedWeight, groupedTheta, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add] using
      finiteLabelCovariance_sq_le_signSquare (groupedWeight q) (groupedTheta q) (groupedMu q R radii)
        (groupedWeight_nonneg q hq) (sum_groupedWeight q hsum) hM hμ

/-- Genuine square integrability of the actual label covariance, independent
of the later real energy bound. -/
theorem integrable_actual_labelCovariance_sq {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) {R r t β : ℝ} (radii : Fin n → ℝ)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hr : 0 ≤ r) (hR : 0 ≤ R) (ht : 0 < t)
    (hr0 : ∀ j, 0 ≤ radii j) (hrhi : ∀ j, radii j ≤ r) (hsep : 4 * r ≤ R) :
    let P := pairMixture hd hn R radii β hβ hβ1
    Integrable (fun x => labelCovariance (P.posteriorWeight t x) R radii ^ 2) (smoothed P.prior t) := by
  intro P
  let : IsProbabilityMeasure (smoothed P.prior t) := isProbabilityMeasure_smoothed _ _
  have hqi (i : Atom n) : Measurable (fun x => P.posteriorWeight t x i) :=
    (P.measurable_posteriorWeight i).comp (measurable_const.prodMk measurable_id)
  have hV := measurable_labelCovariance _ hqi R radii
  apply (MemLp.of_bound (hV.pow_const 2).aestronglyMeasurable (4 * (2 * (n : ℝ) * R) ^ 2)
    (Filter.Eventually.of_forall ?_) : MemLp
      (fun x => labelCovariance (P.posteriorWeight t x) R radii ^ 2) 2 _).integrable one_le_two
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hp := labelCovariance_sq_le_decoder_error hn _ (P.posteriorWeight_nonneg ht x)
    (P.posteriorWeight_sum ht x) hr hR hsep radii hr0 hrhi none
  have hw := groupedWeight_nonneg _ (P.posteriorWeight_nonneg ht x) none
  nlinarith [mul_nonneg (sq_nonneg (2 * (n : ℝ) * R)) hw]

set_option maxHeartbeats 1200000 in
/-- The source small-noise label energy, with original spacing, geometric
radii, actual posteriors and every numerical absorption discharged. -/
theorem source_small_noise_label_energy {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) {A δ β t : ℝ}
    (hA : 128 ≤ A) (hδ : 0 < δ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 < t) (htM : t ≤ atomBound A n δ β * largestRadius δ n) :
    let R := centerSpacing A n δ β
    let radii : Fin n → ℝ := fun j => pairRadius δ j.val
    let P := pairMixture hd hn R radii β hβ.le hβ1
    (∫ x, labelCovariance (P.posteriorWeight t x) R radii ^ 2 ∂smoothed P.prior t) / t ≤
      (32 * 24 * (64 : ℝ) ^ 4) * β / n := by
  let : LinearOrder (PairIndex n) := pairIndexLinearOrder n
  intro R radii P
  have hr : 0 < largestRadius δ n := pairRadius_pos hδ (n - 1)
  have hR : 0 < R := lt_of_lt_of_le (mul_pos (by linarith : 0 < A) hr)
    (spacing_ge_mul_radius (by linarith) hn hβ hβ1)
  have hsep : 4 * largestRadius δ n ≤ R :=
    (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ A) hr.le).trans
      (spacing_ge_mul_radius (by linarith) hn hβ hβ1)
  have h := actual_label_energy_le_gaussian_tail hd hn radii hβ.le hβ1 hr.le hR ht
    (fun j => pairRadius_nonneg δ j.val) pairRadius_le_largest hsep
  have hz := small_noise_z_lower_bound hn hA hδ hβ hβ1 ht htM
  have hnum := small_label_energy_numerical hn hβ hβ1 hz
  change (n : ℝ) ^ 2 * (R ^ 2 / t) * Real.exp (-(R ^ 2 / t) / 32) ≤
    (24 * (64 : ℝ) ^ 4) * β / n at hnum
  change (∫ x, labelCovariance (P.posteriorWeight t x) R radii ^ 2 ∂smoothed P.prior t) / t ≤ _ at h
  calc
    _ ≤ 32 * (n : ℝ) ^ 2 * (R ^ 2 / t) * Real.exp (-(R ^ 2 / t) / 32) := h
    _ ≤ (32 * 24 * (64 : ℝ) ^ 4) * β / n := by
      convert mul_le_mul_of_nonneg_left hnum (by norm_num : (0 : ℝ) ≤ 32) using 1 <;> ring

end DiffusionLower.Ambiguity
