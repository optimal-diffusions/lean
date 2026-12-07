import SqrtDiffusion.Algorithm.NovemberDyadicThresholdSum
import SqrtDiffusion.Algorithm.NovemberGridRecording
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Pathwise backward-window charging for the actual November aligned grid.
The outside-exception charge implication is an input. This file makes no
claim about its stochastic supplier or the number of algorithm steps. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.BackwardCharging
open SqrtDiffusion.Algorithm.UniformDyadicSelector

variable {N J : ℕ}

/-- A candidate's duration is the same length used by the selector. -/
theorem physicalLength_eq_step (hf : ℝ) (j : Level J) :
    physicalLength hf j = step hf j.val := rfl

/-- Existing finite-site admissibility is exactly the selector's alignment
and in-horizon test once levels have type `Level J`. -/
theorem admissible_iff_allowed (i : Site N) (j : Level J) :
    admissible i j ↔ Allowed N J i.val j.val :=
  ⟨fun h => ⟨Nat.le_of_lt_succ j.isLt,h⟩,fun h => h.2⟩

/-- Interior admissible pair in `eq:counting-interior-pairs`. The inequality
`A₀ h ≤ h_c` is written multiplicatively here. -/
def InteriorAligned (a hf A₀ : ℝ) (i : Site N) (j : Level J) : Prop :=
  admissible i j ∧ hf < physicalLength hf j ∧ A₀*physicalLength hf j ≤ step hf J ∧
    a ≤ physicalTime a hf i-physicalLength hf j ∧
    physicalTime a hf i+A₀*physicalLength hf j ≤ a+(N:ℝ)*hf

theorem interior_iff_paper (a hf : ℝ) {A₀ : ℝ} (hA₀ : 0 < A₀) (i : Site N) (j : Level J) :
    InteriorAligned a hf A₀ i j ↔
      admissible i j ∧ hf < physicalLength hf j ∧ physicalLength hf j ≤ step hf J/A₀ ∧
      a ≤ physicalTime a hf i-physicalLength hf j ∧
      physicalTime a hf i+A₀*physicalLength hf j ≤ a+(N:ℝ)*hf := by
  unfold InteriorAligned
  rw [le_div_iff₀ hA₀,mul_comm (physicalLength hf j) A₀]

/-- The half-open backward window partitions that scale exactly. The
paper's closed backward window has the same Lebesgue integral. -/
def backwardWindow (a hf : ℝ) (i : Site N) (j : Level J) : Set ℝ :=
  Ioc (physicalTime a hf i-physicalLength hf j) (physicalTime a hf i)

theorem measurableSet_backwardWindow (a hf : ℝ) (i : Site N) (j : Level J) :
    MeasurableSet (backwardWindow a hf i j) := measurableSet_Ioc

theorem lintegral_backwardWindow_eq_closed (a hf : ℝ) (i : Site N) (j : Level J)
    (g : ℝ → ℝ≥0∞) :
    (∫⁻ r in backwardWindow a hf i j,g r) =
      ∫⁻ r in Icc (physicalTime a hf i-physicalLength hf j) (physicalTime a hf i),g r := by
  unfold backwardWindow
  rw [restrict_Ioc_eq_restrict_Icc]

/-- Distinct aligned starts at a fixed level are separated by at least
one whole dyadic length in fine-grid cells. -/
theorem aligned_index_gap {i k : Site N} {j : Level J} (hi : admissible i j)
    (hk : admissible k j) (hik : i.val < k.val) : i.val+lengthSlots j ≤ k.val := by
  obtain ⟨u,hu⟩ := hi.1
  obtain ⟨v,hv⟩ := hk.1
  have huv : u < v := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (lengthSlots j) h
    rw [← hu,← hv] at hm
    exact (not_le_of_gt hik) hm
  rw [hu,hv]
  calc
    _ = lengthSlots j*(u+1) := (Nat.mul_succ ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ huv

/-- At a fixed level, the half-open backward windows are pairwise disjoint. -/
theorem backwardWindow_pairwiseDisjoint (a : ℝ) {hf : ℝ} (hhf : 0 ≤ hf)
    (j : Level J) (W : Finset (Site N)) (hW : ∀ i ∈ W,admissible i j) :
    Set.PairwiseDisjoint (↑W : Set (Site N)) (fun i => backwardWindow a hf i j) := by
  have sep (i k : Site N) (hi : admissible i j) (hk : admissible k j) (hlt : i.val < k.val) :
      Disjoint (backwardWindow a hf i j) (backwardWindow a hf k j) := by
    have hg := aligned_index_gap hi hk hlt
    have hr : (i.val:ℝ)+(lengthSlots j:ℝ) ≤ (k.val:ℝ) := by exact_mod_cast hg
    have ht : physicalTime a hf i ≤ physicalTime a hf k-physicalLength hf j := by
      unfold physicalTime physicalLength
      nlinarith only [mul_le_mul_of_nonneg_right hr hhf]
    refine Set.disjoint_left.mpr ?_
    intro r hi' hk'
    exact (not_lt_of_ge (hi'.2.trans ht)) hk'.1
  intro i hi k hk hne
  have hn : i.val ≠ k.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hn with h|h
  · exact sep i k (hW i hi) (hW k hk) h
  · exact (sep k i (hW k hk) (hW i hi) h).symm

/-- A window of an interior pair fits in the actual physical horizon. -/
theorem backwardWindow_subset_horizon (a : ℝ) {hf : ℝ} (hhf : 0 ≤ hf)
    (i : Site N) (j : Level J) (hleft : a ≤ physicalTime a hf i-physicalLength hf j) :
    backwardWindow a hf i j ⊆ Icc a (a+(N:ℝ)*hf) := by
  intro r hr
  have hu : (i.val:ℝ) ≤ (N:ℝ) := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have ht : physicalTime a hf i ≤ a+(N:ℝ)*hf := by
    unfold physicalTime
    exact add_le_add_right (mul_le_mul_of_nonneg_right hu hhf) a
  exact ⟨hleft.trans hr.1.le,hr.2.trans ht⟩

/-- Summing over any chosen subset of aligned interior starts at a fixed
level does not cost overlap multiplicity. -/
theorem sum_lintegral_backwardWindow_le_horizon (a : ℝ) {hf : ℝ} (hhf : 0 ≤ hf)
    (j : Level J) (W : Finset (Site N)) (hW : ∀ i ∈ W,admissible i j)
    (hleft : ∀ i ∈ W,a ≤ physicalTime a hf i-physicalLength hf j) (g : ℝ → ℝ≥0∞) :
    (∑ i ∈ W,∫⁻ r in backwardWindow a hf i j,g r) ≤ ∫⁻ r in Icc a (a+(N:ℝ)*hf),g r := by
  rw [← lintegral_biUnion_finset (backwardWindow_pairwiseDisjoint a hhf j W hW)
    (fun i _ => measurableSet_backwardWindow a hf i j) g]
  apply lintegral_mono_set
  intro r hr
  rcases mem_iUnion.mp hr with ⟨i,hi⟩
  rcases mem_iUnion.mp hi with ⟨hWi,hr⟩
  exact backwardWindow_subset_horizon a hhf i j (hleft i hWi) hr

/-- The numerator indicator in the paper's backward charge. -/
def occupationIndicator (hf σ A₀ : ℝ) (j : Level J) (F : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  if 4*σ/(A₀*physicalLength hf j) < F r then 1 else 0

theorem measurable_occupationIndicator (hf σ A₀ : ℝ) (j : Level J) {F : ℝ → ℝ}
    (hF : Measurable F) : Measurable (occupationIndicator hf σ A₀ j F) := by
  unfold occupationIndicator
  exact Measurable.ite (measurableSet_lt measurable_const hF) measurable_const measurable_const

/-- The actual `2/h` weight used to charge a bisected candidate. -/
def backwardChargeWeight (hf σ A₀ : ℝ) (j : Level J) (F : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2/physicalLength hf j)*occupationIndicator hf σ A₀ j F r

theorem measurable_backwardChargeWeight (hf σ A₀ : ℝ) (j : Level J) {F : ℝ → ℝ}
    (hF : Measurable F) : Measurable (backwardChargeWeight hf σ A₀ j F) :=
  measurable_const.mul (measurable_occupationIndicator hf σ A₀ j hF)

/-- The half-open weighted-integral implementation is the manuscript's
closed-interval charge, including its exact normalization. -/
theorem lintegral_backwardWindow_eq_paper_charge (a hf σ A₀ : ℝ) (i : Site N) (j : Level J)
    {F : ℝ → ℝ} (hF : Measurable F) :
    (∫⁻ r in backwardWindow a hf i j,backwardChargeWeight hf σ A₀ j F r) =
      ENNReal.ofReal (2/physicalLength hf j)*
        (∫⁻ r in Icc (physicalTime a hf i-physicalLength hf j) (physicalTime a hf i),
          occupationIndicator hf σ A₀ j F r) := by
  rw [lintegral_backwardWindow_eq_closed]
  exact lintegral_const_mul _ (measurable_occupationIndicator hf σ A₀ j hF)

/-- Geometric overlap across *all* scales, after the exact factor two in
the charge. This leaves `A₀/σ` with no hidden logarithmic factor. -/
theorem sum_backwardChargeWeight_le {hf σ A₀ : ℝ} (hhf : 0 < hf) (hσ : 0 < σ) (hA₀ : 0 < A₀)
    {F : ℝ → ℝ} (r : ℝ) (hFr : 0 ≤ F r) :
    (∑ j : Level J,backwardChargeWeight hf σ A₀ j F r) ≤ ENNReal.ofReal ((A₀/σ)*F r) := by
  classical
  let w : ℕ → ℝ := fun j => if 4*σ/(A₀*step hf j) < F r then (step hf j)⁻¹ else 0
  have hw (j : ℕ) : 0 ≤ w j := by
    unfold w
    split_ifs
    · exact inv_nonneg.mpr (step_pos hhf j).le
    · exact le_rfl
  have hweight (j : Level J) : backwardChargeWeight hf σ A₀ j F r = ENNReal.ofReal (2*w j.val) := by
    unfold backwardChargeWeight occupationIndicator w
    rw [physicalLength_eq_step]
    split_ifs <;> simp [div_eq_mul_inv]
  simp_rw [hweight]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (by norm_num) (hw j.val))]
  apply ENNReal.ofReal_le_ofReal
  rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ 2*(A₀*F r/(2*σ)) := mul_le_mul_of_nonneg_left
      (sum_inv_step_above_paper_threshold hhf hσ hA₀ hFr J) (by norm_num)
    _ = _ := by ring

/-- The heavy *interior* candidates at one fixed scale; they need not
have been visited by the algorithm. -/
def interiorAboveStarts (a hf σ A₀ : ℝ) (F : ℝ → ℝ) (j : Level J) : Finset (Site N) := by
  classical
  exact Finset.univ.filter (fun i => InteriorAligned a hf A₀ i j ∧
    σ/(4*physicalLength hf j) < F (physicalTime a hf i))

/-- The count in the interior part of the manuscript's deterministic double sum. -/
def interiorAboveCount (N J : ℕ) (a hf σ A₀ : ℝ) (F : ℝ → ℝ) : ℕ :=
  ∑ j : Level J,(interiorAboveStarts (N := N) a hf σ A₀ F j).card

/-- At a fixed scale, disjoint windows bound the heavy count by the integral
of a single scale weight over the full time horizon. -/
theorem interiorAboveStarts_le_charge {a hf σ A₀ : ℝ} (hhf : 0 ≤ hf) {F : ℝ → ℝ}
    (j : Level J)
    (hcharge : ∀ i : Site N,InteriorAligned a hf A₀ i j →
      σ/(4*physicalLength hf j) < F (physicalTime a hf i) →
      (1:ℝ≥0∞) ≤ ∫⁻ r in backwardWindow a hf i j,backwardChargeWeight hf σ A₀ j F r) :
    ((interiorAboveStarts (N := N) a hf σ A₀ F j).card : ℝ≥0∞) ≤
      ∫⁻ r in Icc a (a+(N:ℝ)*hf),backwardChargeWeight hf σ A₀ j F r := by
  classical
  let W := interiorAboveStarts (N := N) a hf σ A₀ F j
  have hW (i : Site N) (hi : i ∈ W) :
      InteriorAligned a hf A₀ i j ∧ σ/(4*physicalLength hf j) < F (physicalTime a hf i) :=
    (Finset.mem_filter.mp hi).2
  calc
    (W.card:ℝ≥0∞) = ∑ i ∈ W,(1:ℝ≥0∞) := by simp
    _ ≤ ∑ i ∈ W,∫⁻ r in backwardWindow a hf i j,backwardChargeWeight hf σ A₀ j F r :=
      Finset.sum_le_sum (fun i hi => hcharge i (hW i hi).1 (hW i hi).2)
    _ ≤ _ := sum_lintegral_backwardWindow_le_horizon a hhf j W
      (fun i hi => (hW i hi).1.1) (fun i hi => (hW i hi).1.2.2.2.1) _

/-- Deterministic interior backward-window charging, in nonnegative-integral
form. The only outside-exception input is the literal closed-window charge
for each heavy candidate. No stochastic tail or actual step count is used. -/
theorem interiorAboveCount_le_occupation_ennreal (N J : ℕ) {a hf σ A₀ : ℝ}
    (hhf : 0 < hf) (hσ : 0 < σ) (hA₀ : 0 < A₀) {F : ℝ → ℝ}
    (hF : Measurable F) (hF₀ : ∀ r,0 ≤ F r)
    (hcharge : ∀ (j : Level J) (i : Site N),InteriorAligned a hf A₀ i j →
      σ/(4*physicalLength hf j) < F (physicalTime a hf i) →
      (1:ℝ≥0∞) ≤ ENNReal.ofReal (2/physicalLength hf j)*
        (∫⁻ r in Icc (physicalTime a hf i-physicalLength hf j) (physicalTime a hf i),
          occupationIndicator hf σ A₀ j F r)) :
    (interiorAboveCount N J a hf σ A₀ F : ℝ≥0∞) ≤
      ENNReal.ofReal (A₀/σ)*(∫⁻ r in Icc a (a+(N:ℝ)*hf),ENNReal.ofReal (F r)) := by
  classical
  let S := Icc a (a+(N:ℝ)*hf)
  have hclosed (j : Level J) (i : Site N) (hi : InteriorAligned a hf A₀ i j)
      (hhi : σ/(4*physicalLength hf j) < F (physicalTime a hf i)) :
      (1:ℝ≥0∞) ≤ ∫⁻ r in backwardWindow a hf i j,backwardChargeWeight hf σ A₀ j F r := by
    rw [lintegral_backwardWindow_eq_paper_charge a hf σ A₀ i j hF]
    exact hcharge j i hi hhi
  rw [interiorAboveCount,Nat.cast_sum]
  calc
    _ ≤ ∑ j : Level J,∫⁻ r in S,backwardChargeWeight hf σ A₀ j F r :=
      Finset.sum_le_sum (fun j _ => interiorAboveStarts_le_charge hhf.le j (hclosed j))
    _ = ∫⁻ r in S,∑ j : Level J,backwardChargeWeight hf σ A₀ j F r :=
      (lintegral_finsetSum _ (fun j _ => measurable_backwardChargeWeight hf σ A₀ j hF)).symm
    _ ≤ ∫⁻ r in S,ENNReal.ofReal ((A₀/σ)*F r) :=
      lintegral_mono (fun r => sum_backwardChargeWeight_le hhf hσ hA₀ r (hF₀ r))
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A₀/σ)]
      exact lintegral_const_mul _ hF.ennreal_ofReal

/-- The complementary indicator defining the bad occupation event. -/
def lowOccupationIndicator (hf σ A₀ : ℝ) (j : Level J) (F : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  if F r ≤ 4*σ/(A₀*physicalLength hf j) then 1 else 0

theorem measurable_lowOccupationIndicator (hf σ A₀ : ℝ) (j : Level J) {F : ℝ → ℝ}
    (hF : Measurable F) : Measurable (lowOccupationIndicator hf σ A₀ j F) := by
  unfold lowOccupationIndicator
  exact Measurable.ite (measurableSet_le hF measurable_const) measurable_const measurable_const

/-- In the actual Lebesgue window, low and high occupation add to exactly
`h`, including ties on the low side as in the paper. -/
theorem lintegral_low_add_high_eq_length (a hf σ A₀ : ℝ) (i : Site N) (j : Level J)
    {F : ℝ → ℝ} (hF : Measurable F) :
    let W := Icc (physicalTime a hf i-physicalLength hf j) (physicalTime a hf i)
    (∫⁻ r in W,lowOccupationIndicator hf σ A₀ j F r)+
      (∫⁻ r in W,occupationIndicator hf σ A₀ j F r) = ENNReal.ofReal (physicalLength hf j) := by
  dsimp only
  let W := Icc (physicalTime a hf i-physicalLength hf j) (physicalTime a hf i)
  change (∫⁻ r in W,lowOccupationIndicator hf σ A₀ j F r)+
      (∫⁻ r in W,occupationIndicator hf σ A₀ j F r) = _
  rw [← lintegral_add_left (measurable_lowOccupationIndicator hf σ A₀ j hF)]
  have hsum (r : ℝ) : lowOccupationIndicator hf σ A₀ j F r+occupationIndicator hf σ A₀ j F r = 1 := by
    by_cases h : F r ≤ 4*σ/(A₀*physicalLength hf j)
    · simp [lowOccupationIndicator,occupationIndicator,h,not_lt_of_ge h]
    · simp [lowOccupationIndicator,occupationIndicator,h,lt_of_not_ge h]
  simp_rw [hsum,lintegral_const,Measure.restrict_apply_univ,one_mul]
  unfold W
  rw [Real.volume_Icc]
  congr 1
  ring

/-- Outside the bad event, the normalized low occupation is at most one
half. The literal closed-window `2/h` charge then follows deterministically. -/
theorem paper_charge_of_normalized_low_le_half {a hf σ A₀ : ℝ} (hhf : 0 < hf)
    (i : Site N) (j : Level J) {F : ℝ → ℝ} (hF : Measurable F) :
    let W := Icc (physicalTime a hf i-physicalLength hf j) (physicalTime a hf i)
    ENNReal.ofReal (1/physicalLength hf j)*(∫⁻ r in W,lowOccupationIndicator hf σ A₀ j F r) ≤
        ENNReal.ofReal (1/2) →
    (1:ℝ≥0∞) ≤ ENNReal.ofReal (2/physicalLength hf j)*(∫⁻ r in W,occupationIndicator hf σ A₀ j F r) := by
  dsimp only
  intro hlow
  let s := physicalLength hf j
  let W := Icc (physicalTime a hf i-s) (physicalTime a hf i)
  let L := ∫⁻ r in W,lowOccupationIndicator hf σ A₀ j F r
  let H := ∫⁻ r in W,occupationIndicator hf σ A₀ j F r
  have hs : 0 < s := step_pos hhf j.val
  have hsum : L+H = ENNReal.ofReal s := lintegral_low_add_high_eq_length a hf σ A₀ i j hF
  have hcancel : ENNReal.ofReal s * ENNReal.ofReal (1/s) = 1 := by
    rw [← ENNReal.ofReal_mul hs.le,show s*(1/s)=1 by field_simp,ENNReal.ofReal_one]
  have hL : L ≤ ENNReal.ofReal (s/2) := by
    calc L = ENNReal.ofReal s * (ENNReal.ofReal (1/s)*L) := by rw [← mul_assoc,hcancel,one_mul]
         _ ≤ ENNReal.ofReal s * ENNReal.ofReal (1/2) := by gcongr
         _ = _ := by rw [← ENNReal.ofReal_mul hs.le]; congr 1; ring
  have hhalf : ENNReal.ofReal (s/2)+ENNReal.ofReal (s/2) = ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hH : ENNReal.ofReal (s/2) ≤ H :=
    ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top
      (hhalf.trans_le (hsum.symm.trans_le (add_le_add hL le_rfl)))
  calc (1:ℝ≥0∞) = ENNReal.ofReal (2/s)*ENNReal.ofReal (s/2) := by
         rw [← ENNReal.ofReal_mul (by positivity),show (2/s)*(s/2)=1 by field_simp,ENNReal.ofReal_one]
       _ ≤ _ := by gcongr

/-- Bochner form of the pathwise charge when the actual occupation is
integrable. The separate ENNReal result still applies if it is infinite. -/
theorem interiorAboveCount_le_occupation (N J : ℕ) {a hf σ A₀ : ℝ}
    (hhf : 0 < hf) (hσ : 0 < σ) (hA₀ : 0 < A₀) {F : ℝ → ℝ}
    (hF : Measurable F) (hF₀ : ∀ r,0 ≤ F r) (hFI : IntegrableOn F (Icc a (a+(N:ℝ)*hf)))
    (hcharge : ∀ (j : Level J) (i : Site N),InteriorAligned a hf A₀ i j →
      σ/(4*physicalLength hf j) < F (physicalTime a hf i) →
      (1:ℝ≥0∞) ≤ ENNReal.ofReal (2/physicalLength hf j)*
        (∫⁻ r in Icc (physicalTime a hf i-physicalLength hf j) (physicalTime a hf i),
          occupationIndicator hf σ A₀ j F r)) :
    (interiorAboveCount N J a hf σ A₀ F : ℝ) ≤
      (A₀/σ)*(∫ r in Icc a (a+(N:ℝ)*hf),F r) := by
  have hR : (0:ℝ) ≤ ∫ r in Icc a (a+(N:ℝ)*hf),F r := integral_nonneg hF₀
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hR)).mp
  rw [ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hFI (Filter.Eventually.of_forall hF₀)]
  exact interiorAboveCount_le_occupation_ennreal N J hhf hσ hA₀ hF hF₀ hcharge

/-- The deterministic claim in ordinary real notation, on the complement
of the actual low-occupation event at every heavy interior candidate.
No probabilistic estimate of that event is part of this theorem. -/
theorem interiorAboveCount_le_occupation_of_not_bad (N J : ℕ) {a hf σ A₀ : ℝ}
    (hhf : 0 < hf) (hσ : 0 < σ) (hA₀ : 0 < A₀) {F : ℝ → ℝ}
    (hF : Measurable F) (hF₀ : ∀ r,0 ≤ F r) (hFI : IntegrableOn F (Icc a (a+(N:ℝ)*hf)))
    (houtside : ∀ (j : Level J) (i : Site N),InteriorAligned a hf A₀ i j →
      σ/(4*physicalLength hf j) < F (physicalTime a hf i) →
      (1/physicalLength hf j)*
        (∫ r in Icc (physicalTime a hf i-physicalLength hf j) (physicalTime a hf i),
          if F r ≤ 4*σ/(A₀*physicalLength hf j) then (1:ℝ) else 0) ≤ 1/2) :
    (interiorAboveCount N J a hf σ A₀ F : ℝ) ≤
      (A₀/σ)*(∫ r in Icc a (a+(N:ℝ)*hf),F r) := by
  apply interiorAboveCount_le_occupation N J hhf hσ hA₀ hF hF₀ hFI
  intro j i hi hlarge
  apply paper_charge_of_normalized_low_le_half hhf i j hF
  let W := Icc (physicalTime a hf i-physicalLength hf j) (physicalTime a hf i)
  let g : ℝ → ℝ := fun r => if F r ≤ 4*σ/(A₀*physicalLength hf j) then 1 else 0
  have hgM : Measurable g :=
    Measurable.ite (measurableSet_le hF measurable_const) measurable_const measurable_const
  have hg₀ (r : ℝ) : 0 ≤ g r := by unfold g; split_ifs <;> norm_num
  have hgI : IntegrableOn g W := by
    unfold W
    exact (integrable_const (1:ℝ)).mono' hgM.aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => by unfold g; split_ifs <;> norm_num)
  have hg : (fun r => ENNReal.ofReal (g r)) = lowOccupationIndicator hf σ A₀ j F := by
    funext r
    unfold g lowOccupationIndicator
    split_ifs <;> simp
  have h := ENNReal.ofReal_le_ofReal (houtside j i hi hlarge)
  change ENNReal.ofReal ((1/physicalLength hf j)*(∫ r in W,g r)) ≤ _ at h
  have hs : 0 < physicalLength hf j := step_pos hhf j.val
  rw [ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hgI (Filter.Eventually.of_forall hg₀),hg] at h
  exact h

end SqrtDiffusion.NovemberGridPadding.BackwardCharging
