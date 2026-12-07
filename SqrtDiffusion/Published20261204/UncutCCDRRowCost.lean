import SqrtDiffusion.Published20261204.UncutCCDRPoissonEnvelope
import SqrtDiffusion.Published20261204.UncutCCDRRow

/-! The actual uncapped physical score row is bounded by the infinite
Poisson envelope almost surely, with no deterministic budget.
No statistical approximation is used to bound this cost. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.CCDR
open SqrtDiffusion.Simulation.UnboundedAttempts
open scoped ENNReal NNReal

namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def uncutTapeCounts (w : UncutRowTape d) (i : ℕ) : ℕ :=
  (w i).2.1

theorem uncutTapeCounts_preserving (d : ℕ) :
    MeasurePreserving (uncutTapeCounts (d := d)) (uncutRowTapeLaw d) poissonStreamLaw := by
  have h1 : MeasurePreserving (fun w : UncutAttemptTape d => w.2.1)
      (uncutAttemptLaw d) (poissonMeasure 2) := by
    unfold uncutAttemptLaw countSeedLaw
    exact measurePreserving_fst.comp measurePreserving_snd
  refine ⟨Measurable.of_eval fun i => h1.measurable.comp (measurable_pi_apply i),?_⟩
  unfold uncutTapeCounts uncutRowTapeLaw poissonStreamLaw
  rw [Measure.infinitePi_map_pi _ (fun _ => h1.measurable)]
  simp only [h1.map_eq]

theorem uncutCoins_le_one_ae (d : ℕ) :
    ∀ᵐ w ∂uncutRowTapeLaw d, ∀ j, (w j).2.2.2 ≤ (1:ℝ) := by
  have h1 : MeasurePreserving (fun w : UncutAttemptTape d => w.2.2.2)
      (uncutAttemptLaw d) uniformCoin := by
    unfold uncutAttemptLaw countSeedLaw
    exact measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)
  apply ae_all_iff.mpr
  intro j
  have h0 : ∀ᵐ z ∂uniformCoin, z ≤ (1:ℝ) :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hz => hz.2
  have he : MeasurePreserving (fun w : UncutRowTape d => w j)
      (uncutRowTapeLaw d) (uncutAttemptLaw d) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => uncutAttemptLaw d) j
  exact (h1.comp he).quasiMeasurePreserving.ae h0

theorem uncutPrefixCost_eq_truePoissonPrefix (w : UncutRowTape d) (m : ℕ)
    (hbefore : ∀ j<m, (w j).2.1 ≠ 0) (hzero : (w m).2.1 = 0) :
    uncutPrefixCost (m+1) w = truePoissonPrefix (m+1) (uncutTapeCounts w) := by
  induction m generalizing w with
  | zero => simp [uncutPrefixCost,truePoissonPrefix,uncutTapeCounts,firstZeroCost,hzero]
  | succ m ih =>
    have h0 := hbefore 0 (Nat.zero_lt_succ m)
    rw [uncutPrefixCost,truePoissonPrefix_succ]
    change (w 0).2.1 + uncutPrefixCost (m+1) (fun j => w (j+1)) =
      if (w 0).2.1 = 0 then 0 else
        (w 0).2.1 + truePoissonPrefix (m+1) (uncutTapeCounts (fun j => w (j+1)))
    rw [ite_eq_right h0]
    exact congrArg ((w 0).2.1 + ·)
      (ih (fun j => w (j+1)) (fun j hj => hbefore (j+1) (Nat.succ_lt_succ hj)) hzero)

theorem uncutRow_raw_count_le_ae (score : ℝ → V → V) (t : ℝ × ℝ) (y : V) :
    ∀ᵐ w ∂uncutRowTapeLaw d,
      ((ScoreProgram.run score (uncutRowProgram t.1 t.2 y w)).2.length : ℝ≥0∞) ≤
        truePoissonEnvelope (uncutTapeCounts w)+1 := by
  classical
  filter_upwards [exists_forceMark_ae d,uncutCoins_le_one_ae d] with w hf hc
  have hcut : prefixLength (forceMark d) w = Nat.find hf+1 := by simp [prefixLength,hf]
  have hbefore (j : ℕ) (hj : j<Nat.find hf) : (w j).2.1 ≠ 0 :=
    fun h0 => Nat.find_min hf hj ⟨h0,hc j⟩
  have h0 : (w (Nat.find hf)).2.1 = 0 := (Nat.find_spec hf).1
  have hk : CallsAtMost (uncutPrefixCost (prefixLength (forceMark d) w) w+1)
      (uncutRowProgram t.1 t.2 y w) := by
    unfold uncutRowProgram
    exact CallsAtMost.call _ _ (fun _ => uncutAttempts_callsAtMost _ _ _ _ _ _ _)
  have h := hk.run_length score
  refine (show ((ScoreProgram.run score (uncutRowProgram t.1 t.2 y w)).2.length : ℝ≥0∞) ≤
      ((uncutPrefixCost (prefixLength (forceMark d) w) w+1 : ℕ):ℝ≥0∞) by exact_mod_cast h).trans ?_
  rw [Nat.cast_add,Nat.cast_one,hcut,uncutPrefixCost_eq_truePoissonPrefix w _ hbefore h0]
  exact add_le_add_left (le_iSup (fun j => (truePoissonPrefix j (uncutTapeCounts w):ℝ≥0∞)) _) _

/-- An explicit measurable majorant gives the upper expected raw row cost. -/
theorem uncutRow_raw_upper_expect (score : ℝ → V → V) (t : ℝ × ℝ) (y : V) :
    (∫⁻ w, ((ScoreProgram.run score (uncutRowProgram t.1 t.2 y w)).2.length:ℝ≥0∞)
      ∂uncutRowTapeLaw d) ≤ ENNReal.ofReal (2/poissonPaidRate)+1 := by
  have hcount := uncutTapeCounts_preserving d
  calc
    _ ≤ ∫⁻ w, truePoissonEnvelope (uncutTapeCounts w)+1 ∂uncutRowTapeLaw d :=
      lintegral_mono_ae (uncutRow_raw_count_le_ae score t y)
    _ = (∫⁻ j, truePoissonEnvelope j ∂poissonStreamLaw)+1 := by
      rw [lintegral_add_right _ measurable_const, hcount.lintegral_comp truePoissonEnvelope_measurable]
      simp
    _ ≤ _ := add_le_add_left truePoissonEnvelope_mean_bound _

/-- Score-blind finite budget recorded directly from the actual physical row tape. -/
def uncutRowTapeBudget (w : UncutRowTape d) : ℕ :=
  uncutPrefixCost (prefixLength (forceMark d) w) w+1

theorem uncutPrefixCost_measurable (m : ℕ) :
    Measurable (uncutPrefixCost (d := d) m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact ((measurable_pi_apply 0).snd.fst).add
      (ih.comp (Measurable.of_eval fun j => measurable_pi_apply (j+1)))

theorem uncutRowTapeBudget_measurable :
    Measurable (uncutRowTapeBudget (d := d)) := by
  have h : Measurable (fun p : ℕ × UncutRowTape d => uncutPrefixCost p.1 p.2) :=
    measurable_from_prod_countable_right fun n => uncutPrefixCost_measurable n
  exact (h.comp ((prefixLength_measurable (forceMark_measurable d)).prodMk measurable_id)).add_const 1

theorem uncutRow_callsAtMost (t : ℝ × ℝ) (y : V) (w : UncutRowTape d) :
    CallsAtMost (uncutRowTapeBudget w) (uncutRowProgram t.1 t.2 y w) := by
  unfold uncutRowTapeBudget uncutRowProgram
  exact CallsAtMost.call _ _ (fun _ => uncutAttempts_callsAtMost _ _ _ _ _ _ _)

/-- One common event of good physical tapes; the comparison is uniform in
all inputs and scores because neither enters this deterministic budget. -/
theorem uncutRowTapeBudget_firstZero_ae (d : ℕ) :
    ∀ᵐ w ∂uncutRowTapeLaw d,
      ∃ m, uncutRowTapeBudget w = truePoissonPrefix m (uncutTapeCounts w)+1 := by
  classical
  filter_upwards [exists_forceMark_ae d,uncutCoins_le_one_ae d] with w hf hc
  have hcut : prefixLength (forceMark d) w = Nat.find hf+1 := by simp [prefixLength,hf]
  have hbefore (j : ℕ) (hj : j<Nat.find hf) : (w j).2.1 ≠ 0 :=
    fun h0 => Nat.find_min hf hj ⟨h0,hc j⟩
  refine ⟨Nat.find hf+1,?_⟩
  rw [uncutRowTapeBudget,hcut,
    uncutPrefixCost_eq_truePoissonPrefix w _ hbefore (Nat.find_spec hf).1]

theorem uncutRowTapeBudget_mean (d : ℕ) :
    (∫⁻ w, (uncutRowTapeBudget w:ℝ≥0∞) ∂uncutRowTapeLaw d) ≤
      ENNReal.ofReal (2/poissonPaidRate)+1 := by
  have hcount := uncutTapeCounts_preserving d
  calc
    _ ≤ ∫⁻ w, truePoissonEnvelope (uncutTapeCounts w)+1 ∂uncutRowTapeLaw d := by
      apply lintegral_mono_ae
      filter_upwards [uncutRowTapeBudget_firstZero_ae d] with w ⟨m,hm⟩
      rw [hm,Nat.cast_add,Nat.cast_one]
      exact add_le_add_left (le_iSup (fun j => (truePoissonPrefix j (uncutTapeCounts w):ℝ≥0∞)) m) _
    _ = (∫⁻ j, truePoissonEnvelope j ∂poissonStreamLaw)+1 := by
      rw [lintegral_add_right _ measurable_const,hcount.lintegral_comp truePoissonEnvelope_measurable]
      simp
    _ ≤ _ := add_le_add_left truePoissonEnvelope_mean_bound _

theorem uncutRowTapeBudget_exp (d : ℕ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (poissonPaidRate*(uncutRowTapeBudget w:ℝ)))
      ∂uncutRowTapeLaw d) ≤ ENNReal.ofReal (Real.exp sharpRowExpCoeff) := by
  let C := ENNReal.ofReal (Real.exp poissonPaidRate)
  have hm : Measurable (fun w : UncutRowTape d => truePoissonExpEnvelope (uncutTapeCounts w)) :=
    truePoissonExpEnvelope_measurable.comp (uncutTapeCounts_preserving d).measurable
  calc
    _ ≤ ∫⁻ w, truePoissonExpEnvelope (uncutTapeCounts w)*C ∂uncutRowTapeLaw d := by
      apply lintegral_mono_ae
      filter_upwards [uncutRowTapeBudget_firstZero_ae d] with w ⟨m,hm⟩
      rw [hm,Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul_left (le_iSup (fun j =>
        ENNReal.ofReal (Real.exp (poissonPaidRate*(truePoissonPrefix j (uncutTapeCounts w):ℝ)))) m) C
    _ = (∫⁻ j, truePoissonExpEnvelope j ∂poissonStreamLaw)*C := by
      rw [lintegral_mul_const C hm,(uncutTapeCounts_preserving d).lintegral_comp
        truePoissonExpEnvelope_measurable]
    _ ≤ 2*C := mul_le_mul_left truePoissonExpEnvelope_bound C
    _ = _ := by rw [sharpRowExpCoeff,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
