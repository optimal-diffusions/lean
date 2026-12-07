import SqrtDiffusion.Published20261204.UnboundedAttempts
import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLPaid
import SqrtDiffusion.Algorithm.NovemberFORSSourceCrop

/-! Literal uncapped CCDR raw row, at the same deterministic clocks as the
published heat-row code. The finite type of the score tree uses a random
score-blind first-zero prefix, not a deterministic rejection cutoff. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.CCDR
open SqrtDiffusion.Simulation.UnboundedAttempts
open scoped ENNReal NNReal

namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

abbrev UncutAttemptTape (d : ℕ) := EuclideanSpace ℝ (Fin d) × CountSeed (FactorTape d)
abbrev UncutRowTape (d : ℕ) := ℕ → UncutAttemptTape d

def uncutAttemptLaw (d : ℕ) : Measure (UncutAttemptTape d) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (countSeedLaw (factorLaw d))

instance uncutAttemptLaw_probability (d : ℕ) :
    IsProbabilityMeasure (uncutAttemptLaw d) := by
  unfold uncutAttemptLaw
  infer_instance

def uncutRowTapeLaw (d : ℕ) : Measure (UncutRowTape d) :=
  Measure.infinitePi (fun _ : ℕ => uncutAttemptLaw d)

instance uncutRowTapeLaw_probability (d : ℕ) :
    IsProbabilityMeasure (uncutRowTapeLaw d) := by
  unfold uncutRowTapeLaw
  infer_instance

def forceMark (d : ℕ) : Set (UncutAttemptTape d) :=
  {w | w.2.1 = 0 ∧ w.2.2.2 ≤ 1}

theorem forceMark_measurable (d : ℕ) : MeasurableSet (forceMark d) :=
  ((measurableSet_singleton (0:ℕ)).preimage measurable_snd.fst).inter
    (measurableSet_le measurable_snd.snd.snd measurable_const)

theorem forceMark_mass (d : ℕ) :
    uncutAttemptLaw d (forceMark d) = ENNReal.ofReal (Real.exp (-2)) := by
  have hrect : forceMark d =
      (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ
        (({0} : Set ℕ) ×ˢ ((Set.univ : Set (ℕ → FactorTape d)) ×ˢ Set.Iic (1:ℝ))) := by
    ext w
    simp [forceMark]
  rw [hrect,uncutAttemptLaw,countSeedLaw,Measure.prod_prod,Measure.prod_prod,Measure.prod_prod]
  simp only [measure_univ,one_mul,uniformCoin_Iic 1 zero_le_one le_rfl,ENNReal.ofReal_one,mul_one]
  simpa using (poissonMeasure_singleton (2:ℝ≥0) 0)

theorem exists_forceMark_ae (d : ℕ) :
    ∀ᵐ w ∂uncutRowTapeLaw d, ∃ j, w j ∈ forceMark d :=
  has_hit_ae (uncutAttemptLaw d) (forceMark_measurable d) (by
    rw [forceMark_mass]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))

def uncutCandidate (τ : ℝ) (g : V) (w : UncutAttemptTape d) : V :=
  g+Real.sqrt τ • w.1

def uncutDecode (τ : ℝ) (g : V) (w : UncutAttemptTape d) :
    V × CountSeed (FactorTape d) :=
  (uncutCandidate τ g w,w.2)

theorem uncutDecode_preserving (τ : ℝ) (g : V) :
    MeasurePreserving (uncutDecode τ g) (uncutAttemptLaw d)
      ((sourceProposal τ g).prod (countSeedLaw (factorLaw d))) :=
  (sourceProposal_preserving τ g).prod (MeasurePreserving.id _)

def uncutRawAccept (u τ : ℝ) (score : ℝ → V → V) (g D : V)
    (w : UncutAttemptTape d) : Bool :=
  uncutAccept (physicalFORSWeight 1 u τ score g D) (uncutDecode τ g w)

theorem forceMark_subset_rawAccept (u τ : ℝ) (score : ℝ → V → V) (g D : V) :
    forceMark d ⊆ acceptanceEvent (uncutRawAccept u τ score g D) := by
  intro w hw
  have h0 : w.2.1 = 0 := hw.1
  have hu : w.2.2.2 ≤ 1 := hw.2
  have hmark : markProduct (physicalFORSWeight 1 u τ score g D)
      (uncutCandidate τ g w) w.2.1 w.2.2.1 = 1 := by
    rw [h0]
    unfold markProduct
    apply Finset.prod_eq_one
    intro i _
    have hi : i.val < 0 := Finset.mem_range.mp i.property
    omega
  have hp := hu.trans_eq hmark.symm
  simp only [acceptanceEvent,mem_ofPred_eq,uncutRawAccept,uncutAccept,guardedAccept,ite_true,uncutDecode]
  exact ite_eq_left hp

private theorem markProduct_fin (wt : V → FactorTape d → ℝ) (x : V) (j : ℕ)
    (tape : ℕ → FactorTape d) :
    (∏ i : Fin j, wt x (tape i)) = markProduct wt x j tape := by
  rw [Fin.prod_univ_eq_prod_range (fun i => wt x (tape i)) j]
  unfold markProduct
  rw [← Finset.prod_attach (Finset.range j),Finset.attach_eq_univ]

/-- Each visited attempt pays exactly K raw cool-score factor instructions,
with its original Poisson draw K; there is no test against a Poisson cap. -/
def uncutAttempts (u τ : ℝ) (g D safe : V) : ℕ → UncutRowTape d → ScoreProgram (Fin d) V
  | 0,_ => .done safe
  | m+1, w =>
    let z := w 0
    let x := uncutCandidate τ g z
    (factorProduct 1 u τ g x D (List.ofFn (fun i : Fin z.2.1 => packFactor (z.2.2.1 i)))).bind
      fun p => if z.2.2.2 ≤ p then .done x
      else uncutAttempts u τ g D safe m (fun j => w (j+1))

theorem uncutAttempts_run_prefix (u τ : ℝ) (score : ℝ → V → V) (g D safe : V)
    (m : ℕ) (w : UncutRowTape d) :
    (ScoreProgram.run score (uncutAttempts u τ g D safe m w)).1 =
      runPrefix (acceptanceEvent (uncutRawAccept u τ score g D)) (uncutCandidate τ g) safe m w := by
  classical
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    rw [uncutAttempts,run_bind]
    dsimp only
    rw [factorProduct_readout_onOfFn,markProduct_fin,runPrefix]
    simp only [acceptanceEvent,mem_ofPred_eq,uncutRawAccept,uncutAccept,guardedAccept,uncutDecode,
      ite_true]
    by_cases h : (w 0).2.2.2 ≤ markProduct (physicalFORSWeight 1 u τ score g D)
        (uncutCandidate τ g (w 0)) (w 0).2.1 (w 0).2.2.1
    · simp [h,ScoreProgram.run]
    · simpa [h,acceptanceEvent,uncutRawAccept,uncutAccept,guardedAccept,uncutDecode] using
        ih (fun j => w (j+1))

/-- Budget on one fixed physical tape, using the actual Poisson count
of each predrawn attempt up to the score-blind endpoint. -/
def uncutPrefixCost : ℕ → UncutRowTape d → ℕ
  | 0,_ => 0
  | m+1,w => (w 0).2.1 + uncutPrefixCost m (fun j => w (j+1))

theorem uncutAttempts_callsAtMost (u τ : ℝ) (g D safe : V)
    (m : ℕ) (w : UncutRowTape d) :
    CallsAtMost (uncutPrefixCost m w) (uncutAttempts u τ g D safe m w) := by
  induction m generalizing w with
  | zero => exact CallsAtMost.done _ _
  | succ m ih =>
    rw [uncutAttempts,uncutPrefixCost]
    have h := factorProduct_bounded 1 u τ g (uncutCandidate τ g (w 0)) D
      (List.ofFn (fun i : Fin (w 0).2.1 => packFactor ((w 0).2.2.1 i)))
    rw [List.length_ofFn] at h
    refine h.bind _ (fun p => ?_)
    split
    · exact CallsAtMost.done _ _
    · exact ih _

def uncutRowProgram (uHot uCool : ℝ) (y : V) (w : UncutRowTape d) : ScoreProgram (Fin d) V :=
  .call (physicalQuery uHot y) fun raw =>
    let tHot := Oracle.noiseVariance uHot
    let Δ := tHot - Oracle.noiseVariance uCool
    let g := y+Δ • raw
    let D := y+tHot • raw
    uncutAttempts uCool (pairVariance uHot uCool) g D y (prefixLength (forceMark d) w) w

theorem uncutRowProgram_run_ae (score : ℝ → V → V) (t : ℝ × ℝ) (y : V) :
    ∀ᵐ w ∂uncutRowTapeLaw d,
      (ScoreProgram.run score (uncutRowProgram t.1 t.2 y w)).1 =
      firstOutput (acceptanceEvent (uncutRawAccept t.2 (pairVariance t.1 t.2) score
        (implementedCenter score t y) (implementedHotDenoiser score t y)))
        (uncutCandidate (pairVariance t.1 t.2) (implementedCenter score t y)) y w := by
  filter_upwards [exists_forceMark_ae d] with w hw
  simp only [uncutRowProgram,ScoreProgram.run,physicalQuery_point]
  change (ScoreProgram.run score (uncutAttempts t.2 (pairVariance t.1 t.2)
    (implementedCenter score t y) (implementedHotDenoiser score t y) y
    (prefixLength (forceMark d) w) w)).1 = _
  rw [uncutAttempts_run_prefix]
  exact runPrefix_force_eq_firstOutput (forceMark_subset_rawAccept _ _ _ _ _) _ _ _ hw

/-- Joint measurability on the real row state and the physical infinite
tape. This does not replace the interpreted score-program output by an
unrelated measurable version. -/
theorem uncutRowProgram_joint_measurable (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (t : ℝ × ℝ) :
    Measurable (fun p : V × UncutRowTape d =>
      (ScoreProgram.run score (uncutRowProgram t.1 t.2 p.1 p.2)).1) := by
  let τ := pairVariance t.1 t.2
  let g := implementedCenter score t
  let D := implementedHotDenoiser score t
  let X := fun p : V × UncutAttemptTape d => uncutCandidate τ (g p.1) p.2
  let ac := fun p : V × UncutAttemptTape d => uncutRawAccept t.2 τ score (g p.1) (D p.1) p.2
  have hX : Measurable X :=
    ((measurable_implementedCenter score hs t).comp measurable_fst).add
      ((measurable_const_smul _).comp measurable_snd.fst)
  have ha : Measurable ac :=
    (measurable_guardedAccept (fun _ => true)
      (fun (z : V × V) => implementedWeight score t z.1 z.2)
      (measurable_implementedWeight score hs t)).comp
        ((measurable_fst.prodMk hX).prodMk measurable_snd.snd)
  have he :
      (fun p : V × UncutRowTape d => (ScoreProgram.run score (uncutRowProgram t.1 t.2 p.1 p.2)).1) =
      fun p : V × UncutRowTape d => runPrefix {a | ac (p.1,a)=true}
        (fun a => X (p.1,a)) p.1 (prefixLength (forceMark d) p.2) p.2 := by
    funext p
    simp only [uncutRowProgram,ScoreProgram.run,physicalQuery_point]
    exact uncutAttempts_run_prefix t.2 τ score (g p.1) (D p.1) p.1 _ _
  rw [he]
  exact runPrefix_stopped_joint_measurable ac ha X hX id measurable_id (forceMark_measurable d)

/-- The same actual raw uncut program has exactly the existing analytic
uncapped row law; not a total-variation limit or a capped comparison. -/
theorem uncutRowProgram_outputLaw (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (t : ℝ × ℝ) (y : V) :
    (uncutRowTapeLaw d).map (fun w => (ScoreProgram.run score (uncutRowProgram t.1 t.2 y w)).1) =
      uncutPhysicalFORSRow score t y := by
  let g := implementedCenter score t y
  let D := implementedHotDenoiser score t y
  let τ := pairVariance t.1 t.2
  let f := uncutDecode τ g
  let μ := (sourceProposal τ g).prod (countSeedLaw (factorLaw d))
  let ac := uncutAccept (physicalFORSWeight 1 t.2 τ score g D)
  let W := fun w : UncutRowTape d => fun i : ℕ => f (w i)
  have hf : MeasurePreserving f (uncutAttemptLaw d) μ := uncutDecode_preserving τ g
  have hac : Measurable ac := measurable_guardedAccept _ _
    (physicalFORSWeight_measurable 1 t.2 τ score hs g D)
  have hmW : Measurable W := Measurable.of_eval fun i => hf.measurable.comp (measurable_pi_apply i)
  have hW : (uncutRowTapeLaw d).map W = Measure.infinitePi (fun _ : ℕ => μ) := by
    unfold uncutRowTapeLaw W
    rw [Measure.infinitePi_map_pi _ (fun _ => hf.measurable)]
    simp only [hf.map_eq]
  have hp : μ (acceptanceEvent ac) ≠ 0 := by
    rw [← hf.map_eq,Measure.map_apply hf.measurable (measurableSet_acceptanceEvent ac hac)]
    change uncutAttemptLaw d (acceptanceEvent (uncutRawAccept t.2 τ score g D)) ≠ 0
    have h := measure_mono (forceMark_subset_rawAccept t.2 τ score g D)
      (μ := uncutAttemptLaw d)
    rw [forceMark_mass] at h
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) h).ne'
  rw [Measure.map_congr (uncutRowProgram_run_ae score t y)]
  change (uncutRowTapeLaw d).map (firstOutput (acceptanceEvent ac) Prod.fst y ∘ W) =
    normalizedAccepted μ ac Prod.fst
  rw [← Measure.map_map
    (firstOutput_measurable (measurableSet_acceptanceEvent ac hac) Prod.fst measurable_fst y)
    hmW,hW]
  exact infinitePi_firstOutput_law μ ac hac Prod.fst measurable_fst y hp

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
