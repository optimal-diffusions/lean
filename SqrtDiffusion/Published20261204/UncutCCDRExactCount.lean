import SqrtDiffusion.Published20261204.UncutCCDRFullCost
import SqrtDiffusion.Published20261204.AppendixLCountArithmetic

/-! Actual (not just majorizing) query-count measurability for the exact
uncapped physical CCDR. The ordinary integrable expectation follows. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.CCDR
open SqrtDiffusion.Simulation.UnboundedAttempts
open scoped ENNReal
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000

namespace SqrtDiffusion.Simulation.UnboundedAttempts
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Include the cost of the accepted attempt and stop thereafter. -/
def prefixConsumedCost (a : Set Ω) (charge : Ω → ℕ) : ℕ → (ℕ → Ω) → ℕ
  | 0, _ => 0
  | m+1, w => by
    classical
    exact charge (w 0) + if w 0 ∈ a then 0
      else prefixConsumedCost a charge m (fun j => w (j+1))

theorem prefixConsumedCost_joint_measurable {Y : Type*} [MeasurableSpace Y]
    (accept : Y × Ω → Bool) (ha : Measurable accept)
    (charge : Ω → ℕ) (hc : Measurable charge) (n : ℕ) :
    Measurable (fun p : Y × (ℕ → Ω) =>
      prefixConsumedCost {a | accept (p.1,a)=true} charge n p.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hhead : Measurable (fun p : Y × (ℕ → Ω) => (p.1,p.2 0)) :=
      measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    have htail : Measurable (fun p : Y × (ℕ → Ω) => (p.1,fun j : ℕ => p.2 (j+1))) :=
      measurable_fst.prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply (i+1)).comp measurable_snd)
    exact (hc.comp hhead.snd).add
      (Measurable.ite ((ha.comp hhead) (measurableSet_singleton true))
        measurable_const (ih.comp htail))

theorem prefixConsumedCost_stopped_joint_measurable {Y : Type*} [MeasurableSpace Y]
    (accept : Y × Ω → Bool) (ha : Measurable accept)
    (charge : Ω → ℕ) (hc : Measurable charge) {forced : Set Ω} (hf : MeasurableSet forced) :
    Measurable (fun p : Y × (ℕ → Ω) =>
      prefixConsumedCost {a | accept (p.1,a)=true} charge (prefixLength forced p.2) p.2) := by
  have hl : Measurable (fun p : Y × (ℕ → Ω) => prefixLength forced p.2) :=
    (prefixLength_measurable hf).comp measurable_snd
  have h : Measurable (fun z : ℕ × (Y × (ℕ → Ω)) =>
      prefixConsumedCost {a | accept (z.2.1,a)=true} charge z.1 z.2.2) :=
    measurable_from_prod_countable_right fun n => prefixConsumedCost_joint_measurable accept ha charge hc n
  exact h.comp (hl.prodMk measurable_id)

end SqrtDiffusion.Simulation.UnboundedAttempts

namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

private theorem uncapped_factors_exact (B u τ : ℝ) (g x D : V) (ws : List (FactorSeed d)) :
    ExactCalls ws.length (factorProduct B u τ g x D ws) := by
  induction ws with
  | nil => exact ExactCalls.done _
  | cons z zs ih =>
    have hz : ExactCalls 1 (factorProgram B u τ g x D z) := by
      unfold factorProgram
      exact ExactCalls.call _ _ (fun _ => ExactCalls.done _)
    have hb := hz.bind _ (fun q => ih.bind (fun p => .done (q*p)) (fun _ => ExactCalls.done _))
    simpa only [factorProduct,List.length_cons,Nat.add_zero,Nat.zero_add,Nat.add_comm] using hb

private theorem uncutMarkProduct_fin (wt : V → FactorTape d → ℝ) (x : V) (j : ℕ)
    (tape : ℕ → FactorTape d) :
    (∏ i : Fin j, wt x (tape i)) = markProduct wt x j tape := by
  rw [Fin.prod_univ_eq_prod_range (fun i => wt x (tape i)) j]
  unfold markProduct
  rw [← Finset.prod_attach (Finset.range j),Finset.attach_eq_univ]

theorem uncutAttempts_raw_count (u τ : ℝ) (score : ℝ → V → V) (g D safe : V)
    (m : ℕ) (w : UncutRowTape d) :
    (ScoreProgram.run score (uncutAttempts u τ g D safe m w)).2.length =
      prefixConsumedCost (acceptanceEvent (uncutRawAccept u τ score g D))
        (fun a => a.2.1) m w := by
  classical
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    rw [uncutAttempts,ScoreProgram.run_bind]
    dsimp only
    have h := (uncapped_factors_exact 1 u τ g (uncutCandidate τ g (w 0)) D
      (List.ofFn (fun i : Fin (w 0).2.1 => packFactor ((w 0).2.2.1 i)))).run_length score
    rw [List.length_append,h,List.length_ofFn,factorProduct_readout_onOfFn,uncutMarkProduct_fin,prefixConsumedCost]
    simp only [acceptanceEvent,mem_ofPred_eq,uncutRawAccept,uncutAccept,guardedAccept,uncutDecode,
      ite_true]
    by_cases h : (w 0).2.2.2 ≤ markProduct (physicalFORSWeight 1 u τ score g D)
        (uncutCandidate τ g (w 0)) (w 0).2.1 (w 0).2.2.1
    · simp [h,ScoreProgram.run]
    · have hr := ih (fun j => w (j+1))
      rw [ite_eq_right h,hr]
      simp [h,acceptanceEvent,uncutRawAccept,uncutAccept,guardedAccept,uncutDecode]

theorem uncutRowProgram_raw_count_joint_measurable (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (t : ℝ × ℝ) :
    Measurable (fun p : V × UncutRowTape d =>
      (ScoreProgram.run score (uncutRowProgram t.1 t.2 p.1 p.2)).2.length) := by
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
      (fun p : V × UncutRowTape d =>
        (ScoreProgram.run score (uncutRowProgram t.1 t.2 p.1 p.2)).2.length) =
      fun p : V × UncutRowTape d => prefixConsumedCost {a | ac (p.1,a)=true}
        (fun a => a.2.1) (prefixLength (forceMark d) p.2) p.2 + 1 := by
    funext p
    simp only [uncutRowProgram,ScoreProgram.run,physicalQuery_point,List.length_cons]
    have hr := uncutAttempts_raw_count t.2 τ score (g p.1) (D p.1) p.1
      (prefixLength (forceMark d) p.2) p.2
    exact congrArg (·+1) hr
  rw [he]
  exact (prefixConsumedCost_stopped_joint_measurable ac ha
    (fun a => a.2.1) measurable_snd.fst (forceMark_measurable d)).add_const 1

theorem trueUncutRows_raw_count_joint_measurable (clock : ℕ → ℝ × ℝ)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (n j : ℕ) :
    Measurable (fun p : V × (Fin n → UncutRowTape d) =>
      (ScoreProgram.run score (trueUncutRows clock n j p.1 p.2)).2.length) := by
  induction n generalizing j with
  | zero => exact measurable_const
  | succ n ih =>
    let hd := fun p : V × (Fin (n+1) → UncutRowTape d) => (p.1,p.2 0)
    have hhd : Measurable hd := measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    have htl : Measurable (fun p : V × (Fin (n+1) → UncutRowTape d) =>
        ((ScoreProgram.run score (uncutRowProgram (clock j).1 (clock j).2 p.1 (p.2 0))).1,
          fun i : Fin n => p.2 i.succ)) :=
      ((uncutRowProgram_joint_measurable score hs (clock j)).comp hhd).prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp measurable_snd)
    simp only [trueUncutRows,ScoreProgram.run_bind,List.length_append]
    exact ((uncutRowProgram_raw_count_joint_measurable score hs (clock j)).comp hhd).add
      ((ih (j+1)).comp htl)

theorem trueUncutCountedSampler_raw_count_measurable (d k : ℕ)
    (uInit : ℝ) (clock : ℕ → ℝ × ℝ) (score : ℝ → V[d] → V[d])
    (hs : Measurable (Function.uncurry score)) :
    Measurable (fun w : TrueUncutTape d k =>
      (ScoreProgram.run score ((trueUncutCountedSampler d k uInit clock).program w)).2.length) :=
  (trueUncutRows_raw_count_joint_measurable clock score hs k 0).comp
    (((measurable_const_smul _).comp measurable_fst).prodMk measurable_snd)

/-- The ordinary real expected count of the actual uncut sampler is now
available, not just an upper outer expectation from the tape majorant. -/
theorem trueUncutCountedSampler_raw_mean_integrable (d k : ℕ) (uInit : ℝ)
    (clock : ℕ → ℝ × ℝ) (score : ℝ → V[d] → V[d])
    (hs : Measurable (Function.uncurry score)) :
    let count := fun w : TrueUncutTape d k =>
      (ScoreProgram.run score ((trueUncutCountedSampler d k uInit clock).program w)).2.length
    Integrable (fun w => (count w:ℝ)) (trueUncutTapeLaw d k) ∧
    (∫ w, (count w:ℝ) ∂trueUncutTapeLaw d k) ≤ (k:ℝ)*(2/poissonPaidRate+1) := by
  intro count
  have h0 : 0 ≤ 2/poissonPaidRate := div_nonneg (by norm_num) poissonPaidRate_pos.le
  have h := trueUncutCountedSampler_expected_cost d k uInit clock score
  apply SqrtDiffusion.Published20261204.appendixL_count_integrable_and_expect
    (trueUncutTapeLaw d k) count (mul_nonneg (Nat.cast_nonneg k) (add_nonneg h0 zero_le_one))
    (trueUncutCountedSampler_raw_count_measurable d k uInit clock score hs)
  rwa [ENNReal.ofReal_mul (Nat.cast_nonneg k),ENNReal.ofReal_natCast,
    ENNReal.ofReal_add h0 zero_le_one,ENNReal.ofReal_one]

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
