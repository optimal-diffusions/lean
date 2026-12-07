import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import SqrtDiffusion.Simulation.CappedRejectionTV

/-! Countably many physical iid attempts: a measurable first-hit
compiler and its exact normalized accepted law. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation.UnboundedAttempts

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

def hitAt (a b : Set Ω) (n : ℕ) : Set (ℕ → Ω) :=
  {w | w n ∈ b ∧ ∀ j<n, w j ∉ a}

theorem hitAt_measurable {a b : Set Ω} (ha : MeasurableSet a) (hb : MeasurableSet b) (n : ℕ) :
    MeasurableSet (hitAt a b n) := by
  have h : hitAt a b n =
      (fun w : ℕ → Ω => w n) ⁻¹' b ∩ ⋂ j : Fin n, (fun w => w j.val) ⁻¹' aᶜ := by
    ext w
    simp only [hitAt,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_iInter,mem_compl_iff]
    exact and_congr_right fun _ => ⟨fun h j => h j j.isLt, fun h j hj => h ⟨j,hj⟩⟩
  rw [h]
  exact (hb.preimage (measurable_pi_apply n)).inter
    (MeasurableSet.iInter fun j => ha.compl.preimage (measurable_pi_apply j.val))

omit [MeasurableSpace Ω] in
theorem hitAt_disjoint {a b : Set Ω} (hab : b ⊆ a) :
    Pairwise (fun n m => Disjoint (hitAt a b n) (hitAt a b m)) := by
  intro n m hne
  apply Set.disjoint_left.mpr
  intro w hn hm
  rcases lt_or_gt_of_ne hne with h|h
  · exact hm.2 n h (hab hn.1)
  · exact hn.2 m h (hab hm.1)

theorem measure_hitAt (μ : Measure Ω) [IsProbabilityMeasure μ] {a b : Set Ω}
    (ha : MeasurableSet a) (hb : MeasurableSet b) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ => μ) (hitAt a b n) = μ b * (μ aᶜ)^n := by
  classical
  let t := fun j : ℕ => if j=n then b else aᶜ
  have h : hitAt a b n = Set.pi (↑(insert n (Finset.range n))) t := by
    ext w
    constructor
    · intro hw j hj
      rcases Finset.mem_insert.mp (show j ∈ insert n (Finset.range n) from hj) with rfl|hj
      · simpa only [t,ite_eq_left rfl] using hw.1
      · have hj' := Finset.mem_range.mp hj
        simpa only [t,ite_eq_right hj'.ne,mem_compl_iff] using hw.2 j hj'
    · intro hw
      refine ⟨?_, fun j hj => ?_⟩
      · simpa only [t,ite_eq_left rfl] using hw n (show n ∈ insert n (Finset.range n) from Finset.mem_insert_self _ _)
      · simpa only [t,ite_eq_right hj.ne,mem_compl_iff] using
          hw j (show j ∈ insert n (Finset.range n) from Finset.mem_insert_of_mem (Finset.mem_range.mpr hj))
  rw [h, Measure.infinitePi_pi (fun _ : ℕ => μ), Finset.prod_insert (by simp)]
  · simp only [t,ite_eq_left rfl]
    congr 1
    calc
      _ = ∏ _j ∈ Finset.range n, μ aᶜ := by
        apply Finset.prod_congr rfl
        intro j hj
        simp only [ite_eq_right (Finset.mem_range.mp hj).ne]
      _ = _ := by simp
  · intro i _
    dsimp only [t]
    split_ifs
    · exact hb
    · exact ha.compl

theorem measure_iUnion_hitAt (μ : Measure Ω) [IsProbabilityMeasure μ] {a b : Set Ω}
    (ha : MeasurableSet a) (hb : MeasurableSet b) (hab : b ⊆ a) :
    Measure.infinitePi (fun _ : ℕ => μ) (⋃ n, hitAt a b n) = (μ a)⁻¹ * μ b := by
  rw [measure_iUnion (hitAt_disjoint hab) (hitAt_measurable ha hb)]
  simp only [measure_hitAt μ ha hb, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hc : μ a = 1 - μ aᶜ := by
    simpa only [compl_compl] using (prob_compl_eq_one_sub (μ := μ) ha.compl)
  rw [← hc,mul_comm]

theorem has_hit_ae (μ : Measure Ω) [IsProbabilityMeasure μ] {a : Set Ω}
    (ha : MeasurableSet a) (hp : μ a ≠ 0) :
    ∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ), ∃ j, w j ∈ a := by
  classical
  have h : {w : ℕ → Ω | ∃ j, w j ∈ a} = ⋃ n, hitAt a a n := by
    ext w
    constructor
    · intro hw
      exact mem_iUnion.mpr ⟨Nat.find hw,Nat.find_spec hw,fun j hj => Nat.find_min hw hj⟩
    · intro hw
      obtain ⟨j,hj⟩ := mem_iUnion.mp hw
      exact ⟨j,hj.1⟩
  change {w : ℕ → Ω | ∃ j, w j ∈ a} ∈ ae (Measure.infinitePi (fun _ : ℕ => μ))
  apply (mem_ae_iff_prob_eq_one (h.symm ▸ MeasurableSet.iUnion (hitAt_measurable ha ha))).mpr
  rw [h,measure_iUnion_hitAt μ ha ha le_rfl,ENNReal.inv_mul_cancel hp (measure_ne_top μ _)]

/-- Number of instructions exposed to the score-tree construction is
precomputed from the tape (zero on the null tape without guaranteed hit). -/
def prefixLength (a : Set Ω) (w : ℕ → Ω) : ℕ := by
  classical
  exact if h : ∃ n, w n ∈ a then Nat.find h+1 else 0

omit [MeasurableSpace Ω] in
theorem prefixLength_eq_succ_iff {a : Set Ω} {w : ℕ → Ω} {n : ℕ} :
    prefixLength a w = n+1 ↔ w ∈ hitAt a a n := by
  classical
  constructor
  · intro he
    unfold prefixLength at he
    split at he
    · rename_i h
      have hn : Nat.find h = n := by omega
      exact ⟨hn ▸ Nat.find_spec h, fun j hj => Nat.find_min h (hn.symm ▸ hj)⟩
    · omega
  · intro hw
    have h : ∃ j, w j ∈ a := ⟨n,hw.1⟩
    have hle := Nat.find_min' h hw.1
    have hge : n ≤ Nat.find h := le_of_not_gt fun hlt => hw.2 _ hlt (Nat.find_spec h)
    simp only [prefixLength,dite_eq_left h,Nat.le_antisymm hle hge]

theorem prefixLength_measurable {a : Set Ω} (ha : MeasurableSet a) :
    Measurable (prefixLength a) := by
  apply measurable_to_nat
  intro y
  generalize h : prefixLength a y = n
  cases n with
  | zero =>
    have he : (prefixLength a) ⁻¹' {(0:ℕ)} =
        (⋃ j : ℕ, (fun w : ℕ → Ω => w j) ⁻¹' a)ᶜ := by
      ext w
      classical
      simp only [mem_preimage,mem_singleton_iff,prefixLength,mem_compl_iff,mem_iUnion]
      by_cases h : ∃ j, w j ∈ a <;> simp [h]
    rw [he]
    exact (MeasurableSet.iUnion fun j => ha.preimage (measurable_pi_apply j)).compl
  | succ n =>
    exact (show (prefixLength a) ⁻¹' {n+1} = hitAt a a n from
      Set.ext fun _ => prefixLength_eq_succ_iff).symm ▸ hitAt_measurable ha ha n

def firstOutput (a : Set Ω) (proposal : Ω → E) (fallback : E) (w : ℕ → Ω) : E :=
  if prefixLength a w = 0 then fallback else proposal (w (prefixLength a w - 1))

theorem firstOutput_measurable {a : Set Ω} (ha : MeasurableSet a) (proposal : Ω → E)
    (hf : Measurable proposal) (fallback : E) : Measurable (firstOutput a proposal fallback) := by
  have hm := prefixLength_measurable ha
  have he : Measurable (fun p : ℕ × (ℕ → Ω) => p.2 (p.1-1)) :=
    measurable_from_prod_countable_right fun k => measurable_pi_apply (k-1)
  exact Measurable.ite ((measurableSet_singleton _).preimage hm) measurable_const
    (hf.comp (he.comp (hm.prodMk measurable_id)))

theorem infinitePi_firstOutput_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (haccept : Measurable accept) (proposal : Ω → E)
    (hproposal : Measurable proposal) (fallback : E)
    (hp : μ (acceptanceEvent accept) ≠ 0) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (firstOutput (acceptanceEvent accept) proposal fallback) =
      normalizedAccepted μ accept proposal := by
  classical
  let a := acceptanceEvent accept
  have ha : MeasurableSet a := measurableSet_acceptanceEvent accept haccept
  ext s hs
  let b := proposal ⁻¹' s ∩ a
  have hb : MeasurableSet b := (hproposal hs).inter ha
  rw [Measure.map_apply (firstOutput_measurable ha proposal hproposal fallback) hs,
    normalizedAccepted,Measure.smul_apply,singleAccepted,Measure.map_apply hproposal hs,
    Measure.restrict_apply (hproposal hs),smul_eq_mul]
  have he : (firstOutput a proposal fallback ⁻¹' s) =ᵐ[Measure.infinitePi (fun _ : ℕ => μ)]
      ⋃ n, hitAt a b n := by
    filter_upwards [has_hit_ae μ ha hp] with w hw
    apply propext
    constructor
    · intro hm
      refine mem_iUnion.mpr ⟨Nat.find hw,⟨?_,fun j hj => Nat.find_min hw hj⟩⟩
      have hf : prefixLength a w = Nat.find hw+1 := prefixLength_eq_succ_iff.mpr
        ⟨Nat.find_spec hw,fun j hj => Nat.find_min hw hj⟩
      have hval : firstOutput a proposal fallback w = proposal (w (Nat.find hw)) := by
        simp [firstOutput,hf]
      have hm' : firstOutput a proposal fallback w ∈ s := hm
      refine ⟨?_,Nat.find_spec hw⟩
      change proposal (w (Nat.find hw)) ∈ s
      exact hval ▸ hm'
    · intro hm
      obtain ⟨n,hn⟩ := mem_iUnion.mp hm
      have hf : prefixLength a w = n+1 := prefixLength_eq_succ_iff.mpr ⟨hn.1.2,hn.2⟩
      change firstOutput a proposal fallback w ∈ s
      simpa [firstOutput,hf] using hn.1.1
  exact (measure_congr he).trans (measure_iUnion_hitAt μ ha hb inter_subset_right)

/-- Interpret a predetermined prefix of the physical attempt tape. -/
def runPrefix (a : Set Ω) (proposal : Ω → E) (fallback : E) : ℕ → (ℕ → Ω) → E
  | 0, _ => fallback
  | m+1, w => by
    classical
    exact if w 0 ∈ a then proposal (w 0)
      else runPrefix a proposal fallback m (fun j => w (j+1))

omit [MeasurableSpace Ω] [MeasurableSpace E] in
theorem runPrefix_of_hitAt {a : Set Ω} (proposal : Ω → E) (fallback : E)
    {w : ℕ → Ω} {m n : ℕ} (hm : n<m) (hn : w ∈ hitAt a a n) :
    runPrefix a proposal fallback m w = proposal (w n) := by
  classical
  induction m generalizing n w with
  | zero => omega
  | succ m ih =>
    cases n with
    | zero =>
      simp only [runPrefix,ite_eq_left hn.1]
    | succ n =>
      have h0 : w 0 ∉ a := hn.2 0 (Nat.zero_lt_succ n)
      rw [runPrefix,ite_eq_right h0]
      exact ih (Nat.lt_of_succ_lt_succ hm)
        ⟨hn.1,fun j hj => hn.2 (j+1) (Nat.succ_lt_succ hj)⟩

omit [MeasurableSpace Ω] [MeasurableSpace E] in
theorem runPrefix_force_eq_firstOutput {a forced : Set Ω} (hsub : forced ⊆ a)
    (proposal : Ω → E) (fallback : E) (w : ℕ → Ω) (hf : ∃ j, w j ∈ forced) :
    runPrefix a proposal fallback (prefixLength forced w) w =
      firstOutput a proposal fallback w := by
  classical
  have ha : ∃ j, w j ∈ a := ⟨Nat.find hf,hsub (Nat.find_spec hf)⟩
  have hforce : prefixLength forced w = Nat.find hf+1 := by
    simp only [prefixLength,dite_eq_left hf]
  have hacc : prefixLength a w = Nat.find ha+1 := by simp only [prefixLength,dite_eq_left ha]
  have hi : Nat.find ha < prefixLength forced w := by
    rw [hforce]
    exact Nat.lt_succ_of_le (Nat.find_min' ha (hsub (Nat.find_spec hf)))
  rw [runPrefix_of_hitAt proposal fallback hi
    (show w ∈ hitAt a a (Nat.find ha) from ⟨Nat.find_spec ha,fun j hj => Nat.find_min ha hj⟩)]
  simp [firstOutput,hacc]

/-- Joint readout measurability even when the acceptance set depends on
the incoming row state (and the prefix length is a tape function). -/
theorem runPrefix_joint_measurable {Y : Type*} [MeasurableSpace Y]
    (accept : Y × Ω → Bool) (ha : Measurable accept)
    (proposal : Y × Ω → E) (hp : Measurable proposal)
    (safe : Y → E) (hs : Measurable safe) (n : ℕ) :
    Measurable (fun (p : Y × (ℕ → Ω)) =>
      runPrefix {a | accept (p.1,a)=true} (fun a => proposal (p.1,a)) (safe p.1) n p.2) := by
  induction n with
  | zero => exact hs.comp measurable_fst
  | succ n ih =>
    have hhead : Measurable (fun p : Y × (ℕ → Ω) => (p.1,p.2 0)) :=
      measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    have htail : Measurable (fun p : Y × (ℕ → Ω) => (p.1,fun j : ℕ => p.2 (j+1))) :=
      measurable_fst.prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply (i+1)).comp measurable_snd)
    exact Measurable.ite ((ha.comp hhead) (measurableSet_singleton true))
      (hp.comp hhead) (ih.comp htail)

theorem runPrefix_stopped_joint_measurable {Y : Type*} [MeasurableSpace Y]
    (accept : Y × Ω → Bool) (ha : Measurable accept)
    (proposal : Y × Ω → E) (hp : Measurable proposal)
    (safe : Y → E) (hs : Measurable safe) {forced : Set Ω} (hf : MeasurableSet forced) :
    Measurable (fun (p : Y × (ℕ → Ω)) =>
      runPrefix {a | accept (p.1,a)=true} (fun a => proposal (p.1,a)) (safe p.1)
        (prefixLength forced p.2) p.2) := by
  have hl : Measurable (fun p : Y × (ℕ → Ω) => prefixLength forced p.2) :=
    (prefixLength_measurable hf).comp measurable_snd
  have h :
      Measurable (fun (z : ℕ × (Y × (ℕ → Ω))) =>
        runPrefix {a | accept (z.2.1,a)=true} (fun a => proposal (z.2.1,a))
          (safe z.2.1) z.1 z.2.2) :=
    measurable_from_prod_countable_right fun n =>
      runPrefix_joint_measurable accept ha proposal hp safe hs n
  exact h.comp (hl.prodMk measurable_id)

/-- Initial finite marginals of the same iid tape, on literal Fin indices. -/
theorem infinitePi_map_take (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map
        (fun w => fun i : Fin n => w i.val) =
      Measure.pi (fun _ : Fin n => μ) := by
  let e : Fin n ≃ Set.Iio n :=
    { toFun := fun i => ⟨i.val,i.isLt⟩
      invFun := fun i => ⟨i.val,i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f := fun w : Set.Iio n → Ω => fun i : Fin n => w (e i)
  have ef :
      (Measure.infinitePi (fun _ : Set.Iio n => μ)).map f =
        Measure.infinitePi (fun _ : Fin n => μ) :=
    Measure.infinitePi_map_piCongrLeft (fun _ : Fin n => μ) e.symm
  change (Measure.infinitePi (fun _ : ℕ => μ)).map (f ∘ (Set.Iio n).domRestrict) = _
  have hf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply (e i)
  have hr : Measurable ((Set.Iio n).domRestrict : (ℕ → Ω) → _) := by fun_prop
  rw [← Measure.map_map hf hr,Measure.infinitePi_map_restrict',ef,Measure.infinitePi_eq_pi]

end SqrtDiffusion.Simulation.UnboundedAttempts
