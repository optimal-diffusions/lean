import SqrtDiffusion.Algorithm.V3SamplerRel
import SqrtDiffusion.Algorithm.V3SamplerItemLemmas

/-! # Invariants of the adaptive loop along a chain of records

`docs/implementation/V3-sampler.md`.  A *chain* is a sequence of records `r 1, r 2, …` such that `r 1` is an initialization
record and consecutive records are related by `StepRel` (the support relation of the comparison process).  The adaptive
loop has the following deterministic properties on every chain (`top_down_proof.tex`, Section 3.1 and the proof of
`prop:count`): phases and validity, the reservation count, termination, every potential interval is executed at most once
(`nodup`), a coarse interval of positive depth is executed only after its parent was rejected (`parent`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters

variable {S : DirApproxSchedData} (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (N : ℕ)

/-- `r 1, …, r n` is a chain: `r 1` is an initialization record and consecutive records are related by `StepRel`. -/
structure IsChain (n : ℕ) (r : ℕ → Rec S) : Prop where
  init : r 1 = initRec S (r 1).z
  step : ∀ i, 1 ≤ i → i < n → StepRel prior score N (r i) (r (i + 1))

/-- A local step is executed at round `i`: the predictor round at a valid interval that passes the budget rule. -/
def Exec (r : ℕ → Rec S) (i : ℕ) : Prop :=
  (r i).phase = 1 ∧ Item.valid S (r i).cur ∧ ¬ OutOfBudget S N (r i).Q

variable {prior score N}
variable {n : ℕ} {r : ℕ → Rec S}

section Aux

/-- The invariant of a record: the phase is in `[1,4]`, the interval is valid before the end, and the budget has not
been exhausted before the predictor or corrector rounds. -/
def Inv (a : Rec S) : Prop :=
  1 ≤ a.phase ∧ a.phase ≤ 4 ∧ (a.phase ≤ 3 → Item.valid S a.cur) ∧ (a.phase ≤ 2 → a.halt = 0)

/-- The branches of the predictor and tests round `readyG`. -/
theorem ready_cases {b : Rec S} (a : Rec S) (sd' : Seeds S)
    (hb : b = readyG S prior score N (readyKey S a) (a.z, sd')) :
    (¬ Item.valid S a.cur ∧ b.phase = 4 ∧ b.cur = a.cur ∧ b.Q = a.Q ∧ b.halt = a.halt ∧ b.exc = a.exc) ∨
    (Item.valid S a.cur ∧ OutOfBudget S N a.Q ∧ b.phase = 3 ∧ b.cur = a.cur ∧ b.Q = a.Q ∧ b.halt = 1 ∧
      b.exc = a.exc) ∨
    (Item.valid S a.cur ∧ ¬ OutOfBudget S N a.Q ∧ b.phase = 2 ∧ b.cur = a.cur ∧ b.Q = a.Q + 1 ∧ b.halt = a.halt ∧
      (a.exc = true → b.exc = true)) ∨
    (Item.valid S a.cur ∧ ¬ OutOfBudget S N a.Q ∧ a.cur.1 = 0 ∧ Item.refinable S a.cur ∧ b.phase = 1 ∧
      b.cur = Item.left a.cur ∧ b.Q = a.Q + 1 ∧ b.halt = a.halt ∧ (a.exc = true → b.exc = true)) ∨
    (Item.valid S a.cur ∧ ¬ OutOfBudget S N a.Q ∧ b.phase = 3 ∧ b.cur = a.cur ∧ b.Q = a.Q + 1 ∧ b.halt = 2 ∧
      (a.exc = true → b.exc = true)) := by
  subst hb
  by_cases h1 : Item.valid S a.cur
  · by_cases h2 : OutOfBudget S N a.Q
    · right; left
      simp [readyG, readyKey, h1, h2]
    · by_cases h3 : a.cur.1 = 1
      · right; right; left
        simp [readyG, readyKey, h1, h2, h3]
        intro h; simp [h]
      · by_cases h4 : accDec S score (Item.toCoarse a.cur) a.z sd' = true
        · right; right; left
          simp [readyG, readyKey, h1, h2, h3, h4]
          intro h; simp [h]
        · by_cases h5 : Item.refinable S a.cur
          · right; right; right; left
            have h0 : a.cur.1 = 0 := by
              rcases Item.valid_cases S h1 with h | h
              · exact h
              · exact absurd h h3
            simp [readyG, readyKey, h1, h2, h4, h5, h0]
            intro h; simp [h]
          · right; right; right; right
            simp [readyG, readyKey, h1, h2, h3, h4, h5]
            intro h; simp [h]
  · left
    simp [readyG, readyKey, h1]

theorem ite01_pos (c : Prop) [Decidable c] (h : c) : (if c then 1 else 0 : ℕ) = 1 := by simp [h]

theorem ite01_neg (c : Prop) [Decidable c] (h : ¬ c) : (if c then 1 else 0 : ℕ) = 0 := by simp [h]

/-- The four kinds of `StepRel`. -/
theorem step_cases {a b : Rec S} (h : StepRel prior score N a b) :
    (a.phase = 1 ∧ b = readyG S prior score N (readyKey S a) (a.z, b.sd)) ∨
    (a.phase = 2 ∧ b = corrRec S a b.z) ∨
    (a.phase = 3 ∧ b = haltComp S a b.z) ∨
    (a.phase ≠ 1 ∧ a.phase ≠ 2 ∧ a.phase ≠ 3 ∧ b = a) := by
  unfold StepRel at h
  by_cases h1 : a.phase = 1
  · left; simp only [h1, ↓reduceIte] at h; exact ⟨h1, h⟩
  · by_cases h2 : a.phase = 2
    · right; left; simp only [h2, ↓reduceIte] at h; exact ⟨h2, h⟩
    · by_cases h3 : a.phase = 3
      · right; right; left; simp only [h3, ↓reduceIte] at h; exact ⟨h3, h⟩
      · right; right; right; simp only [h1, h2, h3, ↓reduceIte] at h; exact ⟨h1, h2, h3, h⟩

/-- The fields of the corrector record. -/
theorem corr_fields (a : Rec S) (z' : Pt S) (hv : Item.valid S a.cur) :
    (corrRec S a z').cur = Item.next S a.cur ∧
    (corrRec S a z').phase = (if Item.valid S (Item.next S a.cur) then 1 else 4) ∧
    (corrRec S a z').Q = a.Q ∧ (corrRec S a z').halt = a.halt ∧ (corrRec S a z').exc = a.exc := by
  simp [corrRec, hv]

theorem halt_fields (a : Rec S) (z' : Pt S) :
    (haltComp S a z').phase = 4 ∧ (haltComp S a z').Q = a.Q ∧ (haltComp S a z').halt = a.halt ∧
    (haltComp S a z').exc = a.exc := by
  simp [haltComp]

theorem corr_fields' (a : Rec S) (z' : Pt S) :
    (corrRec S a z').Q = a.Q ∧ (corrRec S a z').halt = a.halt ∧ (corrRec S a z').exc = a.exc := by
  by_cases hv : Item.valid S a.cur
  · exact (corr_fields a z' hv).2.2
  · simp [corrRec, hv]

/-- The reservation counter. -/
theorem step_Q {a b : Rec S} (h : StepRel prior score N a b) :
    b.Q = a.Q + (if a.phase = 1 ∧ Item.valid S a.cur ∧ ¬ OutOfBudget S N a.Q then 1 else 0) := by
  rcases step_cases h with ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, -, -, hb⟩
  · rcases ready_cases a b.sd hb with ⟨hv, -, -, hQ, -⟩ | ⟨hv, ho, -, -, hQ, -⟩ |
      ⟨hv, ho, -, -, hQ, -⟩ | ⟨hv, ho, -, -, -, -, hQ, -⟩ | ⟨hv, ho, -, -, hQ, -⟩
    · rw [ite01_neg _ (fun h => hv h.2.1)]; omega
    · rw [ite01_neg _ (fun h => h.2.2 ho)]; omega
    · rw [ite01_pos _ ⟨hp, hv, ho⟩]; omega
    · rw [ite01_pos _ ⟨hp, hv, ho⟩]; omega
    · rw [ite01_pos _ ⟨hp, hv, ho⟩]; omega
  · rw [hb, (corr_fields' a b.z).1, ite01_neg _ (fun h => by omega)]; rfl
  · rw [hb, (halt_fields a b.z).2.1, ite01_neg _ (fun h => by omega)]; rfl
  · rw [hb, ite01_neg _ (fun h => hp h.1)]; rfl

theorem step_exc {a b : Rec S} (h : StepRel prior score N a b) : a.exc = true → b.exc = true := by
  intro he
  rcases step_cases h with ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, -, -, hb⟩
  · rcases ready_cases a b.sd hb with ⟨-, -, -, -, -, h1⟩ | ⟨-, -, -, -, -, -, h1⟩ |
      ⟨-, -, -, -, -, -, h1⟩ | ⟨-, -, -, -, -, -, -, -, h1⟩ | ⟨-, -, -, -, -, -, h1⟩
    · rw [h1, he]
    · rw [h1, he]
    · exact h1 he
    · exact h1 he
    · exact h1 he
  · rw [hb, (corr_fields' a b.z).2.2]; exact he
  · rw [hb, (halt_fields a b.z).2.2.2]; exact he
  · rw [hb]; exact he

/-- The invariant is preserved by `StepRel`. -/
theorem step_inv {a b : Rec S} (hI : Inv a) (h : StepRel prior score N a b) : Inv b := by
  obtain ⟨hp1, hp4, hvalid, hhalt⟩ := hI
  rcases step_cases h with ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, -, -, hb⟩
  · have hv := hvalid (by omega)
    have h0 := hhalt (by omega)
    rcases ready_cases a b.sd hb with ⟨hv', -⟩ | ⟨-, -, hph, hcur, -, -, -⟩ |
      ⟨-, -, hph, hcur, -, hh, -⟩ | ⟨-, -, hc0, hr, hph, hcur, -, hh, -⟩ | ⟨-, -, hph, hcur, -, -, -⟩
    · exact absurd hv hv'
    · exact ⟨by omega, by omega, fun _ => by rw [hcur]; exact hv, fun h => by omega⟩
    · exact ⟨by omega, by omega, fun _ => by rw [hcur]; exact hv, fun _ => by rw [hh, h0]⟩
    · exact ⟨by omega, by omega, fun _ => by rw [hcur]; exact Item.valid_left S hv hc0 hr,
        fun _ => by rw [hh, h0]⟩
    · exact ⟨by omega, by omega, fun _ => by rw [hcur]; exact hv, fun h => by omega⟩
  · have hv := hvalid (by omega)
    have h0 := hhalt (by omega)
    obtain ⟨hcur, hph, -, hh, -⟩ := corr_fields a b.z hv
    rw [hb]
    by_cases hn : Item.valid S (Item.next S a.cur)
    · simp only [hn, ↓reduceIte] at hph
      exact ⟨by omega, by omega, fun _ => by rw [hcur]; exact hn, fun _ => by rw [hh, h0]⟩
    · simp only [hn, ↓reduceIte] at hph
      exact ⟨by omega, by omega, fun h => by omega, fun h => by omega⟩
  · rw [hb]
    obtain ⟨hph, -⟩ := halt_fields a b.z
    exact ⟨by omega, by omega, fun h => by omega, fun h => by omega⟩
  · rw [hb]
    exact ⟨hp1, hp4, hvalid, hhalt⟩

/-- Once the halting code is set it does not change. -/
theorem step_halt {a b : Rec S} (hI : Inv a) (h : StepRel prior score N a b) :
    a.halt ≠ 0 → b.halt = a.halt := by
  intro hne
  obtain ⟨hp1, hp4, hvalid, hhalt⟩ := hI
  have hp : 3 ≤ a.phase := by
    by_contra hc
    exact hne (hhalt (by omega))
  rcases step_cases h with ⟨hp', hb⟩ | ⟨hp', hb⟩ | ⟨hp', hb⟩ | ⟨hp', -, -, hb⟩
  · omega
  · omega
  · rw [hb, (halt_fields a b.z).2.2.1]
  · rw [hb]

/-- The potential of a record: it decreases strictly until the end. -/
def pot (a : Rec S) : ℕ :=
  if a.phase = 1 then 2 * Item.rank S a.cur + 3 else if a.phase = 2 then 2 * Item.rank S a.cur + 2
  else if a.phase = 3 then 1 else 0

theorem pot_one {a : Rec S} (h : a.phase = 1) : pot a = 2 * Item.rank S a.cur + 3 := by simp [pot, h]

theorem pot_two {a : Rec S} (h : a.phase = 2) : pot a = 2 * Item.rank S a.cur + 2 := by simp [pot, h]

theorem pot_three {a : Rec S} (h : a.phase = 3) : pot a = 1 := by simp [pot, h]

theorem pot_four {a : Rec S} (h : a.phase = 4) : pot a = 0 := by simp [pot, h]

theorem phase_four_of_pot {a : Rec S} (hI : Inv a) (h : pot a = 0) : a.phase = 4 := by
  obtain ⟨hp1, hp4, -, -⟩ := hI
  by_contra hc
  have : a.phase = 1 ∨ a.phase = 2 ∨ a.phase = 3 := by omega
  rcases this with h1 | h1 | h1
  · rw [pot_one h1] at h; omega
  · rw [pot_two h1] at h; omega
  · rw [pot_three h1] at h; omega

theorem step_pot {a b : Rec S} (hI : Inv a) (h : StepRel prior score N a b) :
    (pot a = 0 → pot b = 0) ∧ (0 < pot a → pot b < pot a) := by
  have hI' := hI
  obtain ⟨hp1, hp4, hvalid, hhalt⟩ := hI
  rcases step_cases h with ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, hp', hp'', hb⟩
  · have hv := hvalid (by omega)
    have hpa := pot_one hp
    refine ⟨fun h => by omega, fun _ => ?_⟩
    rcases ready_cases a b.sd hb with ⟨hv', -⟩ | ⟨-, -, hph, -⟩ |
      ⟨-, -, hph, hcur, -⟩ | ⟨-, -, hc0, hr, hph, hcur, -⟩ | ⟨-, -, hph, -⟩
    · exact absurd hv hv'
    · rw [pot_three hph]; omega
    · rw [pot_two hph, hcur]; omega
    · rw [pot_one hph, hcur, hpa]
      have := Item.rank_left_lt S hv hc0 hr
      omega
    · rw [pot_three hph]; omega
  · have hv := hvalid (by omega)
    have hpa := pot_two hp
    refine ⟨fun h => by omega, fun _ => ?_⟩
    obtain ⟨hcur, hph, -⟩ := corr_fields a b.z hv
    rw [hb]
    by_cases hn : Item.valid S (Item.next S a.cur)
    · rw [pot_one (by simp only [hph, hn, ↓reduceIte]), hcur, hpa]
      have := Item.rank_next_lt S hv
      omega
    · rw [pot_four (by simp only [hph, hn, ↓reduceIte])]; omega
  · have hpa := pot_three hp
    refine ⟨fun h => by omega, fun _ => ?_⟩
    rw [hb, pot_four (halt_fields a b.z).1]; omega
  · have : pot a = 0 := by simp [pot, hp, hp', hp'']
    rw [hb]
    exact ⟨fun h => h, fun h => by omega⟩

theorem step_pot_le {a b : Rec S} (hI : Inv a) (h : StepRel prior score N a b) : pot b ≤ pot a := by
  obtain ⟨h1, h2⟩ := step_pot hI h
  by_cases h0 : pot a = 0
  · rw [h1 h0]; exact Nat.zero_le _
  · exact (h2 (Nat.pos_of_ne_zero h0)).le

/-- A step from a predictor record at the end of the first-phase or corrector kind. -/
theorem step_corr {a b : Rec S} (hI : Inv a) (h : StepRel prior score N a b) (hp : b.phase = 2) :
    a.phase = 1 ∧ Item.valid S a.cur ∧ ¬ OutOfBudget S N a.Q ∧ b.cur = a.cur ∧ b.Q = a.Q + 1 := by
  obtain ⟨hp1, hp4, hvalid, hhalt⟩ := hI
  rcases step_cases h with ⟨hph, hb⟩ | ⟨hph, hb⟩ | ⟨hph, hb⟩ | ⟨hph, h2, h3, hb⟩
  · rcases ready_cases a b.sd hb with ⟨-, h4, -⟩ | ⟨-, -, h4, -⟩ |
      ⟨hv, ho, -, hcur, hQ, -⟩ | ⟨-, -, -, -, h4, -⟩ | ⟨-, -, h4, -⟩
    · omega
    · omega
    · exact ⟨hph, hv, ho, hcur, hQ⟩
    · omega
    · omega
  · have hv := hvalid (by omega)
    have := (corr_fields a b.z hv).2.1
    rw [hb] at hp
    split_ifs at this <;> omega
  · rw [hb] at hp
    have := (halt_fields a b.z).1
    omega
  · rw [hb] at hp
    omega

/-- The successor of a step, as far as the dyadic rule is concerned. -/
theorem step_kind {a b : Rec S} (hI : Inv a) (h : StepRel prior score N a b) :
    b.phase = 4 ∨ (a.phase ≤ 3 ∧ b.cur = a.cur) ∨
    (a.phase = 1 ∧ Item.valid S a.cur ∧ ¬ OutOfBudget S N a.Q ∧ a.cur.1 = 0 ∧ Item.refinable S a.cur ∧
      b.phase = 1 ∧ b.cur = Item.left a.cur) ∨
    (a.phase = 2 ∧ Item.valid S a.cur ∧ Item.valid S b.cur ∧ b.cur = Item.next S a.cur ∧ b.phase = 1) := by
  have hI' := hI
  obtain ⟨hp1, hp4, hvalid, hhalt⟩ := hI
  rcases step_cases h with ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, hp', hp'', hb⟩
  · rcases ready_cases a b.sd hb with ⟨-, h4, -⟩ | ⟨-, -, -, hcur, -⟩ | ⟨-, -, -, hcur, -⟩ |
      ⟨hv, ho, hc0, hr, hph, hcur, -⟩ | ⟨-, -, -, hcur, -⟩
    · exact Or.inl h4
    · exact Or.inr (Or.inl ⟨by omega, hcur⟩)
    · exact Or.inr (Or.inl ⟨by omega, hcur⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hp, hv, ho, hc0, hr, hph, hcur⟩))
    · exact Or.inr (Or.inl ⟨by omega, hcur⟩)
  · have hv := hvalid (by omega)
    obtain ⟨hcur, hph, -⟩ := corr_fields a b.z hv
    rw [hb]
    by_cases hn : Item.valid S (Item.next S a.cur)
    · simp only [hn, ↓reduceIte] at hph
      exact Or.inr (Or.inr (Or.inr ⟨hp, hv, by rw [hcur]; exact hn, hcur, hph⟩))
    · simp only [hn, ↓reduceIte] at hph
      exact Or.inl hph
  · rw [hb]
    exact Or.inl (halt_fields a b.z).1
  · rw [hb]
    exact Or.inl (by omega)

theorem init_depth : (Item.init S).1 = 0 → (Item.init S).2.1 = 0 := by
  unfold Item.init
  split_ifs <;> simp [Item.coarse, Item.bnd]

theorem next_depth_le {c : Item} (h0 : c.1 = 0) (h1 : (Item.next S c).1 = 0) :
    (Item.next S c).2.1 ≤ c.2.1 := by
  obtain ⟨k, i, n⟩ := c
  simp only at h0
  subst h0
  simp only [Item.next, ↓reduceIte] at h1 ⊢
  split_ifs at h1 ⊢ with hc
  · simp [Item.bnd] at h1
  · simp only
    omega

theorem coarse_toCoarse {c : Item} (h : c.1 = 0) : Item.coarse (Item.toCoarse c) = c := by
  obtain ⟨k, i, n⟩ := c
  simp only at h
  subst h
  rfl

theorem initRec_inv (z : Pt S) : Inv (initRec S z) :=
  ⟨le_refl _, by simp [initRec, Rec.phase], fun _ => Item.valid_init S, fun _ => rfl⟩

end Aux

namespace IsChain

theorem rec_one (h : IsChain prior score N n r) : Inv (r 1) := by
  have := initRec_inv (S := S) (r 1).z
  rwa [← h.init] at this

/-- The invariant holds along a chain. -/
theorem inv_all (h : IsChain prior score N n r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n) : Inv (r i) := by
  revert hi
  induction i, h1 using Nat.le_induction with
  | base => exact fun _ => h.rec_one
  | succ k hk ih => exact fun hk1 => step_inv (ih (by omega)) (h.step k hk (by omega))

/-- Phases of the records are `1, 2, 3, 4` (rounds `1 ≤ i ≤ n`). -/
theorem phase_mem (h : IsChain prior score N n r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n) :
    1 ≤ (r i).phase ∧ (r i).phase ≤ 4 := by
  have := h.inv_all h1 hi
  exact ⟨this.1, this.2.1⟩

/-- A record that is not at the end has a valid interval. -/
theorem valid_of_phase (h : IsChain prior score N n r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n)
    (hp : (r i).phase ≤ 3) : Item.valid S (r i).cur :=
  (h.inv_all h1 hi).2.2.1 hp

/-- The number of reservations is the number of executed steps so far. -/
theorem Q_eq (h : IsChain prior score N n r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n) :
    (r i).Q = ((Finset.Ico 1 i).filter (fun j => Exec (S := S) (N := N) r j)).card := by
  revert hi
  induction i, h1 using Nat.le_induction with
  | base =>
    intro _
    have : (r 1).Q = 0 := by rw [h.init]; rfl
    simp [this]
  | succ k hk ih =>
    intro hk1
    have e : ((if (r k).phase = 1 ∧ Item.valid S (r k).cur ∧ ¬ OutOfBudget S N (r k).Q then 1 else 0 : ℕ)) =
        if Exec (S := S) (N := N) r k then 1 else 0 := by simp only [Exec]; congr
    rw [step_Q (h.step k hk (by omega)), e, ih (by omega), Nat.Ico_succ_right_eq_insert_Ico hk]
    by_cases hE : Exec (S := S) (N := N) r k
    · simp [Finset.filter_insert, hE]
    · simp [Finset.filter_insert, hE]

/-- The exception bit and the halting code never decrease. -/
theorem exc_mono (h : IsChain prior score N n r) {i j : ℕ} (h1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    (r i).exc = true → (r j).exc = true := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => id
  | succ k hk ih => exact fun hk1 he => step_exc (h.step k (by omega) (by omega)) (ih (by omega) he)

theorem halt_mono (h : IsChain prior score N n r) {i j : ℕ} (h1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    (r i).halt ≠ 0 → (r j).halt = (r i).halt := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ k hk ih =>
    intro hk1 hne
    have e := ih (by omega) hne
    rw [step_halt (h.inv_all (by omega) (by omega)) (h.step k (by omega) (by omega)) (by rw [e]; exact hne), e]

theorem pot_bound (h : IsChain prior score N n r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n) :
    pot (r i) = 0 ∨ pot (r i) + (i - 1) ≤ pot (r 1) := by
  revert hi
  induction i, h1 using Nat.le_induction with
  | base => exact fun _ => Or.inr (by omega)
  | succ k hk ih =>
    intro hk1
    have hI := h.inv_all hk (by omega)
    obtain ⟨s1, s2⟩ := step_pot hI (h.step k hk (by omega))
    rcases ih (by omega) with h0 | h0
    · exact Or.inl (s1 h0)
    · by_cases hz : pot (r k) = 0
      · exact Or.inl (s1 hz)
      · have := s2 (Nat.pos_of_ne_zero hz)
        exact Or.inr (by omega)

/-- **Termination**: after `2 |potential| + 4` rounds the loop has ended. -/
theorem phase_end (h : IsChain prior score N n r) {i : ℕ} (hi : 2 * (Item.potential S).card + 4 ≤ i)
    (hin : i ≤ n) : (r i).phase = 4 := by
  have h1 : 1 ≤ i := by omega
  have hI := h.inv_all h1 hin
  rcases h.pot_bound h1 hin with h0 | h0
  · exact phase_four_of_pot hI h0
  · by_cases hz : pot (r i) = 0
    · exact phase_four_of_pot hI hz
    · exfalso
      have hr1 : (r 1).phase = 1 := by rw [h.init]; rfl
      have e1 : pot (r 1) = 2 * Item.rank S (r 1).cur + 3 := pot_one hr1
      have := Item.rank_le_card S (r 1).cur
      omega

theorem pot_lt (h : IsChain prior score N n r) {i j : ℕ} (h1 : 1 ≤ i) (hij : i < j) (hj : j ≤ n)
    (hp : (r i).phase = 1) : pot (r j) < pot (r i) := by
  have hI := h.inv_all h1 (by omega)
  have hlt : pot (r (i + 1)) < pot (r i) :=
    (step_pot hI (h.step i h1 (by omega))).2 (by rw [pot_one hp]; omega)
  have hle : ∀ k, i + 1 ≤ k → k ≤ n → pot (r k) ≤ pot (r (i + 1)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k hk ih =>
      exact fun hk1 => (step_pot_le (h.inv_all (by omega) (by omega)) (h.step k (by omega) (by omega))).trans
        (ih (by omega))
  exact lt_of_le_of_lt (hle j hij hj) hlt

/-- **Each potential interval is executed at most once.** -/
theorem exec_nodup (h : IsChain prior score N n r) {i j : ℕ} (h1 : 1 ≤ i) (hij : i < j) (hj : j < n)
    (hei : Exec (S := S) (N := N) r i) (hej : Exec (S := S) (N := N) r j) : (r i).cur ≠ (r j).cur := by
  intro heq
  have := h.pot_lt h1 hij hj.le hei.1
  rw [pot_one hei.1, pot_one hej.1, heq] at this
  omega

/-- The dyadic rule, for all records. -/
theorem anc_inv (h : IsChain prior score N n r) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hp : (r k).phase ≤ 3)
    (h0 : (r k).cur.1 = 0) : ∀ d, d < (r k).cur.2.1 → ∃ i, 1 ≤ i ∧ i < k ∧ Exec (S := S) (N := N) r i ∧
      (r i).cur = Item.coarse (Item.anc (r k).cur d) ∧ (r (i + 1)).phase ≠ 2 := by
  revert hkn hp h0
  induction k, hk using Nat.le_induction with
  | base =>
    intro _ _ h0 d hd
    have hc : (r 1).cur = Item.init S := by rw [h.init]; rfl
    rw [hc] at h0 hd
    have := init_depth (S := S) h0
    omega
  | succ k hk ih =>
    intro hk1 hp h0 d hd
    have hI := h.inv_all hk (by omega)
    rcases step_kind hI (h.step k hk (by omega)) with h4 | ⟨hph, hcur⟩ | ⟨hp1, hv, hn, hc0, hr, hph, hcur⟩ |
      ⟨hp2, hv, hv', hcur, hph⟩
    · omega
    · rw [hcur] at h0 hd ⊢
      obtain ⟨i, hi1, hik, hE, hc, hph'⟩ := ih (by omega) hph h0 d hd
      exact ⟨i, hi1, by omega, hE, hc, hph'⟩
    · rw [hcur] at h0 hd ⊢
      have hdepth : (Item.left (r k).cur).2.1 = (r k).cur.2.1 + 1 := rfl
      rw [hdepth] at hd
      by_cases hdd : d < (r k).cur.2.1
      · obtain ⟨i, hi1, hik, hE, hc, hph'⟩ := ih (by omega) (by omega) hc0 d hdd
        exact ⟨i, hi1, by omega, hE, by rw [Item.anc_left _ d hdd.le]; exact hc, hph'⟩
      · have hd' : d = (r k).cur.2.1 := by omega
        refine ⟨k, hk, by omega, ⟨hp1, hv, hn⟩, ?_, by omega⟩
        rw [Item.anc_left _ d hd'.le, hd', Item.anc_self]
        exact (coarse_toCoarse hc0).symm
    · have hc0 : (r k).cur.1 = 0 := by
        rcases Item.valid_cases S hv with h | h
        · exact h
        · exfalso
          rw [hcur] at h0
          rcases Item.next_kind S hv h with h' | h'
          · omega
          · rw [h'] at h0; simp [Item.done] at h0
      rw [hcur] at h0 hd ⊢
      have hle := next_depth_le (S := S) hc0 h0
      obtain ⟨i, hi1, hik, hE, hc, hph'⟩ := ih (by omega) (by omega) hc0 d (by omega)
      exact ⟨i, hi1, by omega, hE, by rw [Item.anc_next S hv hc0 h0 d hd]; exact hc, hph'⟩

/-- **The dyadic rule**: a coarse interval of positive depth is executed only after its parent was executed and rejected. -/
theorem exec_parent (h : IsChain prior score N n r) {j : ℕ} (h1 : 1 ≤ j) (hj : j < n)
    (hej : Exec (S := S) (N := N) r j) (h0 : (r j).cur.1 = 0) (hd : 0 < (r j).cur.2.1) :
    ∃ i, 1 ≤ i ∧ i < j ∧ Exec (S := S) (N := N) r i ∧
      (r i).cur = Item.coarse (V3Grid.parent (Item.toCoarse (r j).cur)) ∧ (r (i + 1)).phase ≠ 2 := by
  obtain ⟨i, hi1, hij, hE, hc, hph⟩ := h.anc_inv h1 hj.le (by have := hej.1; omega) h0
    ((r j).cur.2.1 - 1) (by omega)
  exact ⟨i, hi1, hij, hE, by rw [Item.parent_eq_anc _ hd]; exact hc, hph⟩

/-- The corrector round at `i` follows the executed predictor round at `i - 1` on the same interval (accepted). -/
theorem corr_prev (h : IsChain prior score N n r) {i : ℕ} (h2 : 2 ≤ i) (hi : i ≤ n) (hp : (r i).phase = 2) :
    Exec (S := S) (N := N) r (i - 1) ∧ (r (i - 1)).cur = (r i).cur ∧ (r i).Q = (r (i - 1)).Q + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  obtain ⟨hp1, hv, ho, hcur, hQ⟩ := step_corr (h.inv_all hk (by omega)) (h.step k hk (by omega)) hp
  simp only [Nat.add_sub_cancel]
  exact ⟨⟨hp1, hv, ho⟩, hcur.symm, hQ⟩

/-- The number of corrector rounds is at most the number of potential intervals. -/
theorem card_corr_le (h : IsChain prior score N n r) :
    ((Finset.Ico 1 n).filter (fun i => (r i).phase = 2)).card ≤ (Item.potential S).card := by
  have hr1 : (r 1).phase = 1 := by rw [h.init]; rfl
  refine Finset.card_le_card_of_injOn (fun i => (r (i - 1)).cur) ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi
    have h2 : 2 ≤ i := by
      by_contra hc
      have : i = 1 := by omega
      rw [this] at hi
      omega
    obtain ⟨hE, -, -⟩ := h.corr_prev h2 (by omega) hi.2
    exact Item.mem_potential_of_valid S hE.2.1
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi hj hij
    have h2i : 2 ≤ i := by
      by_contra hc
      have : i = 1 := by omega
      rw [this] at hi
      omega
    have h2j : 2 ≤ j := by
      by_contra hc
      have : j = 1 := by omega
      rw [this] at hj
      omega
    obtain ⟨hEi, -, -⟩ := h.corr_prev h2i (by omega) hi.2
    obtain ⟨hEj, -, -⟩ := h.corr_prev h2j (by omega) hj.2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact h.exec_nodup (by omega) (by omega : i - 1 < j - 1) (by omega) hEi hEj hij
    · exact h.exec_nodup (by omega) (by omega : j - 1 < i - 1) (by omega) hEj hEi hij.symm

end IsChain

end SqrtDiffusion.Algorithm.V3Sampler
