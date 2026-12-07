import SqrtDiffusion.Algorithm.V3SamplerItems

/-! # The v3 sampler: grid arithmetic of the items

`docs/implementation/V3-sampler.md`.  Deterministic facts about `Item.start`, `Item.stop`, `Item.next`, `Item.left`, the
ancestors of coarse items and the potential function `Item.rank` used for termination and for the nodup count of the
adaptive loop.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Parameters

variable (S : DirApproxSchedData)

namespace Item

/-- The ancestor at depth `d` of a coarse item `⟨i, n⟩`: `⟨d, n / 2^(i-d)⟩`. -/
def anc (c : Item) (d : ℕ) : Σ _ : ℕ, ℕ := ⟨d, c.2.2 / 2 ^ (c.2.1 - d)⟩

/-- The set of potential intervals as items. -/
def potential : Finset Item :=
  (Gr S).coarse.image (fun p => Item.coarse p) ∪ (range (Gr S).boundaryCount).image (fun b => Item.bnd b)

/-- The order of the loop: `p` is strictly before `c` if it starts earlier, or starts at the same time and is longer. -/
def Before (p c : Item) : Prop := start S p < start S c ∨ (start S p = start S c ∧ stop S c < stop S p)

/-- The number of potential items not strictly before `c`. -/
def rank (c : Item) : ℕ := ((potential S).filter (fun p => ¬ Before S p c)).card


/-! ### Auxiliary facts -/

theorem hF_eq : (Gr S).hF = S.hF := rfl

theorem start_coarse {c : Item} (hc : valid S c) (h0 : c.1 = 0) :
    start S c = (Gr S).start (toCoarse c) := by
  simp [start, hc, h0]

theorem stop_coarse {c : Item} (hc : valid S c) (h0 : c.1 = 0) :
    stop S c = (Gr S).stop (toCoarse c) := by
  simp [stop, hc, h0]

theorem start_bnd {c : Item} (hc : valid S c) (h1 : c.1 = 1) :
    start S c = ((Gr S).boundaryPiece c.2.1).left := by
  simp [start, hc, h1]

theorem stop_bnd {c : Item} (hc : valid S c) (h1 : c.1 = 1) :
    stop S c = ((Gr S).boundaryPiece c.2.1).right := by
  simp [stop, hc, h1]

theorem mem_coarse_of_valid {c : Item} (hc : valid S c) (h0 : c.1 = 0) :
    toCoarse c ∈ (Gr S).coarse := by
  rcases hc with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · omega

theorem lt_boundaryCount_of_valid {c : Item} (hc : valid S c) (h1 : c.1 = 1) :
    c.2.1 < (Gr S).boundaryCount := by
  rcases hc with ⟨h, _⟩ | ⟨_, h, _⟩
  · omega
  · exact h

theorem valid_cases {c : Item} (hc : valid S c) : c.1 = 0 ∨ c.1 = 1 := by
  rcases hc with ⟨h, _⟩ | ⟨h, _, _⟩
  · exact Or.inl h
  · exact Or.inr h

theorem valid_coarse_iff {c : Item} (h0 : c.1 = 0) : valid S c ↔ toCoarse c ∈ (Gr S).coarse := by
  unfold valid
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _, _⟩)
    · exact h
    · omega
  · intro h; exact Or.inl ⟨h0, h⟩

theorem not_valid_done : ¬ valid S done := by
  simp [valid, done]

theorem bnd_left_lt {b : ℕ} (hb : b < (Gr S).boundaryCount) :
    ((Gr S).boundaryPiece b).left < (Gr S).uMax := by
  set G := Gr S
  have h1 : (b : ℝ) < G.termLength / G.hF := Nat.lt_ceil.1 hb
  have h2 := (lt_div_iff₀ G.hF_pos).1 h1
  unfold V3Grid.termLength at h2
  unfold V3Grid.boundaryPiece
  simp only
  linarith

theorem bnd_left_lt_right {b : ℕ} (hb : b < (Gr S).boundaryCount) :
    ((Gr S).boundaryPiece b).left < ((Gr S).boundaryPiece b).right := by
  set G := Gr S
  have h := G.initialPiece_left_lt_right (k := G.rootCount + b) (by unfold V3Grid.initialCount; omega)
  rwa [G.initialPiece_boundary b hb] at h

theorem start_lt_uMax_of_valid {c : Item} (hc : valid S c) : start S c < (Gr S).uMax := by
  rcases valid_cases S hc with h0 | h1
  · rw [start_coarse S hc h0]
    exact (Gr S).start_lt_uMax (mem_coarse_of_valid S hc h0)
  · rw [start_bnd S hc h1]
    exact bnd_left_lt S (lt_boundaryCount_of_valid S hc h1)

theorem valid_of_mem_potential {c : Item} (hc : c ∈ potential S) : valid S c := by
  unfold potential at hc
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hc
  rcases hc with ⟨p, hp, rfl⟩ | ⟨b, hb, rfl⟩
  · exact Or.inl ⟨rfl, hp⟩
  · exact Or.inr ⟨rfl, Finset.mem_range.1 hb, rfl⟩

theorem dyadic_split (i n : ℕ) :
    min (padicValNat 2 (n + 1)) i ≤ i ∧
      n + 1 = 2 ^ (min (padicValNat 2 (n + 1)) i) * ((n + 1) / 2 ^ (min (padicValNat 2 (n + 1)) i)) ∧
      (min (padicValNat 2 (n + 1)) i < i → (n + 1) / 2 ^ (min (padicValNat 2 (n + 1)) i) % 2 = 1) := by
  set v := padicValNat 2 (n + 1) with hv
  have hdvd : 2 ^ (min v i) ∣ n + 1 :=
    (pow_dvd_pow 2 (min_le_left v i)).trans (pow_padicValNat_dvd (p := 2) (n := n + 1))
  refine ⟨min_le_right _ _, (Nat.mul_div_cancel' hdvd).symm, ?_⟩
  intro hlt
  have hvi : v < i := by
    by_contra hh
    rw [min_eq_right (not_lt.1 hh)] at hlt
    exact lt_irrefl _ hlt
  rw [min_eq_left hvi.le]
  by_contra hodd
  have hev : 2 ∣ (n + 1) / 2 ^ v := by omega
  apply pow_succ_padicValNat_not_dvd (p := 2) (n := n + 1) (by omega)
  rw [pow_succ]
  obtain ⟨k, hk⟩ := hev
  have hdv : 2 ^ v ∣ n + 1 := pow_padicValNat_dvd
  refine ⟨k, ?_⟩
  have := Nat.mul_div_cancel' hdv
  rw [hk] at this
  calc n + 1 = 2 ^ v * (2 * k) := this.symm
    _ = 2 ^ v * 2 * k := by ring

theorem mesh_sub_mul (i a : ℕ) (ha : a ≤ i) :
    (Gr S).mesh (i - a) = 2 ^ a * (Gr S).mesh i := by
  have h := (Gr S).pow_mul_mesh i
  have h2 := (Gr S).pow_mul_mesh (i - a)
  have hpow : (2 : ℝ) ^ i = 2 ^ (i - a) * 2 ^ a := by rw [← pow_add]; congr 1; omega
  have hp : (0 : ℝ) < 2 ^ (i - a) := by positivity
  rw [hpow] at h
  have : 2 ^ (i - a) * (2 ^ a * (Gr S).mesh i) = 2 ^ (i - a) * (Gr S).mesh (i - a) := by
    linear_combination h - h2
  exact (mul_left_cancel₀ hp.ne' this).symm

/-- The successor of a valid item starts at its right endpoint and is valid or `done`. -/
theorem next_spec {c : Item} (hc : valid S c) :
    (valid S (next S c) ∨ next S c = done) ∧ start S (next S c) = stop S c := by
  rcases valid_cases S hc with h0 | h1
  · have hmem := mem_coarse_of_valid S hc h0
    rw [stop_coarse S hc h0]
    obtain ⟨k, i, n⟩ := c
    simp only at h0
    subst h0
    simp only [toCoarse] at hmem
    have hm := (Gr S).mem_coarse.1 hmem
    simp only at hm
    obtain ⟨hle, hdiv, hodd⟩ := dyadic_split i n
    set a := min (padicValNat 2 (n + 1)) i with ha
    set r := (n + 1) / 2 ^ a with hr
    have hrr : (n : ℝ) + 1 = 2 ^ a * r := by exact_mod_cast hdiv
    have hmesh := mesh_sub_mul S i a hle
    have hstop : (Gr S).stop ⟨i, n⟩ = (Gr S).uMin + (r : ℝ) * (Gr S).mesh (i - a) := by
      unfold V3Grid.stop
      simp only
      rw [hmesh, hrr]; ring
    have hstop2 : (Gr S).stop (toCoarse ((0, i, n) : Item)) = (Gr S).uMin + (r : ℝ) * (Gr S).mesh (i - a) := hstop
    have hle_term := (Gr S).stop_le_termStart hmem
    have hrle : (r : ℝ) * (Gr S).mesh (i - a) ≤ (Gr S).rootCount * (Gr S).hC := by
      rw [hstop] at hle_term
      unfold V3Grid.termStart at hle_term
      linarith
    have hmp := (Gr S).mesh_pos (i - a)
    have hpm := (Gr S).pow_mul_mesh (i - a)
    have hrle' : r ≤ (Gr S).rootCount * 2 ^ (i - a) := by
      have : (r : ℝ) ≤ (Gr S).rootCount * 2 ^ (i - a) := by
        have h3 : (r : ℝ) * (Gr S).mesh (i - a) ≤ ((Gr S).rootCount * 2 ^ (i - a)) * (Gr S).mesh (i - a) := by
          calc (r : ℝ) * (Gr S).mesh (i - a) ≤ (Gr S).rootCount * (Gr S).hC := hrle
            _ = _ := by rw [← hpm]; ring
        exact le_of_mul_le_mul_right h3 hmp
      exact_mod_cast this
    have hfd : i - a < (Gr S).fineDepth := by omega
    by_cases hb : i - a = 0 ∧ (Gr S).rootCount ≤ r
    · have hnext : next S (0, i, n) = bnd 0 := by
        unfold next
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true hb)]
      rw [hnext]
      have hv : valid S (bnd 0) := Or.inr ⟨rfl, (Gr S).boundaryCount_pos, rfl⟩
      refine ⟨Or.inl hv, ?_⟩
      rw [start_bnd S hv rfl, hstop2]
      simp only [bnd]
      rw [(Gr S).boundaryPiece_zero_left]
      have hreq : r = (Gr S).rootCount := le_antisymm (by have := hb.1; rw [this] at hrle'; simpa using hrle') hb.2
      unfold V3Grid.termStart
      rw [hb.1, (Gr S).mesh_zero, hreq]
    · have hnext : next S (0, i, n) = (0, i - a, r) := by
        unfold next
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false hb)]
      rw [hnext]
      have hrlt : r < (Gr S).rootCount * 2 ^ (i - a) := by
        refine lt_of_le_of_ne hrle' ?_
        intro heq
        by_cases hz : i - a = 0
        · apply hb
          refine ⟨hz, ?_⟩
          rw [hz] at heq; simp at heq; omega
        · have halt : a < i := by omega
          have := hodd halt
          have h2 : 2 ∣ 2 ^ (i - a) := dvd_pow_self 2 hz
          have : 2 ∣ r := by rw [heq]; exact Dvd.dvd.mul_left h2 _
          omega
      have hv : valid S ((0, i - a, r) : Item) :=
        Or.inl ⟨rfl, (Gr S).mem_coarse.2 ⟨hfd, hrlt⟩⟩
      refine ⟨Or.inl hv, ?_⟩
      rw [start_coarse S hv rfl, hstop2]
      simp [toCoarse, V3Grid.start]
  · have hb := lt_boundaryCount_of_valid S hc h1
    rw [stop_bnd S hc h1]
    obtain ⟨k, b, m⟩ := c
    simp only at h1 hb
    subst h1
    simp only
    have hnext : next S (1, b, m) = if b + 1 < (Gr S).boundaryCount then bnd (b + 1) else done := by
      simp [next]
    rw [hnext]
    by_cases hlt : b + 1 < (Gr S).boundaryCount
    · simp only [hlt, ite_true]
      have hv : valid S (bnd (b + 1)) := Or.inr ⟨rfl, hlt, rfl⟩
      refine ⟨Or.inl hv, ?_⟩
      rw [start_bnd S hv rfl]
      simp only [bnd]
      have h1 := bnd_left_lt S hlt
      unfold V3Grid.boundaryPiece at h1 ⊢
      simp only [Nat.cast_add, Nat.cast_one] at h1 ⊢
      rw [min_eq_left h1.le]
    · simp only [hlt, ite_false]
      refine ⟨Or.inr (by simp), ?_⟩
      have hbe : b = (Gr S).boundaryCount - 1 := by omega
      have := (Gr S).boundaryPiece_last_right
      rw [← hbe] at this
      show start S done = _
      rw [this]
      simp [start, not_valid_done]


theorem init_spec : valid S (init S) ∧ start S (init S) = (Gr S).uMin := by
  unfold init
  by_cases hr : 0 < (Gr S).rootCount
  · simp only [hr, ite_true]
    have hlt : (Gr S).hF < (Gr S).hC := by
      by_contra h
      have := (Gr S).rootCount_eq_zero_of_not h
      omega
    have hmem : (⟨0, 0⟩ : Σ _ : ℕ, ℕ) ∈ (Gr S).coarse :=
      (Gr S).mem_coarse.2 ⟨((Gr S).lt_fineDepth_iff 0).2 (by rw [(Gr S).mesh_zero]; exact hlt), by simpa using hr⟩
    have hv : valid S (coarse ⟨0, 0⟩) := Or.inl ⟨rfl, hmem⟩
    refine ⟨hv, ?_⟩
    rw [start_coarse S hv rfl]
    simp [toCoarse, coarse, V3Grid.start]
  · have h0 : (Gr S).rootCount = 0 := by omega
    simp only [hr, ite_false]
    have hv : valid S (bnd 0) := Or.inr ⟨rfl, (Gr S).boundaryCount_pos, rfl⟩
    refine ⟨hv, ?_⟩
    rw [start_bnd S hv rfl]
    simp only [bnd]
    rw [(Gr S).boundaryPiece_zero_left]
    unfold V3Grid.termStart
    rw [h0]; simp

theorem start_init : start S (init S) = (Gr S).uMin := by
  exact (init_spec S).2

theorem valid_init : valid S (init S) := by
  exact (init_spec S).1

/-- A valid item is a potential item. -/
theorem mem_potential_of_valid {c : Item} (hc : valid S c) : c ∈ potential S := by
  unfold potential
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases valid_cases S hc with h0 | h1
  · left
    refine ⟨toCoarse c, mem_coarse_of_valid S hc h0, ?_⟩
    obtain ⟨k, i, n⟩ := c
    have h0 : k = 0 := h0
    subst h0
    rfl
  · right
    refine ⟨c.2.1, Finset.mem_range.2 (lt_boundaryCount_of_valid S hc h1), ?_⟩
    obtain ⟨k, i, n⟩ := c
    have h1 : k = 1 := h1
    have hn : n = 0 := by
      rcases hc with ⟨h, _⟩ | ⟨_, _, h⟩
      · exact absurd h (by omega)
      · exact h
    subst h1; subst hn
    rfl

theorem start_lt_stop {c : Item} (hc : valid S c) : start S c < stop S c := by
  rcases valid_cases S hc with h0 | h1
  · rw [start_coarse S hc h0, stop_coarse S hc h0, V3Grid.stop_eq_start_add]
    linarith [(Gr S).mesh_pos (toCoarse c).1]
  · rw [start_bnd S hc h1, stop_bnd S hc h1]
    exact bnd_left_lt_right S (lt_boundaryCount_of_valid S hc h1)

theorem uMin_le_start (c : Item) : (Gr S).uMin ≤ start S c := by
  by_cases hc : valid S c
  · rcases valid_cases S hc with h0 | h1
    · rw [start_coarse S hc h0]
      exact (Gr S).uMin_le_start _
    · rw [start_bnd S hc h1]
      exact (Gr S).uMin_le_termStart.trans ((Gr S).boundaryPiece_left_ge _)
  · simp [start, hc]
    exact (Gr S).uMin_lt_uMax.le

theorem start_le_uMax (c : Item) : start S c ≤ (Gr S).uMax := by
  by_cases hc : valid S c
  · exact (start_lt_uMax_of_valid S hc).le
  · simp [start, hc]

theorem stop_le_uMax (c : Item) : stop S c ≤ (Gr S).uMax := by
  by_cases hc : valid S c
  · rcases valid_cases S hc with h0 | h1
    · rw [stop_coarse S hc h0]
      exact ((Gr S).stop_le_termStart (mem_coarse_of_valid S hc h0)).trans (Gr S).termStart_lt_uMax.le
    · rw [stop_bnd S hc h1]
      exact (Gr S).boundaryPiece_right_le _
  · simp [stop, hc]

theorem start_done : start S done = (Gr S).uMax := by
  simp [start, not_valid_done]

theorem stop_done : stop S done = (Gr S).uMax := by
  simp [stop, not_valid_done]

/-- A valid coarse item has depth below the fine depth. -/
theorem depth_lt_fineDepth {c : Item} (hc : valid S c) (h0 : c.1 = 0) : c.2.1 < (Gr S).fineDepth := by
  exact ((Gr S).mem_coarse.1 (mem_coarse_of_valid S hc h0)).1

/-- The next item of a valid item is valid or `done`. -/
theorem valid_next {c : Item} (hc : valid S c) : valid S (next S c) ∨ next S c = done := by
  exact (next_spec S hc).1

/-- The interval of `𝒯` after an accepted item starts at its right endpoint (for `next = done`, the right endpoint is `u_max`). -/
theorem start_next {c : Item} (hc : valid S c) : start S (next S c) = stop S c := by
  exact (next_spec S hc).2

/-- A coarse item has coarse or boundary successor; a boundary item has boundary successor or `done`. -/
theorem next_kind {c : Item} (hc : valid S c) :
    (c.1 = 1 → (next S c).1 = 1 ∨ next S c = done) := by
  intro h1
  obtain ⟨k, b, m⟩ := c
  simp only at h1
  subst h1
  simp only [next, one_ne_zero, ite_false, ite_true]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem valid_left {c : Item} (hc : valid S c) (h0 : c.1 = 0) (hr : refinable S c) : valid S (left c) := by
  have hmem := mem_coarse_of_valid S hc h0
  rw [valid_coarse_iff S (c := left c) rfl]
  exact ((Gr S).children_mem_coarse_iff hmem).2 hr

theorem left_fst (c : Item) : (left c).1 = 0 := rfl

theorem start_left {c : Item} (hc : valid S c) (h0 : c.1 = 0) (hr : refinable S c) :
    start S (left c) = start S c := by
  have hv := valid_left S hc h0 hr
  rw [start_coarse S hv rfl, start_coarse S hc h0]
  exact V3Grid.start_leftChild (Gr S) (toCoarse c)

theorem stop_left_lt {c : Item} (hc : valid S c) (h0 : c.1 = 0) (hr : refinable S c) :
    stop S (left c) < stop S c := by
  have hv := valid_left S hc h0 hr
  rw [stop_coarse S hv rfl, stop_coarse S hc h0]
  have h1 := V3Grid.stop_leftChild (Gr S) (toCoarse c)
  have h2 := (Gr S).stop_eq_start_add (toCoarse c)
  have h3 := (Gr S).mesh_pos (toCoarse c).1
  show (Gr S).stop (V3Grid.leftChild (toCoarse c)) < _
  rw [h1, h2]
  linarith

/-- A valid coarse item that is not refinable has no valid children (`2 h_f ≥ h`): this is the last coarse scale. -/
theorem not_refinable_iff {c : Item} (hc : valid S c) (h0 : c.1 = 0) :
    ¬ refinable S c ↔ ¬ valid S (left c) := by
  have hmem := mem_coarse_of_valid S hc h0
  rw [valid_coarse_iff S (c := left c) rfl]
  exact not_congr ((Gr S).children_mem_coarse_iff hmem).symm

/-- The ancestors of the successor of a coarse item at depths below the depth of the successor are those of the item. -/
theorem anc_next {c : Item} (hc : valid S c) (h0 : c.1 = 0) (h1 : (next S c).1 = 0) :
    ∀ d, d < (next S c).2.1 → anc (next S c) d = anc c d := by
  obtain ⟨k, i, n⟩ := c
  have h0 : k = 0 := h0
  subst h0
  intro d hd
  obtain ⟨hle, hdiv, hodd⟩ := dyadic_split i n
  set a := min (padicValNat 2 (n + 1)) i with ha
  set r := (n + 1) / 2 ^ a with hr
  by_cases hb : i - a = 0 ∧ (Gr S).rootCount ≤ r
  · exfalso
    have hnext : next S (0, i, n) = bnd 0 := by
      unfold next
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true hb)]
    rw [hnext] at h1
    simp [bnd] at h1
  · have hnext : next S (0, i, n) = (0, i - a, r) := by
      unfold next
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false hb)]
    rw [hnext]
    rw [hnext] at hd
    have hd : d < i - a := hd
    have hodd' : r % 2 = 1 := hodd (by omega)
    set e := i - a - d with he
    have hie : i - d = a + e := by omega
    have hepos : 1 ≤ e := by omega
    have hQ2 : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
    have hdecomp := Nat.div_add_mod r (2 ^ e)
    have hlt := Nat.mod_lt r (show 2 ^ e > 0 by positivity)
    have hρodd : r % 2 ^ e % 2 = 1 := by rw [Nat.mod_mod_of_dvd r hQ2]; exact hodd'
    have hρpos : 1 ≤ r % 2 ^ e := by omega
    have hPpos : 0 < 2 ^ a := by positivity
    set q := r / 2 ^ e with hq
    set ρ := r % 2 ^ e with hρ
    have key : n + 1 = 2 ^ a * 2 ^ e * q + 2 ^ a * ρ := by
      rw [hdiv]
      conv_lhs => rw [← hdecomp]
      ring
    have hPρ1 : 1 ≤ 2 ^ a * ρ := Nat.mul_pos hPpos hρpos
    have hPρ2 : 2 ^ a * ρ < 2 ^ a * 2 ^ e := Nat.mul_lt_mul_of_pos_left hlt hPpos
    have hdivq : n / (2 ^ a * 2 ^ e) = q := by
      apply Nat.div_eq_of_lt_le
      · linarith
      · nlinarith
    simp only [anc]
    show (⟨d, r / 2 ^ (i - a - d)⟩ : Σ _ : ℕ, ℕ) = ⟨d, n / 2 ^ (i - d)⟩
    rw [hie, pow_add, hdivq]

/-- The ancestors of the left half at depths up to the depth of the item are those of the item. -/
theorem anc_left (c : Item) : ∀ d, d ≤ c.2.1 → anc (left c) d = anc c d := by
  intro d hd
  obtain ⟨k, i, n⟩ := c
  have hd : d ≤ i := hd
  simp only [anc, left]
  have h : i + 1 - d = (i - d) + 1 := by omega
  rw [h, pow_succ, mul_comm (2 ^ (i - d)) 2, Nat.mul_div_mul_left _ _ (by norm_num)]

theorem anc_self (c : Item) : anc c c.2.1 = toCoarse c := by
  simp [anc, toCoarse]

/-- The parent of a coarse item of positive depth is the ancestor one level up. -/
theorem parent_eq_anc (c : Item) (hd : 0 < c.2.1) : V3Grid.parent (toCoarse c) = anc c (c.2.1 - 1) := by
  obtain ⟨k, i, n⟩ := c
  have hd : 0 < i := hd
  have h : i - (i - 1) = 1 := by omega
  simp [V3Grid.parent, anc, toCoarse, h]


/-- Every valid item has a potential item with the same endpoints (itself, unless it is a boundary item with a
non-zero third coordinate). -/
theorem exists_potential_rep {c : Item} (hc : valid S c) :
    ∃ p ∈ potential S, start S p = start S c ∧ stop S p = stop S c := by
  rcases valid_cases S hc with h0 | h1
  · refine ⟨c, ?_, rfl, rfl⟩
    unfold potential
    rw [Finset.mem_union, Finset.mem_image]
    left
    refine ⟨toCoarse c, mem_coarse_of_valid S hc h0, ?_⟩
    obtain ⟨k, i, n⟩ := c
    have h0 : k = 0 := h0
    subst h0
    rfl
  · have hb := lt_boundaryCount_of_valid S hc h1
    have hv : valid S (bnd c.2.1) := Or.inr ⟨rfl, hb, rfl⟩
    refine ⟨bnd c.2.1, ?_, ?_, ?_⟩
    · unfold potential
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      right
      exact ⟨c.2.1, Finset.mem_range.2 hb, rfl⟩
    · rw [start_bnd S hv rfl, start_bnd S hc h1]; rfl
    · rw [stop_bnd S hv rfl, stop_bnd S hc h1]; rfl

theorem before_irrefl (c : Item) : ¬ Before S c c := by
  unfold Before
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

theorem before_of_start_lt {q c c' : Item} (h : start S c < start S c') (hq : Before S q c) :
    Before S q c' := by
  rcases hq with hq | ⟨hq1, hq2⟩
  · exact Or.inl (hq.trans h)
  · exact Or.inl (hq1 ▸ h)

theorem before_of_start_eq {q c c' : Item} (h : start S c = start S c') (h' : stop S c' ≤ stop S c)
    (hq : Before S q c) : Before S q c' := by
  rcases hq with hq | ⟨hq1, hq2⟩
  · exact Or.inl (h ▸ hq)
  · exact Or.inr ⟨hq1.trans h, lt_of_le_of_lt h' hq2⟩

theorem rank_lt_of_rep {c c' : Item}
    (hsub : ∀ q, Before S q c → Before S q c') (hnew : ∃ p ∈ potential S, ¬ Before S p c ∧ Before S p c') :
    rank S c' < rank S c := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨p, hp, h1, h2⟩ := hnew
    exact ⟨p, Finset.mem_filter.2 ⟨hp, h1⟩, fun h => (Finset.mem_filter.1 h).2 h2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, fun h => hq.2 (hsub q h)⟩

/-- `done` has rank `0`; a valid item has positive rank. -/
theorem rank_done : rank S done = 0 := by
  unfold rank
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  rw [not_not]
  left
  rw [start_done]
  exact start_lt_uMax_of_valid S (valid_of_mem_potential S hp)

theorem rank_pos {c : Item} (hc : valid S c) : 0 < rank S c := by
  obtain ⟨p, hp, hs, ht⟩ := exists_potential_rep S hc
  unfold rank
  apply Finset.card_pos.2
  refine ⟨p, Finset.mem_filter.2 ⟨hp, ?_⟩⟩
  unfold Before
  rintro (h | ⟨_, h⟩)
  · rw [hs] at h; exact lt_irrefl _ h
  · rw [ht] at h; exact lt_irrefl _ h

theorem rank_next_lt {c : Item} (hc : valid S c) : rank S (next S c) < rank S c := by
  obtain ⟨p, hp, hs, ht⟩ := exists_potential_rep S hc
  have hlt := start_lt_stop S hc
  have hn := start_next S hc
  refine rank_lt_of_rep S (fun q hq => before_of_start_lt S (by rw [hn]; exact hlt) hq) ⟨p, hp, ?_, ?_⟩
  · unfold Before
    rintro (h | ⟨_, h⟩)
    · rw [hs] at h; exact lt_irrefl _ h
    · rw [ht] at h; exact lt_irrefl _ h
  · left
    rw [hs, hn]; exact hlt

theorem rank_left_lt {c : Item} (hc : valid S c) (h0 : c.1 = 0) (hr : refinable S c) :
    rank S (left c) < rank S c := by
  obtain ⟨p, hp, hs, ht⟩ := exists_potential_rep S hc
  have hlt := stop_left_lt S hc h0 hr
  have hst := start_left S hc h0 hr
  refine rank_lt_of_rep S (fun q hq => before_of_start_eq S hst.symm hlt.le hq) ⟨p, hp, ?_, ?_⟩
  · unfold Before
    rintro (h | ⟨_, h⟩)
    · rw [hs] at h; exact lt_irrefl _ h
    · rw [ht] at h; exact lt_irrefl _ h
  · right
    refine ⟨by rw [hs, hst], ?_⟩
    rw [ht]; exact hlt

theorem rank_le_card (c : Item) : rank S c ≤ (potential S).card := by
  exact Finset.card_filter_le _ _

end Item

end SqrtDiffusion.Algorithm.V3Sampler
