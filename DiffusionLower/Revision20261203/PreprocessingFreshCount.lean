import DiffusionLower.Model.Algorithm
import DiffusionLower.Revision20261203.PreprocessingExactCap

/-! Fresh first-disagreement probability charged to the actual sampler,
not to the possibly nonterminating public reference. Work conditionally
on fixed saved state and the fresh seed, before averaging over them. -/

open MeasureTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

variable {C Ω Q R O : Type*} [MeasurableSpace C] [MeasurableSpace Ω]
  [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O]

private theorem active_implies_count_ge (A : Algorithm Ω Q R O) (s : Ω) (f : Q → R)
    {n : ℕ} (h : A.Active f s n) : ((n+1:ℕ):ℝ≥0∞) ≤ A.queryCount f s := by
  by_cases hh : A.Halts f s
  · rw [A.queryCount_eq_haltTime hh]
    exact_mod_cast Nat.succ_le_of_lt ((A.active_iff_lt_haltTime hh n).1 h)
  · rw [A.queryCount_eq_top_of_not_halts hh]
    exact le_top

private theorem reference_prefix_controls_actual (A : Algorithm Ω Q R O) (s : Ω)
    (f g : Q → R) {r : ℕ} (hr : ∀ i < r, A.Active f s i)
    (hAgree : ∀ i < r, f (A.nthQuery f s i)=g (A.nthQuery f s i)) :
    (r:ℝ≥0∞) ≤ A.queryCount g s := by
  cases r with
  | zero => simp
  | succ r =>
      apply active_implies_count_ge A s g
      intro i hi
      rw [← A.stopped_congr s hAgree (hi.trans (Nat.le_succ _))]
      exact hr r (Nat.lt_succ_self r) i hi

/-- If positive `K` obeys `K ρ ≤ 1/2`, the probability of any first
disagreement is bounded by `(2ρ + 1/K)` times the true expected count.
Every event is indexed by a query made *before* that query's answer. -/
theorem fresh_disagreement_charged_to_actual_count
    (A : Algorithm Ω Q R O) (s : Ω) (ν : Measure C) [IsProbabilityMeasure ν]
    (ref : Q → R) (hid : C → Q → R)
    (W : C → Set Q) (hMeas : ∀ t : Q, MeasurableSet {c | t ∈ W c})
    (hAgree : ∀ c t, t ∉ W c → hid c t=ref t) {ρ : ℝ≥0∞}
    (hVis : ∀ t, ν {c | t ∈ W c} ≤ ρ)
    {K : ℕ} (hK : 0 < K) (hSmall : (K:ℝ≥0∞)*ρ ≤ 1/2)
    (hM : Measurable (fun c => A.queryCount (hid c) s))
    {q : ℝ≥0∞} (hq : (∫⁻ c, A.queryCount (hid c) s ∂ν) ≤ q) :
    ν {c | ∃ i, A.Active ref s i ∧ A.nthQuery ref s i ∈ W c} ≤ 2*ρ*q+q/(K:ℝ≥0∞) := by
  classical
  let r := if A.Halts ref s then min K (A.haltTime ref s) else K
  let hit := fun i : ℕ => {c : C | A.nthQuery ref s i ∈ W c}
  let B := ⋃ i ∈ Finset.range r, hit i
  let G := Bᶜ
  have hB : MeasurableSet B := (Finset.range r).measurableSet_biUnion (fun i _ => hMeas _)
  have hrK : r ≤ K := by
    by_cases hh : A.Halts ref s <;> simp [r,hh]
  have hEarly : ν B ≤ (r:ℝ≥0∞)*ρ := by
    exact (measure_biUnion_finset_le _ _).trans (by
      have H := Finset.sum_le_sum (s:=Finset.range r) (fun i _ => hVis (A.nthQuery ref s i))
      simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using H)
  have hrActive (i : ℕ) (hi : i < r) : A.Active ref s i := by
    by_cases hh : A.Halts ref s
    · simp only [r,ite_eq_left hh,lt_min_iff] at hi
      exact (A.active_iff_lt_haltTime hh i).2 hi.2
    · intro j hj
      cases h : A.stopped ref s j
      · rfl
      · exact (hh ⟨j,h⟩).elim
  have hGood c (hc : c ∈ G) : (r:ℝ≥0∞) ≤ A.queryCount (hid c) s :=
    reference_prefix_controls_actual A s ref (hid c) hrActive (fun i hi =>
      (hAgree c _ (fun hm => hc (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨Finset.mem_range.2 hi,hm⟩⟩))).symm)
  have hHalf : (1/2:ℝ≥0∞) ≤ ν G := by
    have he := hEarly.trans ((mul_le_mul' (Nat.cast_le.mpr hrK) le_rfl).trans hSmall)
    change (1/2:ℝ≥0∞) ≤ ν Bᶜ
    rw [measure_compl hB (measure_ne_top _ _),measure_univ]
    exact (tsub_le_tsub_left he 1).trans' (by norm_num)
  have hRcost : (r:ℝ≥0∞)*ν G ≤ q := by
    have hG : MeasurableSet G := hB.compl
    rw [← setLIntegral_const,← lintegral_indicator hG]
    exact (lintegral_mono (fun c => by
      by_cases h : c ∈ G
      · rw [indicator_of_mem h]
        exact hGood c h
      · rw [indicator_of_notMem h]
        exact zero_le)).trans hq
  have hRsmall : (r:ℝ≥0∞) ≤ 2*q := by
    calc
      _ = 2*((r:ℝ≥0∞)*(1/2)) := by
        have ht : (2:ℝ≥0∞)*(1/2)=1 := by
          rw [one_div]
          exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
        rw [mul_left_comm,ht,mul_one]
      _ ≤ _ := mul_le_mul' le_rfl ((mul_le_mul' le_rfl hHalf).trans hRcost)
  have hEarly' : ν B ≤ 2*ρ*q := hEarly.trans
    ((mul_le_mul' hRsmall le_rfl).trans_eq (by ac_rfl))
  let L := {c : C | (K:ℝ≥0∞) ≤ A.queryCount (hid c) s}
  have hLate : ν L ≤ q/(K:ℝ≥0∞) :=
    count_event_le_expected ν _ hM (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top K) hq
  have hCover : {c : C | ∃ i, A.Active ref s i ∧ A.nthQuery ref s i ∈ W c} ⊆ B ∪ L := by
    intro c hc
    obtain ⟨i,hi,hw⟩ := hc
    by_cases hCB : c ∈ B
    · exact Or.inl hCB
    · apply Or.inr
      have hNot : r ≤ i := by
        by_contra! h
        exact hCB (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨Finset.mem_range.2 h,hw⟩⟩)
      have hKr : K ≤ r := by
        by_cases hh : A.Halts ref s
        · have hi' := (A.active_iff_lt_haltTime hh i).1 hi
          simp only [r,ite_eq_left hh]
          refine le_min le_rfl ?_
          by_contra! H
          have hEq : r = A.haltTime ref s := by simp [r,hh,min_eq_right H.le]
          omega
        · simp [r,hh]
      exact (Nat.cast_le.mpr hKr).trans (hGood c hCB)
  exact (measure_mono hCover).trans ((measure_union_le _ _).trans (add_le_add hEarly' hLate))

/-- Uniform form with an absolute constant, without any assumed expected
query budget for the public reference after training. -/
theorem fresh_disagreement_le_six_visibility_times_true_cost
    (A : Algorithm Ω Q R O) (s : Ω) (ν : Measure C) [IsProbabilityMeasure ν]
    (ref : Q → R) (hid : C → Q → R)
    (W : C → Set Q) (hMeas : ∀ t : Q, MeasurableSet {c | t ∈ W c})
    (hAgree : ∀ c t, t ∉ W c → hid c t=ref t) {ρ : ℝ≥0∞}
    (hVis : ∀ t, ν {c | t ∈ W c} ≤ ρ)
    (hM : Measurable (fun c => A.queryCount (hid c) s))
    {q : ℝ≥0∞} (hq : (∫⁻ c, A.queryCount (hid c) s ∂ν) ≤ q) :
    ν {c | ∃ i, A.Active ref s i ∧ A.nthQuery ref s i ∈ W c} ≤ 6*ρ*q := by
  classical
  by_cases h0 : ρ=0
  · have hM0 : ∀ i : ℕ, ν {c | A.nthQuery ref s i ∈ W c}=0 := fun i =>
      le_antisymm ((h0 ▸ hVis (A.nthQuery ref s i))) zero_le
    have hS : {c : C | ∃ i, A.Active ref s i ∧ A.nthQuery ref s i ∈ W c} ⊆
        ⋃ i : ℕ, {c | A.nthQuery ref s i ∈ W c} := by
      rintro c ⟨i,_,hi⟩
      exact mem_iUnion.2 ⟨i,hi⟩
    exact (measure_mono hS).trans (by rw [measure_iUnion_null hM0,h0,mul_zero,zero_mul])
  by_cases hR : (1/4:ℝ≥0∞) ≤ ρ
  · have hOne : 1 ≤ 6*ρ := by
      have h : (1:ℝ≥0∞) ≤ 6/4 := (ENNReal.le_div_iff_mul_le
        (Or.inl (by norm_num)) (Or.inl (by norm_num))).2 (by norm_num)
      calc
        _ ≤ 6*((1/4:ℝ≥0∞)) := by simpa only [div_eq_mul_inv,one_mul] using h
        _ ≤ _ := mul_le_mul' le_rfl hR
    have hS : {c : C | ∃ i, A.Active ref s i ∧ A.nthQuery ref s i ∈ W c} ⊆
        {c : C | (1:ℝ≥0∞) ≤ A.queryCount (hid c) s} := by
      rintro c ⟨i,hActive,_⟩
      have hFirst : A.Active (hid c) s 0 := by
        intro j hj
        obtain rfl : j=0 := Nat.eq_zero_of_le_zero hj
        exact hActive 0 (Nat.zero_le _)
      change (1:ℝ≥0∞) ≤ _
      simpa only [zero_add,Nat.cast_one] using active_implies_count_ge A s (hid c) hFirst
    have hE := count_event_le_expected ν _ hM one_ne_zero ENNReal.one_ne_top hq
    rw [div_one] at hE
    exact (measure_mono hS).trans (hE.trans (by simpa only [one_mul] using mul_le_mul' hOne (le_refl q)))
  have ht : ρ ≠ ∞ := (lt_of_not_ge hR).trans (by norm_num : (1/4:ℝ≥0∞) < ∞) |>.ne
  let x := ρ.toReal
  have hx : 0 < x := ENNReal.toReal_pos h0 ht
  have hx1 : x < 1/4 := by
    have h := ENNReal.toReal_lt_toReal ht (by norm_num : (1/4:ℝ≥0∞) ≠ ∞) |>.2 (lt_of_not_ge hR)
    simpa using h
  let R0 := 1/(2*x)
  let K := ⌊R0⌋₊
  have hR0 : 2 < R0 := (lt_div_iff₀ (by positivity)).2 (by linarith)
  have hK1 : (K:ℝ) ≤ R0 := Nat.floor_le (by positivity)
  have hK2 : R0 < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have hK3 : R0/2 ≤ (K:ℝ) := by linarith
  have hK : 0 < K := by exact_mod_cast (show (0:ℝ) < K by linarith)
  have hSmall : (K:ℝ≥0∞)*ρ ≤ 1/2 := by
    have H : (K:ℝ)*x ≤ 1/2 := by
      apply (mul_le_mul_of_nonneg_right hK1 hx.le).trans_eq
      unfold R0
      field_simp [hx.ne']
    have H' := ENNReal.ofReal_le_ofReal H
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_toReal ht,
      ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one] at H'
    simpa using H'
  have hInvK : (K:ℝ≥0∞)⁻¹ ≤ 4*ρ := by
    have hKr : (0:ℝ) < K := by exact_mod_cast hK
    have H : ((K:ℝ))⁻¹ ≤ 4*x := by
      rw [← one_div]
      apply (div_le_iff₀ hKr).2
      have hs := mul_le_mul_of_nonneg_left hK3 (show 0 ≤ 4*x by positivity)
      obtain hEq : 4*x*(R0/2)=1 := by unfold R0; field_simp [hx.ne']; ring
      linarith
    have H' := ENNReal.ofReal_le_ofReal H
    rw [ENNReal.ofReal_inv_of_pos hKr,ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal ht] at H'
    simpa using H'
  have H := fresh_disagreement_charged_to_actual_count A s ν ref hid W hMeas hAgree hVis hK hSmall hM hq
  apply H.trans
  rw [div_eq_mul_inv]
  exact (add_le_add le_rfl (mul_le_mul' le_rfl hInvK)).trans_eq (by ring)

end
end DiffusionLower.Revision20261203
