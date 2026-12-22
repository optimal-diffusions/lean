import DiffusionLower.Model.Algorithm
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! First disagreement is controlled by the true execution's query count,
with the literal source factor two and no reference-termination premise. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

private def disagreementPrefix {C Ω Q R O : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O]
    (A : Algorithm Ω Q R O) (s : Ω) (ref : Q → R) (W : C → Set Q) : ℕ → Set C
  | 0 => ∅
  | n+1 => disagreementPrefix A s ref W n ∪ {c | A.Active ref s n ∧ A.nthQuery ref s n ∈ W c}

private def disagreementPotential (p : ℝ) := 2*p-p^2

private theorem disagreementPotential_step {p p' ρ : ℝ}
    (_hp : 0 ≤ p) (hpp : p ≤ p') (hp' : p' ≤ 1) (hinc : p' ≤ p+ρ) :
    disagreementPotential p'-disagreementPotential p ≤ 2*ρ*(1-p) := by
  have hprod := mul_nonneg (sub_nonneg.mpr hinc) (show 0 ≤ 1-p by linarith)
  dsimp [disagreementPotential]
  nlinarith only [hprod,sq_nonneg (p'-p)]

/-- Source `lem:preprocessing-coupling`, conditionally on the enlarged
history and fresh seed. The reference execution may never stop. -/
theorem fresh_disagreement_le_two_visibility_times_true_cost
    {C Ω Q R O : Type*} [MeasurableSpace C] [MeasurableSpace Ω]
    [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O]
    (A : Algorithm Ω Q R O) (s : Ω) (ν : Measure C) [IsProbabilityMeasure ν]
    (ref : Q → R) (hid : C → Q → R) (W : C → Set Q)
    (hMeas : ∀ t : Q, MeasurableSet {c | t ∈ W c})
    (hAgree : ∀ c t, t ∉ W c → hid c t=ref t) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hVis : ∀ t, ν {c | t ∈ W c} ≤ ENNReal.ofReal ρ) :
    ν {c | ∃ i, A.Active ref s i ∧ A.nthQuery ref s i ∈ W c} ≤
      ENNReal.ofReal (2*ρ)*(∫⁻ c, A.queryCount (hid c) s ∂ν) := by
  classical
  let B := disagreementPrefix A s ref W
  have hB (n : ℕ) : MeasurableSet (B n) := by
    induction n with
    | zero => exact MeasurableSet.empty
    | succ n ih => exact ih.union ((MeasurableSet.const _).inter (hMeas _))
  have hBmono : Monotone B := monotone_nat_of_le_succ fun n => subset_union_left
  have hBmem (n : ℕ) (c : C) : c ∈ B n ↔ ∃ i<n, A.Active ref s i ∧ A.nthQuery ref s i ∈ W c := by
    induction n with
    | zero => simp [B,disagreementPrefix]
    | succ n ih =>
      change (c ∈ B n ∨ (A.Active ref s n ∧ A.nthQuery ref s n ∈ W c)) ↔ _
      rw [ih]
      constructor
      · rintro (⟨i,hi,ha,hw⟩ | ⟨ha,hw⟩)
        · exact ⟨i,by omega,ha,hw⟩
        · exact ⟨n,by omega,ha,hw⟩
      · rintro ⟨i,hi,ha,hw⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact Or.inl ⟨i,hlt,ha,hw⟩
        · exact Or.inr ⟨ha,hw⟩
  let H (i : ℕ) : Set C := if A.Active ref s i then (B i)ᶜ else ∅
  have hH (i : ℕ) : MeasurableSet (H i) := by
    unfold H
    split
    · exact (hB i).compl
    · exact MeasurableSet.empty
  have hActive (c : C) (i : ℕ) (hc : c ∈ H i) : A.Active (hid c) s i := by
    have ha : A.Active ref s i := by
      by_contra h
      simp only [H,ite_eq_right h,Set.mem_empty_iff_false] at hc
    have hclean : c ∉ B i := by simpa only [H,ite_eq_left ha,Set.mem_compl_iff] using hc
    have hagree : ∀ k < i, ref (A.nthQuery ref s k)=hid c (A.nthQuery ref s k) := by
      intro k hk
      apply (hAgree c _ ?_).symm
      intro hw
      exact hclean ((hBmem i c).2 ⟨k,hk,(fun j hj => ha j (hj.trans hk.le)),hw⟩)
    intro j hj
    rw [← A.stopped_congr s hagree hj]
    exact ha j hj
  have hcost (n : ℕ) : ∑ i ∈ Finset.range n, ν (H i) ≤ ∫⁻ c, A.queryCount (hid c) s ∂ν := by
    have hint (i : ℕ) : (∫⁻ c, (H i).indicator (fun _ => (1:ℝ≥0∞)) c ∂ν) = ν (H i) := by
      rw [lintegral_indicator (hH i)]
      simp
    calc
      _ = ∫⁻ c, ∑ i ∈ Finset.range n, (H i).indicator (fun _ => (1:ℝ≥0∞)) c ∂ν := by
        rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hH i))]
        simp_rw [hint]
      _ ≤ _ := lintegral_mono fun c => by
        calc
          _ ≤ ∑ i ∈ Finset.range n, if A.Active (hid c) s i then (1:ℝ≥0∞) else 0 := by
            apply Finset.sum_le_sum
            intro i _
            by_cases hc : c ∈ H i
            · rw [Set.indicator_of_mem hc,ite_eq_left (hActive c i hc)]
            · rw [Set.indicator_of_notMem hc]
              exact zero_le
          _ ≤ _ := ENNReal.sum_le_tsum (Finset.range n)
  let p (n : ℕ) : ℝ := ν.real (B n)
  have hp0 (n : ℕ) : 0 ≤ p n := measureReal_nonneg
  have hp1 (n : ℕ) : p n ≤ 1 := measureReal_le_one
  have hpmono : Monotone p := fun i j hij => measureReal_mono (hBmono hij)
  have hstep (n : ℕ) : disagreementPotential (p (n+1))-disagreementPotential (p n) ≤ 2*ρ*ν.real (H n) := by
    by_cases ha : A.Active ref s n
    · have hinc : p (n+1) ≤ p n+ρ := by
        have hnew : ν.real {c | A.Active ref s n ∧ A.nthQuery ref s n ∈ W c} ≤ ρ := by
          have h := (measure_mono (show {c | A.Active ref s n ∧ A.nthQuery ref s n ∈ W c} ⊆
            {c | A.nthQuery ref s n ∈ W c} from fun _ hc => hc.2)).trans (hVis _)
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hρ)
        exact (measureReal_union_le _ _).trans (add_le_add le_rfl hnew)
      have heq : ν.real (H n) = 1-p n := by
        change ν.real (if A.Active ref s n then (B n)ᶜ else ∅) = 1-p n
        rw [ite_eq_left ha,measureReal_compl (hB n),probReal_univ]
      rw [heq]
      exact disagreementPotential_step (hp0 n) (hpmono (Nat.le_succ _)) (hp1 _) hinc
    · have heq : B (n+1)=B n := by ext c; simp [B,disagreementPrefix,ha]
      simp only [p,heq,sub_self,H,ite_eq_right ha,measureReal_empty,mul_zero]
      exact le_rfl
  have hfinite (n : ℕ) : p n ≤ 2*ρ*(∑ i ∈ Finset.range n, ν.real (H i)) := by
    have hpot : disagreementPotential (p n) ≤ 2*ρ*(∑ i ∈ Finset.range n, ν.real (H i)) := by
      induction n with
      | zero => simp [p,B,disagreementPrefix,disagreementPotential]
      | succ n ih => rw [Finset.sum_range_succ]; nlinarith only [hstep n,ih]
    have hself : p n ≤ disagreementPotential (p n) := by
      dsimp [disagreementPotential]
      nlinarith [mul_nonneg (hp0 n) (show 0 ≤ 1-p n from sub_nonneg.mpr (hp1 n))]
    exact hself.trans hpot
  have hbound (n : ℕ) : ν (B n) ≤ ENNReal.ofReal (2*ρ)*(∫⁻ c, A.queryCount (hid c) s ∂ν) := by
    calc
      _ = ENNReal.ofReal (p n) := (ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal (2*ρ*(∑ i ∈ Finset.range n, ν.real (H i))) := ENNReal.ofReal_le_ofReal (hfinite n)
      _ = ENNReal.ofReal (2*ρ)*(∑ i ∈ Finset.range n, ν (H i)) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hρ),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact ofReal_measureReal
      _ ≤ _ := mul_le_mul' (le_refl _) (hcost n)
  have hever : {c | ∃ i, A.Active ref s i ∧ A.nthQuery ref s i ∈ W c} = ⋃ n, B n := by
    ext c
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨i,ha,hw⟩
      exact ⟨i+1,(hBmem (i+1) c).2 ⟨i,by omega,ha,hw⟩⟩
    · rintro ⟨n,hn⟩
      obtain ⟨i,_,ha,hw⟩ := (hBmem n c).1 hn
      exact ⟨i,ha,hw⟩
  rw [hever,hBmono.measure_iUnion]
  exact iSup_le hbound

end DiffusionLower.CurrentManuscript
