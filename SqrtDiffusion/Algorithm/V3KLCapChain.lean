import Mathlib.MeasureTheory.Function.Floor
import SqrtDiffusion.Algorithm.V3SamplerFinal
import SqrtDiffusion.Algorithm.V3SamplerCapChain
import SqrtDiffusion.Algorithm.V3KLCapCount

/-! # The reserved count of the recorded history under a cap
(`top_down_proof.tex`, Section 3.1 (budget rule), Section 7 (`prop:count`), Section 8.2)

`docs/implementation/V3-kl-cap.md`.

The query count `𝒬` of Algorithm `alg:sampler` is the sum of the reserved allowances, `𝒬 = A_loc · Q` (the budget rule adds
`A_loc` before every local step; `Rec.Q` counts the reservations).  `reservedCount x = ⌊A_loc Q⌋` is a natural number, at most
the cap `N` on every execution (`IsChain.budget`) and at least the number of score evaluations (`V3SamplerCapFinal`,
`execCalls_le_reserved`).

* `reservedCount_le_qgood`: along every chain of the comparison process, `𝒬 ≤ 𝒬_good + N 1_{Exc}`
  (`lem:count-before-first-exception`: before the first exception the reserved count is at most `𝒬_good`, and the budget rule
  bounds it by `N` otherwise).
* `not_exh_of_full`: if `A_loc` times the number of potential intervals is at most `N` (the full allowance `W`), the budget
  is never exhausted (`prop:hellinger-cap`: "at `M = W` there is no exhaustion").
* `ae_reservedCount_le_cap_impl`: the implementation never exceeds the cap (`CountLE`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.V3Comparison SqrtDiffusion.Complexity.V3Count
  SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards

variable {S : DirApproxSchedData}

theorem lastRec_eq_rr {n : ℕ} (x : RecHist S n) : lastRec n x = rr x n := by
  have h := lastRec_restrict (le_refl n) x
  rwa [frestrictLe₂_self'] at h

/-- The reserved query count `𝒬 = ⌊A_loc · Q⌋` of a recorded history (the sum of the allowances added by the budget rule). -/
def reservedCount (S : DirApproxSchedData) (x : RecHist S (nMax S)) : ℕ :=
  ⌊S.sched.common.localAllowance * (((lastRec (nMax S) x).Q : ℕ) : ℝ)⌋₊

theorem measurable_reservedCount : Measurable (reservedCount S) := by
  unfold reservedCount
  have h1 : Measurable (fun x : RecHist S (nMax S) => (lastRec (nMax S) x).Q) :=
    (show Measurable (fun r : Rec S => r.Q) by fun_prop).comp (measurable_lastRec _)
  have h2 : Measurable (fun x : RecHist S (nMax S) =>
      S.sched.common.localAllowance * (((lastRec (nMax S) x).Q : ℕ) : ℝ)) :=
    (measurable_from_nat (f := fun k : ℕ => S.sched.common.localAllowance * (k : ℝ))).comp h1
  exact Measurable.nat_floor h2

set_option linter.unusedSectionVars false

variable {prior : Measure (Pt S)} [IsProbabilityMeasure prior] {score : ℝ → Pt S → Pt S} {N : ℕ}
  [SamplerHyp S prior score]

theorem reservedCount_le_real (x : RecHist S (nMax S)) :
    (reservedCount S x : ℝ) ≤ S.sched.common.localAllowance * (((rr x (nMax S)).Q : ℕ) : ℝ) := by
  unfold reservedCount
  rw [lastRec_eq_rr]
  have hA := S.sched.common.localAllowance_pos
  exact Nat.floor_le (by positivity)

/-- **The budget rule**: along a chain, `A_loc Q ≤ N`, hence the reserved count is at most the cap. -/
theorem reservedCount_le_cap {x : RecHist S (nMax S)} (hx : IsChain prior score N (nMax S) (rr x)) :
    reservedCount S x ≤ N := by
  have hn : 1 ≤ nMax S := by unfold nMax; omega
  have hb := hx.budget hn le_rfl
  have h1 := reservedCount_le_real (S := S) x
  have : (reservedCount S x : ℝ) ≤ N := h1.trans hb
  exact_mod_cast this

/-- The reserved count of the implementation never exceeds the cap `N`, almost surely. -/
theorem ae_reservedCount_le_cap_impl (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax)
    (Kc : Item → Kernel (Pt S × Seeds S) (Pt S)) [∀ c, IsMarkovKernel (Kc c)] :
    ∀ᵐ x ∂(implLaw prior score N tf Kc), reservedCount S x ≤ N := by
  filter_upwards [ae_isChain_impl (prior := prior) (score := score) (N := N) tf Kc] with x hx
  have hn : 1 ≤ nMax S := by unfold nMax; omega
  have hb := hx.budget hn le_rfl
  have h1 := reservedCount_le_real (S := S) x
  have h2 : ((rr x (nMax S)).erase).Q = (rr x (nMax S)).Q := rfl
  have : (reservedCount S x : ℝ) ≤ N := by
    refine h1.trans ?_
    simpa [h2] using hb
  exact_mod_cast this

/-- **`𝒬 ≤ 𝒬_good + N 1_{Exc}`** along every chain of the comparison process (`Q_good` of `qgood`). -/
theorem reservedCount_le_qgood {εsc : ℝ} (G : DirKLSchedCal S) (GLc : DirKLSchedCalLast S)
    (hprior : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior ≠ ∞) (hscore : Measurable (Function.uncurry score))
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log S.data.delta / 2) εsc)
    {cv : ℝ} (hcv0 : 0 ≤ cv) (hcv : cv ≤ S.X.κ / 32000)
    {x : RecHist S (nMax S)} (hx : IsChain prior score N (nMax S) (rr x)) (h0 : rr x 0 = default) :
    (reservedCount S x : ℝ) ≤ qgood prior N cv x +
      (N : ℝ) * (ExcSet (nMax S)).indicator (fun _ => (1 : ℝ)) x := by
  have hn : 1 ≤ nMax S := by unfold nMax; omega
  have hA := S.sched.common.localAllowance_pos
  have hV := valid_runOf G GLc hprior hscore hass hcv0 hcv hx h0
  have hcount := V3Grid.queryCount_le_Qgood hV hA.le
  have hq0 : 0 ≤ qgood prior N cv x := by
    refine le_trans ?_ hcount
    show 0 ≤ S.sched.common.localAllowance * (((runOf (S := S) N x).toHistory score).reservations : ℝ)
    positivity
  by_cases hex : x ∈ ExcSet (nMax S)
  · rw [Set.indicator_of_mem hex]
    have := reservedCount_le_cap hx
    have h2 : (reservedCount S x : ℝ) ≤ N := by exact_mod_cast this
    linarith
  · rw [Set.indicator_of_notMem hex]
    have hexc : ∀ i ≤ nMax S, (rr x i).exc = false := by
      intro i hi
      by_contra hne
      exact hex ⟨i, hi, by rw [← rr_of_le (x := x) hi]; simpa using hne⟩
    have hQ := Q_le_reservations (S := S) (score := score) (N := N) hx hexc hn le_rfl
    refine (reservedCount_le_real x).trans ?_
    have hQ' : (((rr x (nMax S)).Q : ℕ) : ℝ) ≤
        (((runOf (S := S) N x).toHistory score).reservations : ℝ) := by exact_mod_cast hQ
    calc S.sched.common.localAllowance * (((rr x (nMax S)).Q : ℕ) : ℝ)
        ≤ S.sched.common.localAllowance * (((runOf (S := S) N x).toHistory score).reservations : ℝ) :=
          mul_le_mul_of_nonneg_left hQ' hA.le
      _ ≤ qgood prior N cv x := hcount
      _ = qgood prior N cv x + (N : ℝ) * 0 := by ring

/-- **The budget is never exhausted at the full allowance**: if `A_loc · #potential ≤ N`, a chain has no halting code `1`.
(The reservations made before a failing budget test and the pending interval are distinct potential intervals.) -/
theorem not_exh_of_full {x : RecHist S (nMax S)} (hx : IsChain prior score N (nMax S) (rr x))
    (h0 : rr x 0 = default)
    (hN : S.sched.common.localAllowance * ((Item.potential S).card : ℝ) ≤ N) :
    x ∉ ExhSet (nMax S) := by
  rintro ⟨i, hi, hh⟩
  rw [← rr_of_le (x := x) hi] at hh
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [h0] at hh
      exact absurd hh (by simp [Rec.halt, default, Inhabited.default, Rec.mk])
    · exact h
  obtain ⟨j, hj1, hjn, hne, hnext, hph, hv⟩ := halt_first hx (k := 1) one_ne_zero ⟨i, hi1, hi, hh⟩
  obtain ⟨-, hOOB⟩ := exh_round hx hj1 hjn hph hne hnext
  have hA := S.sched.common.localAllowance_pos
  have hQ := hx.Q_eq hj1 hjn.le
  have hsub : ((Finset.Ico 1 j).filter (fun i => Exec (S := S) (N := N) (rr x) i)).image
      (fun i => (rr x i).cur) ⊆ (Item.potential S).erase (rr x j).cur := by
    intro c hc
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hc
    rw [Finset.mem_filter, Finset.mem_Ico] at hi'
    rw [Finset.mem_erase]
    exact ⟨cur_ne_of_exec_lt hx hi'.1.1 hi'.1.2 hjn.le hi'.2 hph,
      Item.mem_potential_of_valid S hi'.2.2.1⟩
  have hinj : Set.InjOn (fun i => (rr x i).cur)
      ((Finset.Ico 1 j).filter (fun i => Exec (S := S) (N := N) (rr x) i) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at ha hb
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · exact hx.exec_nodup ha.1.1 hlt (by omega) ha.2 hb.2 hab
    · exact hx.exec_nodup hb.1.1 hlt (by omega) hb.2 ha.2 hab.symm
  have hcard : (rr x j).Q + 1 ≤ (Item.potential S).card := by
    rw [hQ]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj,
      Finset.card_erase_of_mem (Item.mem_potential_of_valid S hv)] at h1
    have h2 : 0 < (Item.potential S).card := Finset.card_pos.2 ⟨_, Item.mem_potential_of_valid S hv⟩
    omega
  have hOOB' : (N : ℝ) < S.sched.common.localAllowance * (((rr x j).Q : ℝ) + 1) := hOOB
  have hc' : (((rr x j).Q : ℝ) + 1) ≤ ((Item.potential S).card : ℝ) := by exact_mod_cast hcard
  have := mul_le_mul_of_nonneg_left hc' hA.le
  linarith

theorem measurableSet_ExcSet (n : ℕ) : MeasurableSet (ExcSet (S := S) n) := by
  have h : ExcSet (S := S) n =
      ⋃ i : ℕ, ⋃ h : i ≤ n, {x : RecHist S n | (x ⟨i, mem_Iic.2 h⟩).exc = true} := by
    ext x; simp [ExcSet]
  rw [h]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi => ?_
  have hm : Measurable (fun x : RecHist S n => (x ⟨i, mem_Iic.2 hi⟩).exc) :=
    (show Measurable (fun r : Rec S => r.exc) by fun_prop).comp (measurable_pi_apply _)
  exact hm (measurableSet_singleton true)

/-- A non-negative measurable function with `∫⁻ ofReal f ≤ ofReal V` is integrable with `∫ f ≤ V`. -/
theorem integrable_integral_le_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) {V : ℝ} (hV : 0 ≤ V)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal V) : Integrable f μ ∧ ∫ x, f x ∂μ ≤ V := by
  refine ⟨⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)).2
      (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hV h

end SqrtDiffusion.Algorithm.V3Sampler
