import DiffusionLower.CurrentManuscript.WrappedRetainedProbability

/-! The actual retained periodic local event has a dimension-free logarithmic size sum. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SquareRoot.ImportanceCutoff

theorem current_wrapped_compact_retained_sum {ell : ℝ} (hl : 0<ell)
    {lo hi : ℝ≥0} (hlo : 0<lo) {ζ : ℝ} (hζ : 0<ζ) (hζ1 : ζ≤1) :
    ∃ C : ℝ, 0<C ∧ ∀ {m N : ℕ}, 1≤m → ∀ {v t esc : ℝ}, 0<v → 0<t →
      Real.toNNReal (wrappedBridgeVariance v t)∈Icc lo hi →
      0<esc → esc≤1 → currentScoreLog esc≤m →
      ∀ (x : Euc m) (indices : Finset ℕ), indices⊆Finset.range N →
      ∀ (E : (j : ℕ) → Set (Fin (2^j) → Fin m → ℝ)),
      (∀j∈indices,MeasurableSet (E j)) →
      (∀j∈indices,∀U∈E j,|empiricalWrappedReal (wrappedPhaseCloud U) ell v 0-1|≤1/4) →
      (∀j∈indices,(1/2:ℝ≥0∞) ≤ iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (2^j) (E j)) →
      (∑j∈indices,(retainedBookLaw
        (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (2^j)) (E j)).real
          (currentWrappedPayloadBad ell v t (ζ*esc) x))≤C*sqrt ((m:ℝ)*currentScoreLog esc) := by
  obtain ⟨_Cwin,C,hWin,hC,hComp⟩ := wrapped_compact_probability_sum hl hlo
    (ζ:=ζ/2) (by positivity) (by linarith)
  refine ⟨2*C,by positivity,?_⟩
  intro m N hm v t esc hv ht hs he he1 hLm x indices hindices E hE hRet hMass
  have hEach (j : ℕ) (hj : j∈indices) := current_wrapped_retained_probability hl hv ht
    (show 0≤ζ*esc by positivity) (by positivity : 0<(2:ℕ)^j) x (E j) (hE j hj) (hRet j hj) (hMass j hj)
  have hSum := Finset.sum_le_sum hEach
  rw [← Finset.mul_sum] at hSum
  have hRaw := hComp hm _ hs (wrappedBridgeCenter v t x) he he1 hLm indices hindices
  have hRaw' := mul_le_mul_of_nonneg_left hRaw (by norm_num : (0:ℝ)≤2)
  have hEq : ζ/2*esc=ζ*esc/2 := by ring
  rw [hEq] at hRaw'
  exact hSum.trans (hRaw'.trans_eq (by ring))

end DiffusionLower.CurrentManuscript
