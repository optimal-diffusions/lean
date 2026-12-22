import DiffusionLower.CurrentManuscript.WrappedSharedVariances
import DiffusionLower.CurrentManuscript.WrappedDyadicSizes

/-! Literal finite hidden sizes with variances fixed before the gradient allowance. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SquareRoot.ImportanceCutoff
theorem current_wrapped_finite_shared_variances {ell β : ℝ} (hl : 0<ell) (hβ : 0<β) :
    ∃ v T : ℝ, 1<v ∧ 1<T ∧ ∀ ζ : ℝ, 0<ζ → ζ≤1 →
    ∃ C : ℝ, ∃ m₀ : ℕ, 0<C ∧ 1≤m₀ ∧ ∀ m≥m₀,
      let k := (currentWrappedDyadicBand (β*m)).card
      let n := currentWrappedBandSizes β m
      let θ := exp (-(β/16)*m)
      let μ := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
      let E := fun i : Fin k => originalWrappedRetentionEvent ell v T θ m (n i)
      0<k ∧ (∀i,0<n i ∧ exp (β*m)≤(n i:ℝ) ∧ (n i:ℝ)≤exp (2*β*m)) ∧
      (∀i,MeasurableSet (E i) ∧ (1/2:ℝ≥0∞) ≤ iidLaw μ (n i) (E i)) ∧
      ∀ {esc : ℝ}, 0<esc → esc≤1 → currentScoreLog esc≤m →
      ∀ t,1/2≤t → t≤2*T → ∀ x : Euc m,
      (k:ℝ)⁻¹*(∑i : Fin k,(retainedBookLaw (iidLaw μ (n i)) (E i)).real
        (currentWrappedPayloadBad ell v t (ζ*esc) x))≤C*sqrt (currentScoreLog esc/(m:ℝ)) := by
  obtain ⟨v,T,hv,hT,hAll⟩ := current_wrapped_local_shared_variances hl hβ
  refine ⟨v,T,hv,hT,?_⟩
  intro ζ hζ hζ1
  obtain ⟨C,m₀,hC,hm₀,h⟩ := hAll ζ hζ hζ1
  refine ⟨C,m₀,hC,hm₀,?_⟩
  intro m hm k n θ μ E
  obtain ⟨hk,hRet,hBound⟩ := h m hm
  refine ⟨hk,?_,?_,?_⟩
  · intro i
    have hm1 : 1≤m := hm₀.trans hm
    have hsize := currentWrappedDyadicBand_size (show 0≤β*(m:ℝ) by positivity) (currentWrappedBandIndex_mem (β*m) i)
    refine ⟨by dsimp [n,currentWrappedBandSizes]; positivity,?_,?_⟩
    · simpa only [n,currentWrappedBandSizes,Nat.cast_pow,Nat.cast_ofNat] using hsize.1
    · simpa only [n,currentWrappedBandSizes,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using hsize.2
  · intro i
    exact hRet _ (currentWrappedBandIndex_mem (β*m) i)
  · intro esc he he1 hLm t ht htT x
    have hh := hBound he he1 hLm t ht htT x
    rw [← currentWrappedBand_sum (β*m)] at hh
    exact hh

end DiffusionLower.CurrentManuscript
