import DiffusionLower.Main.RevisedPaddingWitnesses
import DiffusionLower.Main.RevisedIntrinsicScalars

/-! Revised Section 6 query lower bound with the exponential remainder, for
the same intrinsic class and exact padded hard inputs, in either KL order. -/

open MeasureTheory SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.RevisedPadding
noncomputable section

universe u
open DiffusionLower.Dense.Revised (countConstant countConstant_pos denseSpatialConstant
  one_le_denseSpatialConstant)
open DiffusionLower.SquareRoot.Revised (queryRate queryRate_pos)

def intrinsicQueryConstant : ℝ := min (queryRate/2) (countConstant/2)

theorem intrinsicQueryConstant_pos : 0 < intrinsicQueryConstant :=
  lt_min (div_pos queryRate_pos (by norm_num)) (div_pos countConstant_pos (by norm_num))

set_option maxHeartbeats 1400000 in
theorem intrinsic_query_both_kl :
    ∃ d₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ 1 ≤ d₀ ∧
      ∀ (d : ℕ) (D δ esc eps : ℝ), (d₀:ℝ) ≤ D → D ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ 1 → 0 < eps → eps ≤ 1/16 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ],
          let S := intrinsicBothScoresClass d D δ esc C
          positiveTerminatesOn A μ S →
          (positiveForwardKLOn A μ S ≤ ENNReal.ofReal (eps^2) ∨
            positiveReverseKLOn A μ S ≤ ENNReal.ofReal (eps^2)) →
          ENNReal.ofReal (intrinsicQueryConstant*max 1 (max (windowTerm D esc) (massTerm D esc eps)))
            ≤ positiveCountOn A μ S := by
  obtain ⟨M,hM,hχ⟩ := Dense.exists_bound_deriv_cutoff
  obtain ⟨ds,hds,hs⟩ := SquareRoot.Revised.exists_absolute_terminal_threshold
  obtain ⟨dd,_,hdense⟩ := Dense.Revised.exists_dense_dimension_threshold
  let d₀ := 2*max ds dd
  let C := max (14+40*M) denseSpatialConstant
  have hC : 1 ≤ C := one_le_denseSpatialConstant.trans (le_max_right _ _)
  have hd₀ : 1 ≤ d₀ := by
    have hh : 4 ≤ max ds dd := hds.trans (le_max_left _ _)
    dsimp [d₀]
    omega
  refine ⟨d₀,C,hC,hd₀,?_⟩
  intro d D δ esc eps hD hDd hδ hδ' hesc hesc' heps heps' Ω _ A μ _ S hTerm hKL
  let m := ⌊D⌋₊
  have hdmax : ((max ds dd : ℕ):ℝ) ≤ D := by
    have hdmin : (max ds dd : ℕ) ≤ d₀ := by dsimp [d₀]; omega
    exact (Nat.cast_le.mpr hdmin).trans hD
  have hmmax : max ds dd ≤ m := Nat.le_floor hdmax
  have hms : ds ≤ m := (le_max_left _ _).trans hmmax
  have hmdense : dd ≤ m := (le_max_right _ _).trans hmmax
  have hm4 : 4 ≤ m := hds.trans hms
  have hm0 : 0 < m := by omega
  have hD2 : 2 ≤ D := by
    have hn : 4 ≤ max ds dd := hds.trans (le_max_left _ _)
    have h4 : (4:ℝ) ≤ ((max ds dd:ℕ):ℝ) := by exact_mod_cast hn
    exact (by norm_num : (2:ℝ) ≤ 4).trans (h4.trans hdmax)
  have hD1 : 1 ≤ D := by linarith
  have hmD : (m:ℝ) ≤ D := (floor_geometry hD2).2
  have hmd : m ≤ d := Nat.cast_le.mp (hmD.trans hDd)
  let B := simulated A hmd
  let T := pullbackClass hmd hm0 hδ hδ' hD1 hmD S
  have hkl : positiveForwardKLOn B μ T ≤ ENNReal.ofReal (eps^2) ∨
      positiveReverseKLOn B μ T ≤ ENNReal.ofReal (eps^2) :=
    hKL.imp (fun h => (forward_simulated_le A hmd hm0 hδ hδ' hD1 hmD μ S).trans h)
      (fun h => (reverse_simulated_le A hmd hm0 hδ hδ' hD1 hmD μ S).trans h)
  have hH : positiveSquaredHellingerOn B μ T ≤ eps^2 := by
    apply Real.iSup_le _ (sq_nonneg eps)
    exact revised_pointwise_squaredHellinger_of_uniform_kl B μ (S:=T) hkl
  have ht : positiveTerminatesOn B μ T :=
    terminates_simulated A hmd hm0 hδ hδ' hD1 hmD μ S hTerm
  have hcount : positiveCountOn B μ T ≤ positiveCountOn A μ S :=
    count_simulated_le A hmd hm0 hδ hδ' hD1 hmD μ S
  obtain ⟨hd1,hd2,hd3⟩ := hdense m hmdense
  have hdC : denseSpatialConstant ≤ C := le_max_right _ _
  have hmC : 14+40*M ≤ C := le_max_left _ _
  have hDlocal := Dense.Revised.accuracy_dependent_of_membership hm0 hd1 hd2 hd3 hδ hδ'
    heps heps' B μ T (mem_pullback_sign hmd hm0 hδ hδ' hD1 hmD hC)
    (mem_pullback_denseRef hmd hm0 hδ hδ' hD1 hmD hC hdC)
    (fun book K hK hScore => mem_pullback_dense hmd hm0 hδ hδ' hD1 hmD _ book
      hC hdC _ _ hK Dense.Revised.A₀_pos hScore) ht hH
  have hdRate : ENNReal.ofReal ((countConstant/2)*max 1 (massTerm D esc eps)) ≤
      positiveCountOn A μ S := by
    apply (ENNReal.ofReal_le_ofReal ?_).trans (hDlocal.trans hcount)
    apply (mul_le_mul_of_nonneg_left (max_grow_le (massTerm_floor (esc:=esc) (eps:=eps) hD2))
      (by positivity [countConstant_pos])).trans_eq
    ring
  rcases eq_or_lt_of_le hesc with he | he
  · have h0w : windowTerm D esc = 0 := by simp [windowTerm,← he]
    have h0m : massTerm D esc eps = 0 := by simp [massTerm,← he]
    rw [h0w,h0m,max_self]
    have ha : intrinsicQueryConstant * max 1 (0:ℝ) ≤ (countConstant/2)*max 1 (massTerm D esc eps) := by
      rw [h0m,max_eq_left zero_le_one,mul_one,mul_one]
      exact min_le_right _ _
    exact (ENNReal.ofReal_le_ofReal ha).trans hdRate
  · have hTV : positiveTVOn B μ T ≤ 3/16 := by
      apply Real.iSup_le _ (by norm_num)
      intro I
      apply (totalVariationDistance_le_sqrt_squaredHellinger _ _).trans
      have h := Real.sqrt_le_sqrt ((positive_squaredHellinger_le_on B μ T I).trans hH)
      rw [Real.sqrt_sq heps.le] at h
      exact h.trans (heps'.trans (by norm_num))
    have hhW : 0 ≤ SquareRoot.Revised.width m esc SquareRoot.Revised.windowConstant :=
      zero_le_one.trans (SquareRoot.Revised.publicWidth_reserves hm4 he hesc').1
    have hReference := mem_pullback_sparseRef hmd hm0 hδ hδ' hD1 hmD hC hmC hM he.le
    have hHidden := fun (book : SquareRoot.Revised.Hidden m SquareRoot.Revised.sizeRate
        (SquareRoot.Revised.width m esc SquareRoot.Revised.windowConstant)) =>
      mem_pullback_sparse hmd hm0 hδ hδ' hD1 hmD hC hmC hM hχ he hhW book
    have hRaw := SquareRoot.Revised.count_ge_window_fraction_of_mem B μ hm4 hδ hδ'
      he hesc' hReference hHidden (hs m hms).1 (hs m hms).2 ht hTV
    have hScale := (SquareRoot.Revised.count_scale_bounds (d:=m) (esc:=esc)
      (κ:=SquareRoot.Revised.sizeRate) (C:=SquareRoot.Revised.windowConstant)
      (SquareRoot.Revised.scale_pos (show 2 ≤ m by omega) he hesc')
      SquareRoot.Revised.sizeRate_pos SquareRoot.Revised.sizeRate_le_one
      (by norm_num [SquareRoot.Revised.windowConstant])).1
    have hQ : queryRate*max 1 (Real.sqrt ((m:ℝ)/SquareRoot.Revised.scale m esc)) ≤
        (SquareRoot.Revised.count m SquareRoot.Revised.sizeRate
          (SquareRoot.Revised.width m esc SquareRoot.Revised.windowConstant) : ℝ)/16 := by
      calc
        _ = (SquareRoot.Revised.sizeRate/(8*SquareRoot.Revised.windowConstant) *
            max 1 (Real.sqrt ((m:ℝ)/SquareRoot.Revised.scale m esc)))/16 := by
          unfold queryRate
          ring
        _ ≤ _ := div_le_div_of_nonneg_right hScale (by norm_num)
    have hsRate : ENNReal.ofReal ((queryRate/2)*max 1 (windowTerm D esc)) ≤
        positiveCountOn A μ S := by
      apply (ENNReal.ofReal_le_ofReal ?_).trans ((ENNReal.ofReal_le_ofReal hQ).trans (hRaw.trans hcount))
      apply (mul_le_mul_of_nonneg_left (max_grow_le (windowTerm_floor hD2 hm4 he hesc'))
        (by positivity [queryRate_pos])).trans_eq
      ring
    exact common_query_rate hsRate hdRate

end
end DiffusionLower.RevisedPadding
