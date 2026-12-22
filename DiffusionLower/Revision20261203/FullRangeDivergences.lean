import DiffusionLower.Revision20261203.FullRangeMain
import SqrtDiffusion.Probability.TotalVariationDensity

/-! December 3 Theorem 4.5, §5.1 and Appendix B.3: uniform forward or
reverse KL, the intrinsic TV query rate, and the ambient inverse budget. -/

open MeasureTheory Real SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

open RevisedPadding
universe u

theorem uniform_hellinger_of_either_kl {d : ℕ} {D δ esc ε : ℝ} {Ω : Type u}
    [MeasurableSpace Ω] (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc))
    (hKL : positiveForwardKLOn A μ S ≤ ENNReal.ofReal (ε^2) ∨
      positiveReverseKLOn A μ S ≤ ENNReal.ofReal (ε^2)) :
    positiveSquaredHellingerOn A μ S ≤ ε^2 :=
  Real.iSup_le (revised_pointwise_squaredHellinger_of_uniform_kl A μ (S:=S) hKL) (sq_nonneg ε)

theorem uniform_hellinger_of_tv {d : ℕ} {D δ esc τ : ℝ} {Ω : Type u}
    [MeasurableSpace Ω] (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc))
    (hτ : 0 ≤ τ) (hTV : positiveTVOn A μ S ≤ τ) :
    positiveSquaredHellingerOn A μ S ≤ 2*τ := by
  apply Real.iSup_le _ (by positivity)
  intro I
  exact (squaredHellinger_le_two_mul_totalVariationDistance I.val.target
    (positiveOutput A μ I.val)).trans
    (mul_le_mul_of_nonneg_left ((positive_tv_le_on A μ S I).trans hTV) (by norm_num))

/-- Both directions of KL in the actual, simultaneous-regularity ambient
class. The old result retains the exponential remainder for comparison. -/
theorem ambient_full_range_either_kl_query :
    ∃ d₀ : ℕ, ∃ c C : ℝ, 1 ≤ d₀ ∧ 0 < c ∧ 3072 ≤ C ∧
      ∀ (d : ℕ) (δ esc ε : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ 1 → 0 < ε → ε ≤ exp (-64)/32 → ε ≤ 1/1024 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ],
          let S := revisedBothScoresClass d d δ esc C
          positiveTerminatesOn A μ S →
          (positiveForwardKLOn A μ S ≤ ENNReal.ofReal (ε^2) ∨
            positiveReverseKLOn A μ S ≤ ENNReal.ofReal (ε^2)) →
          esc^2 < 20480*ε^2/log (d/(δ*ε)) ∧
          ENNReal.ofReal (c*max 1 (max (windowTerm d esc) ((d:ℝ)*esc^2/ε^2))) ≤
            positiveCountOn A μ S := by
  obtain ⟨d₀,c,C,hd₀,hc,hC,h⟩ := ambient_full_range_hellinger_query
  refine ⟨d₀,c,C,hd₀,hc,hC,?_⟩
  intro d δ esc ε hd hδ hδ1 he he1 hε hε0 hε1 Ω _ A μ _ S ht hKL
  exact h d δ esc ε hd hδ hδ1 he he1 hε hε0 hε1 Ω A μ ht
    (uniform_hellinger_of_either_kl A μ S hKL)

/-- The intrinsic simultaneous regularity query rate in either KL order. -/
theorem intrinsic_full_range_either_kl_query :
    ∃ d₀ : ℕ, ∃ c C : ℝ, 512 ≤ d₀ ∧ 0 < c ∧ 19 ≤ C ∧
      ∀ (d : ℕ) (D δ esc ε : ℝ), (d₀:ℝ) ≤ D → D ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ 1 → 0 < ε → ε ≤ exp (-64)/32 → ε ≤ 1/1024 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ],
          let S := intrinsicBothScoresClass d D δ esc C
          positiveTerminatesOn A μ S →
          (positiveForwardKLOn A μ S ≤ ENNReal.ofReal (ε^2) ∨
            positiveReverseKLOn A μ S ≤ ENNReal.ofReal (ε^2)) →
          ENNReal.ofReal (c*max 1 (max (windowTerm D esc) (D*esc^2/ε^2))) ≤
            positiveCountOn A μ S := by
  obtain ⟨d₀,c,C,hd₀,hc,hC,h⟩ := intrinsic_full_range_hellinger_query
  refine ⟨d₀,c,C,hd₀,hc,hC,?_⟩
  intro d D δ esc ε hD hDd hδ hδ1 he he1 hε hε0 hε1 Ω _ A μ _ S ht hKL
  exact h d D δ esc ε hD hDd hδ hδ1 he he1 hε hε0 hε1 Ω A μ ht
    (uniform_hellinger_of_either_kl A μ S hKL)

/-- Full-range TV query rate (5.2), including arbitrarily small positive
TV tolerance. Taking Hellinger accuracy `√(2τ)` preserves exactly the
required order `D esc²/τ` and the independently verified first-query term. -/
theorem intrinsic_full_range_tv_query :
    ∃ d₀ : ℕ, ∃ c C η : ℝ, 512 ≤ d₀ ∧ 0 < c ∧ 19 ≤ C ∧ 0 < η ∧
      ∀ (d : ℕ) (D δ esc τ : ℝ), (d₀:ℝ) ≤ D → D ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ 1 → 0 < τ → τ ≤ η^2/2 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ],
          let S := intrinsicBothScoresClass d D δ esc C
          positiveTerminatesOn A μ S → positiveTVOn A μ S ≤ τ →
          ENNReal.ofReal (c*max 1 (max (windowTerm D esc) (D*esc^2/τ))) ≤
            positiveCountOn A μ S := by
  obtain ⟨d₀,c,C,hd₀,hc,hC,h⟩ := intrinsic_full_range_hellinger_query
  let η := min (exp (-64)/32) (1/1024)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  refine ⟨d₀,c/2,C,η,hd₀,by positivity,hC,hη,?_⟩
  intro d D δ esc τ hD hDd hδ hδ1 he he1 hτ hτ1 Ω _ A μ _ S ht hTV
  let ε := sqrt (2*τ)
  have hε : 0 < ε := sqrt_pos.2 (by positivity)
  have hε2 : ε^2=2*τ := sq_sqrt (by positivity)
  have hεη : ε ≤ η := (sqrt_le_left hη.le).2 (by linarith)
  have hH := uniform_hellinger_of_tv A μ S hτ.le hTV
  rw [← hε2] at hH
  have hQ := h d D δ esc ε hD hDd hδ hδ1 he he1 hε
    (hεη.trans (min_le_left _ _)) (hεη.trans (min_le_right _ _)) Ω A μ ht hH
  apply remove_rate (F := 2) (by norm_num) hc _ hQ
  calc
    D*esc^2/τ = 2*(D*esc^2/ε^2) := by rw [hε2]; ring
    _ ≤ 2*max 1 (D*esc^2/ε^2) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

/-- Equation (4.9), on the stricter two-score class and on any larger class. -/
theorem ambient_full_range_finite_budget_risk :
    ∃ d₀ : ℕ, ∃ C cRisk : ℝ, 1 ≤ d₀ ∧ 3072 ≤ C ∧ 0 < cRisk ∧
      ∀ (d : ℕ) (δ esc Q : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ 1 → 0 ≤ Q →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc)),
          revisedBothScoresClass d d δ esc C ⊆ S →
          positiveTerminatesOn A μ S → positiveCountOn A μ S ≤ ENNReal.ofReal Q →
          ENNReal.ofReal (cRisk*min 1 ((d:ℝ)*esc^2/(Q+1))) ≤ positiveForwardKLOn A μ S := by
  obtain ⟨d₀,c,C,hd₀,hc,hC,h⟩ := ambient_full_range_either_kl_query
  let η := min (exp (-64)/32) (1/1024)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  let cRisk := min (η^2) c
  have hcRisk : 0 < cRisk := lt_min (sq_pos_of_pos hη) hc
  refine ⟨d₀,C,cRisk,hd₀,hC,hcRisk,?_⟩
  intro d δ esc Q hd hδ hδ1 hesc hesc1 hQ Ω _ A μ _ S hS hTerm hCost
  let T := revisedBothScoresClass d d δ esc C
  let N : ℝ := (d:ℝ)*esc^2
  let v := cRisk*min 1 (N/(Q+1))
  change ENNReal.ofReal v ≤ _
  by_contra! hBad
  have hv : 0 < v := ENNReal.ofReal_pos.mp (bot_le.trans_lt hBad)
  let e := sqrt v
  have he : 0 < e := sqrt_pos.2 hv
  have he2 : e^2 = v := sq_sqrt hv.le
  have heη : e ≤ η := (sqrt_le_left hη.le).2
    ((mul_le_of_le_one_right hcRisk.le (min_le_left _ _)).trans (min_le_left _ _))
  have hRisk : positiveForwardKLOn A μ T ≤ ENNReal.ofReal (e^2) := by
    rw [he2]
    exact (forward_mono A μ hS).trans hBad.le
  have hcount := (h d δ esc e hd hδ hδ1 hesc hesc1 he
    (heη.trans (min_le_left _ _)) (heη.trans (min_le_right _ _)) Ω A μ
    (term_mono A μ hS hTerm) (Or.inl hRisk)).2
  have hLower : Q+1 ≤ c*(N/e^2) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sq_pos_of_pos he)).2
    rw [he2]
    dsimp [v]
    calc
      (Q+1)*(cRisk*min 1 (N/(Q+1))) ≤ (Q+1)*(cRisk*(N/(Q+1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hcRisk.le) (by linarith)
      _ = cRisk*N := by field_simp
      _ ≤ c*N := mul_le_mul_of_nonneg_right (min_le_right _ _) (by dsimp [N]; positivity)
  have hq : ENNReal.ofReal (Q+1) ≤ positiveCountOn A μ T := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hcount
    exact hLower.trans (mul_le_mul_of_nonneg_left
      ((le_max_right (windowTerm d esc) _).trans (le_max_right 1 _)) hc.le)
  exact (not_le_of_gt (show Q < Q+1 by linarith))
    (ENNReal.ofReal_le_ofReal_iff hQ |>.mp (hq.trans ((count_mono A μ hS).trans hCost)))

end
end DiffusionLower.Revision20261203
