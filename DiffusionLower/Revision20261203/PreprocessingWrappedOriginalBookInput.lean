import DiffusionLower.Revision20261203.PreprocessingWrappedBookAccuracy
import DiffusionLower.Revision20261203.PreprocessingWrappedBookRegularity
import DiffusionLower.Revision20261203.PreprocessingProductPositiveQuery
import DiffusionLower.Revision20261203.PreprocessingOriginalPaddingPointwise

/-! From actual full wrapped field properties to the original positive
query and pointwise-accurate active-coordinate input interface. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal ContDiff BigOperators
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2100000
variable {r m k d : ℕ} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
variable [∀ i : I, Nonempty {j : I // j≠i}]

theorem wrapped_book_into_original_pointwise_input
    (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    (p : I → WrappedPrivateBook m n)
    {ell v T eps R K : ℝ} (hl : 0<ell) (hv : 0<v) (he : 0<eps) (hK : 0≤K)
    (hd : 1≤d) (hDim : (r:ℝ)+m+R≤d)
    (hMoment : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂wrappedPrivateTruePrior c n ell v p)≤(d:ℝ≥0∞))
    (hAcc : ∀ t≥1, ∀ x,
      sqrt t*‖wrappedPrivateClippedField c n ell v T eps Finset.univ p t x-
        exactScore (wrappedPrivateTruePrior c n ell v p) t x‖≤eps)
    (hLip : ∀ t≥1, ∀ x y,
      let prior := wrappedPrivateTruePrior c n ell v p
      let f := wrappedPrivateClippedField c n ell v T eps Finset.univ p
      let L := t⁻¹+K*(r+m+R)/t^2
      ‖exactScore prior t x-exactScore prior t y‖≤L*‖x-y‖ ∧ ‖f t x-f t y‖≤L*‖x-y‖) :
    ∃ M : OriginalPaddableUnitInput (r+m) d eps,
      M∈originalPaddableUnitClass (r+m) d eps (1+K) ∧
      (∀ t≥1, ∀ x, sqrt t*‖M.field t x-exactScore M.prior t x‖≤eps) ∧
      M.prior=wrappedPrivateTruePrior c n ell v p ∧
      M.positiveOracle=(wrappedPrivateBookOracle c n ell v T eps Finset.univ p) ∘
        positiveQueryProduct (r+m) := by
  let P := wrappedPrivateTruePrior c n ell v p
  let oracle := wrappedPrivateBookOracle c n ell v T eps Finset.univ p
  let F := wrappedPrivateClippedField c n ell v T eps Finset.univ p
  let f := productPositiveField oracle
  let _ : IsProbabilityMeasure P := wrapped_private_true_prior_probability c n hn hl hv p
  have hEq {t : ℝ} (ht : 0<t) (x : Euc (r+m)) : f t x=F t x := by
    let q : PositiveQuery (r+m) := ⟨(t,x),ht⟩
    exact Field.ofPositive_apply (oracle ∘ positiveQueryProduct (r+m)) q
  have hBorel : Measurable oracle := by
    let g : WrappedPhysicalQuery r m → (I → WrappedPrivateBook m n) × WrappedPhysicalQuery r m :=
      fun q => (p,q)
    have hg : Measurable g := measurable_prodMk_left
    let a : (I → WrappedPrivateBook m n) × WrappedPhysicalQuery r m → Euc (r+m) :=
      fun q => wrappedPrivateBookOracle c n ell v T eps Finset.univ q.1 q.2
    have ha : Measurable a := wrappedPrivateBookOracle_borel c n hn hl hv T eps Finset.univ
    change Measurable (a ∘ g)
    exact ha.comp hg
  have hMeas : Measurable f.onQueries := productPositiveField_measurable hBorel
  have hPoint : ∀ t≥1, ∀ x, sqrt t*‖f t x-exactScore P t x‖≤eps := by
    intro t ht x
    rw [hEq (zero_lt_one.trans_le ht)]
    exact hAcc t ht x
  let M := OriginalPaddableUnitInput.ofPointwise P f hMoment hMeas he.le hPoint
  refine ⟨M, ⟨?_,?_,?_⟩, hPoint, rfl, productPositiveField_positiveOracle oracle⟩
  · change ContDiffOn ℝ ∞ (fun q : ℝ × Euc (r+m) => f q.1 q.2) (positiveTime (r+m))
    apply (wrapped_actual_private_clipped_joint_smooth c n hn hl hv T eps Finset.univ p).congr
    intro q hq
    exact hEq hq q.2
  · intro t ht x y
    change ‖f t x-f t y‖≤_
    rw [hEq (zero_lt_one.trans_le ht),hEq (zero_lt_one.trans_le ht)]
    refine (hLip t ht x y).2.trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have he1 : t⁻¹≤1 := inv_le_one_of_one_le₀ ht
    have ht2 : (1:ℝ)≤t^2 := one_le_pow₀ ht
    have hd' : (1:ℝ)≤d := by exact_mod_cast hd
    calc
      _ ≤ 1+K*d/t^2 := add_le_add he1
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDim hK) (sq_nonneg _))
      _ ≤ 1+K*d := add_le_add_right (div_le_self (by positivity) ht2) 1
      _ ≤ _ := by nlinarith only [hd']
  · intro t ht x y
    change ‖exactScore P t x-exactScore P t y‖≤_
    refine (hLip t ht x y).1.trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have he1 : t⁻¹≤1 := inv_le_one_of_one_le₀ ht
    have ht2 : (1:ℝ)≤t^2 := one_le_pow₀ ht
    have hd' : (1:ℝ)≤d := by exact_mod_cast hd
    calc
      _ ≤ 1+K*d/t^2 := add_le_add he1
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDim hK) (sq_nonneg _))
      _ ≤ 1+K*d := add_le_add_right (div_le_self (by positivity) ht2) 1
      _ ≤ _ := by nlinarith only [hd']

end
end DiffusionLower.Revision20261203
