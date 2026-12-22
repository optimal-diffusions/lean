import DiffusionLower.CurrentManuscript.SmoothingMoment
import DiffusionLower.CurrentManuscript.SmoothingPointwiseShift
import DiffusionLower.CurrentManuscript.PreSmoothingProduct
import DiffusionLower.Revision20261203.PreprocessingWrappedOriginalBookInput

/-! The actual variance-one smoothed wrapped family has all-positive pointwise and paired promises. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal ContDiff
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 2200000

theorem current_wrapped_smoothed_input {r m k d : ℕ} {I : Type*}
    [Fintype I] [Nonempty I] [DecidableEq I] [∀i:I,Nonempty {j:I // j≠i}]
    (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀j,0<n j) (p : I → WrappedPrivateBook m n)
    {ell v T esc R K M : ℝ} (hl : 0<ell) (hv : 0<v) (he : 0<esc) (hK : 0≤K)
    (hd : 1≤d) (hDim : (r:ℝ)+m+R≤d) (hM : 0≤M)
    (hMoment : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂wrappedPrivateTruePrior c n ell v p)≤ENNReal.ofReal M)
    (hBudget : 2*M+4*log 2*(r+m:ℕ)≤d)
    (hAcc : ∀t,1≤t → ∀x,sqrt t*‖wrappedPrivateClippedField c n ell v T esc Finset.univ p t x-
      exactScore (wrappedPrivateTruePrior c n ell v p) t x‖≤esc)
    (hLip : ∀t,1≤t → ∀x y,
      ‖exactScore (wrappedPrivateTruePrior c n ell v p) t x-exactScore (wrappedPrivateTruePrior c n ell v p) t y‖≤
        (t⁻¹+K*(r+m+R)/t^2)*‖x-y‖ ∧
      ‖wrappedPrivateClippedField c n ell v T esc Finset.univ p t x-
        wrappedPrivateClippedField c n ell v T esc Finset.univ p t y‖≤(t⁻¹+K*(r+m+R)/t^2)*‖x-y‖) :
    ∃ J : OriginalPaddableUnitInput (r+m) d esc,
      J.prior=smoothed (wrappedPrivateTruePrior c n ell v p) 1 ∧
      J.positiveOracle=(fun q : ProductPositiveQuery (r+m) => wrappedPrivateBookOracle c n ell v T esc Finset.univ p (productOneShift q)) ∘ positiveQueryProduct (r+m) ∧
      J∈originalPaddableUnitClass (r+m) d esc (1+K) ∧
      (∀t,0<t → ∀x,sqrt t*‖J.field t x-exactScore J.prior t x‖≤esc) ∧
      ∀t,0<t → ∀x y,
        ‖exactScore J.prior t x-exactScore J.prior t y‖≤(t⁻¹+K*d/t^2)*‖x-y‖ ∧
        ‖J.field t x-J.field t y‖≤(t⁻¹+K*d/t^2)*‖x-y‖ := by
  let P := wrappedPrivateTruePrior c n ell v p
  let F := wrappedPrivateClippedField c n ell v T esc Finset.univ p
  let oracle := wrappedPrivateBookOracle c n ell v T esc Finset.univ p
  let f := productPositiveField oracle
  let _ : IsProbabilityMeasure P := wrapped_private_true_prior_probability c n hn hl hv p
  let _ : IsProbabilityMeasure (smoothed P 1) := isProbabilityMeasure_smoothed _ _
  have hEq {t : ℝ} (ht : 0<t) (x : Euc (r+m)) : f t x=F t x := by
    let q : PositiveQuery (r+m) := ⟨(t,x),ht⟩
    exact Field.ofPositive_apply (oracle ∘ positiveQueryProduct (r+m)) q
  have hBorel : Measurable oracle := by
    let g : WrappedPhysicalQuery r m → (I → WrappedPrivateBook m n) × WrappedPhysicalQuery r m :=
      fun q => (p,q)
    have hg : Measurable g := measurable_prodMk_left
    let a : (I → WrappedPrivateBook m n) × WrappedPhysicalQuery r m → Euc (r+m) :=
      fun q => wrappedPrivateBookOracle c n ell v T esc Finset.univ q.1 q.2
    have ha : Measurable a := wrappedPrivateBookOracle_borel c n hn hl hv T esc Finset.univ
    change Measurable (a ∘ g)
    exact ha.comp hg
  have hMeas : Measurable f.onQueries := productPositiveField_measurable hBorel
  have hPoint : ∀t,1≤t → ∀x,sqrt t*‖f t x-exactScore P t x‖≤esc := by
    intro t ht x
    rw [hEq (zero_lt_one.trans_le ht)]
    exact hAcc t ht x
  have hPoint' := oneShiftField_pointwise P f hPoint
  have hMoment' : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂smoothed P 1)≤(d:ℝ≥0∞) :=
    (smoothed_one_moment_bound P hM hMoment).trans ((ENNReal.ofReal_le_ofReal hBudget).trans_eq (ENNReal.ofReal_natCast d))
  let J := OriginalPaddableUnitInput.ofPointwise (smoothed P 1) (oneShiftField f) hMoment'
    (oneShiftField_measurable f hMeas) he.le (fun t ht => hPoint' t (zero_lt_one.trans_le ht))
  have hSmooth : IsSmoothField (r+m) f := by
    apply (wrapped_actual_private_clipped_joint_smooth c n hn hl hv T esc Finset.univ p).congr
    intro q hq
    exact hEq hq q.2
  have hSmooth' : IsSmoothField (r+m) J.field := oneShiftField_smooth f hSmooth
  have hAllLip : ∀t,0<t → ∀x y,
      ‖exactScore J.prior t x-exactScore J.prior t y‖≤(t⁻¹+K*d/t^2)*‖x-y‖ ∧
      ‖J.field t x-J.field t y‖≤(t⁻¹+K*d/t^2)*‖x-y‖ := by
    intro t ht x y
    have ht1 : 1≤1+t := by linarith
    have hL := hLip (1+t) ht1 x y
    have hC : (1+t)⁻¹+K*(r+m+R)/(1+t)^2≤t⁻¹+K*d/t^2 := by
      have h1 : (1+t)⁻¹≤t⁻¹ := (inv_le_inv₀ (by linarith : 0<1+t) ht).mpr (by linarith)
      have h2 : K*(r+m+R)/(1+t)^2≤K*d/(1+t)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDim hK) (sq_nonneg _)
      have h3 : K*d/(1+t)^2≤K*d/t^2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht) (by nlinarith)
      exact add_le_add h1 (h2.trans h3)
    have hBound := mul_le_mul_of_nonneg_right hC (norm_nonneg (x-y))
    constructor
    · change ‖exactScore (smoothed P 1) t x-exactScore (smoothed P 1) t y‖≤_
      rw [exactScore_smoothed P zero_le_one ht]
      exact hL.1.trans hBound
    · change ‖f (1+t) x-f (1+t) y‖≤_
      rw [hEq (by linarith : 0<1+t),hEq (by linarith : 0<1+t)]
      exact hL.2.trans hBound
  refine ⟨J,rfl,?_,⟨hSmooth',?_,?_⟩,hPoint',hAllLip⟩
  · funext q
    exact Field.ofPositive_apply (oracle ∘ positiveQueryProduct (r+m)) (positiveOneShift q)
  · intro t ht x y
    have hh := (hAllLip t (zero_lt_one.trans_le ht) x y).2
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hdR : (1:ℝ)≤d := by exact_mod_cast hd
    have hInv : t⁻¹≤1 := inv_le_one_of_one_le₀ ht
    have hSq : (1:ℝ)≤t^2 := one_le_pow₀ ht
    have hD := div_le_self (show 0≤K*d by positivity) hSq
    nlinarith
  · intro t ht x y
    have hh := (hAllLip t (zero_lt_one.trans_le ht) x y).1
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hdR : (1:ℝ)≤d := by exact_mod_cast hd
    have hInv : t⁻¹≤1 := inv_le_one_of_one_le₀ ht
    have hSq : (1:ℝ)≤t^2 := one_le_pow₀ ht
    have hD := div_le_self (show 0≤K*d by positivity) hSq
    nlinarith

end DiffusionLower.CurrentManuscript
