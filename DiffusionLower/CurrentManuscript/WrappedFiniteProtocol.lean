import DiffusionLower.CurrentManuscript.WrappedShiftedReceiver
import DiffusionLower.CurrentManuscript.WrappedNativeConditional

/-! The native moving-history recognition theorem implies a fresh-query lower
bound for the original algorithm, with its actual observed-data and saved-state
law. Only the quantitative input-family and calibration hypotheses remain here. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal BigOperators
namespace DiffusionLower.CurrentManuscript
open Revision20261203
noncomputable section
set_option maxHeartbeats 300000

variable {r m da k N : ℕ} {I Ω Λ S : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
  [∀ i : I, Nonempty {j : I // j≠i}]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace Ω]
  [MeasurableSpace Λ] [MeasurableSpace S]

theorem current_original_wrapped_finite_lower
    (A : OriginalPrep (r+m) N Ω S) (F : OriginalFresh (r+m) N S Λ)
    (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v T eps a lo : ℝ} (hl : 0<ell) (hv : 0<v) (hT : 0<T)
    (μ : Measure (WrappedPrivateBook m n)) [IsProbabilityMeasure μ]
    (off : Measure Ω) [IsProbabilityMeasure off] (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    {rate blind signal risk esc C η γ : ℝ} {P q : ℝ≥0∞}
    (hSignal : 0≤signal) (hρ : 0<rate) (hblind : 0≤blind)
    (hγ : 0≤γ) (hGap : γ≤signal*(1-η)-risk-blind)
    (ha : 0<a) (hSep : ∀ i j,i≠j → a≤‖c i-c j‖^2) (hlo : 1≤lo)
    (hLo : ∀ᵐ b ∂μ, lo≤b.2.1)
    (hαMass : ENNReal.ofReal signal ≤ (1/2)*
      ((1-ENNReal.ofReal ((Fintype.card I:ℝ)*exp (-a/96)))-
        (Fintype.card I:ℝ≥0∞)*ENNReal.ofReal (exp (-(lo-1)^2/2)))*
      ENNReal.ofReal (1-(2/exp 1)^((m:ℝ)/2)))
    (hBudget : 2*(N:ℝ)≤η*(Fintype.card I:ℝ))
    (hExact : ∀ o s,A.queryCount o s=(N:ℝ≥0∞))
    (hV : ∀ q i, wrappedActualPick c q=some i → 1/2<q.1.1 → q.1.1<2*T →
      μ {p | wrappedPrivateCorrectionVisible c i n ell v q.1.1 eps q.2 p}≤ENNReal.ofReal rate)
    (hB : ∀ x, μ {p | wrappedPrivatePeriodicHit n ell (2*sqrt m) p x}≤ENNReal.ofReal blind)
    (well : OriginalPaddableUnitInput (r+m) da esc → Prop)
    (hAdmit : ∀ᵐ b ∂Measure.pi (fun _ : I => μ), ∃ M : OriginalPaddableUnitInput (r+m) da esc,
      M∈originalPaddableUnitClass (r+m) da esc C ∧ well M ∧
      M.prior=smoothed (wrappedPrivateTruePrior c n ell v b) 1 ∧
      M.positiveOracle=(fun q : ProductPositiveQuery (r+m) => wrappedPrivateBookOracle c n ell v T eps Finset.univ b (productOneShift q)) ∘
        positiveQueryProduct (r+m))
    (HG : OriginalPaddedWitnessGuarantees (r+m) da esc C well A F .clean off fresh risk P q) :
    ENNReal.ofReal (γ/(6*rate))≤q := by
  let κ := fun i => wrappedPrivateActualRows (m:=m) (N:=N) c n hn hl hv (fun _ => TrainingKind.endpoint) (fun _ => 1) i
  let ν : I → Measure (WrappedActualBundle r m N n) := fun i => μ ⊗ₘ κ i
  let _ : ∀ i, IsProbabilityMeasure (ν i) := fun _ => inferInstance
  have hProject (i : I) : (ν i).map Prod.fst=μ :=
    wrapped_actual_bundle_book_marginal μ (κ i)
  obtain ⟨_hP,hQ,hTV,hAcc⟩ :=
    current_wrapped_shifted_receiver A F c n hn (T:=T) (eps:=eps) hl hv μ off fresh P q well hAdmit HG
  have hLB := current_wrapped_native_conditional_tv_lower
    (prepToProductQuery (preSmoothedPrep A)) (freshToProductQuery (preSmoothedFresh F))
    c n hn hl hv hT μ ν hProject (originalWrappedSelectorLaw I N) off fresh
    hSignal hρ hblind hγ hGap ha hSep hlo hLo hαMass hBudget hV hB
  have hExact' : ∀ o s,(prepToProductQuery (preSmoothedPrep A)).queryCount o s=(N:ℝ≥0∞) := by
    intro o s
    simpa only [prepToProductQuery,preSmoothedPrep,Algorithm.queryCount_readdress] using
      hExact ((o ∘ (positiveQueryProduct (r+m))) ∘ positiveOneShift) s
  have hBound := hLB hExact'
  let raw : WrappedNativeBookArray I m n → ProductPositiveQuery (r+m) → Euc (r+m) :=
    wrappedPrivateBookOracle c n ell v T eps Finset.univ
  let shifted : WrappedNativeBookArray I m n → ProductPositiveQuery (r+m) → Euc (r+m) :=
    fun b q => raw b (productOneShift q)
  have hOut (p : OriginalWrappedHistory I Ω r m N n × Λ) :
      productFamilyFreshOut (preSmoothedPrep A) (preSmoothedFresh F) raw
        (originalWrappedHistoryObserve p.1,p.2)=
      productFamilyFreshOut A F shifted (originalWrappedHistoryObserve p.1,p.2) :=
    (preSmoothed_product_cost_out A F raw _).2
  have hCost (p : OriginalWrappedHistory I Ω r m N n × Λ) :
      productFamilyFreshCost (preSmoothedPrep A) (preSmoothedFresh F) raw
        (originalWrappedHistoryObserve p.1,p.2)=
      productFamilyFreshCost A F shifted (originalWrappedHistoryObserve p.1,p.2) :=
    (preSmoothed_product_cost_out A F raw _).1
  simp only [productFamilyFreshOut,productFamilyFreshArgs,prepToProductQuery,freshToProductQuery] at hOut
  simp only [productFamilyFreshCost,productFamilyFreshArgs,prepToProductQuery,freshToProductQuery] at hCost
  dsimp only at hBound
  simp only [prepToProductQuery,freshToProductQuery,Function.comp_def] at hBound
  simp only [raw,shifted,originalWrappedHistoryObserve,Function.comp_def] at hOut hCost
  have hOut' (p : OriginalWrappedHistory I Ω r m N n) (l : Λ) := hOut (p,l)
  dsimp only at hOut'
  simp_rw [hOut'] at hBound
  simp_rw [hCost] at hBound
  exact (hBound hTV hAcc).trans hQ

end
end DiffusionLower.CurrentManuscript
