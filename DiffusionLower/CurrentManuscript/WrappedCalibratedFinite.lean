import DiffusionLower.CurrentManuscript.WrappedSmoothedInput
import DiffusionLower.CurrentManuscript.WrappedFiniteProtocol
import DiffusionLower.CurrentManuscript.PreprocessingPaddedPromises
import DiffusionLower.Revision20261203.PreprocessingOriginalPointwiseGuarantees
import DiffusionLower.CurrentManuscript.WrappedActualVisibility

/-! Literal finite original algorithm wrapper at unit variance. The
only inputs not provided by the actual wrapped proofs are scalar
dimension/rate certificates fixed ahead of the observed experiment. -/
open DiffusionLower.SquareRoot.ImportanceCutoff
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal BigOperators
namespace DiffusionLower.CurrentManuscript
open Revision20261203
noncomputable section
set_option maxHeartbeats 2600000
variable {r m k d N : ℕ} {I Ω Λ S : Type*}
  [Fintype I] [Nonempty I] [DecidableEq I] [∀ i : I, Nonempty {j : I // j≠i}]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

theorem current_wrapped_actual_finite_original_pointwise
    (pre : OriginalPrep (r+m) N Ω S) (freshProg : OriginalFresh (r+m) N S Λ)
    (c : I → Euc r) (n : Fin k → ℕ) (hk : 0<k) (hn : ∀ j,0<n j)
    (off : Measure Ω) [IsProbabilityMeasure off]
    (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    {ell v T eps C R L b θ a lo hi ρ B β Cen Cscore rate blind signal risk η γ Mprior : ℝ}
    {P q : ℝ≥0∞} (hl : 0<ell) (hv : 0<v) (hT : 0<T) (he : 0<eps)
    (hC : 0<C) (hR : 0≤R) (hL : 0≤L) (hb : 0<b) (hθ : 0≤θ) (hθ1 : θ≤1/2) (ha : 0≤a)
    (hLip : ∀ x y,|wrappedCloudActivation x-wrappedCloudActivation y|≤L*|x-y|)
    (hCenters : ∀ i j,‖c j-c i‖≤R) (hSep : ∀ i j,i≠j→b≤‖c i-c j‖^2)
    (hInt : lo<hi) (hlo : 1≤lo) (hB0 : 0≤B) (hρ0 : 0≤ρ) (hρ1 : ρ≤1)
    (hH : ∀ j, (1/2:ℝ≥0∞) ≤ (iidLaw
      (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (n j))
      (originalWrappedRetentionEvent ell v T θ m (n j)))
    (hE : ∀ j, MeasurableSet (originalWrappedRetentionEvent ell v T θ m (n j)))
    (hLate : θ*(1+R+L)≤eps/2)
    (hEarly : ∀ t, 1/2≤t → t≤2*T →
      let s := Real.toNNReal (wrappedBridgeVariance v t)
      let K := exp (C*m)
      (Fintype.card I:ℝ)*exp (-b/(4*(1+t)))≤1/4 ∧
      (∀ i j,j≠i→hi+1+a≤‖c j-c i‖/(4*(1+t))) ∧
      (1+2*(wrappedScalarUpper ell s)^m*(1+wrappedLogGradientUpper m ell s)≤K) ∧
      sqrt t*(exp (-a^2/2)*K*(1+L+R)+2*exp (-a^2/2)*K^2*(1+L+R))≤eps/4)
    (hVisScales : ∀ t,1/2≤t → t≤2*T →
      sqrt t*(7*ρ)≤eps/4 ∧ (L/(1+t))*exp (-B^2/(2*(π/2)^2))≤ρ ∧
      R*((Fintype.card I:ℝ)*exp (-b/(4*(1+t))))≤ρ)
    (hVisAverage : ∀ t,1/2≤t → t≤2*T → ∀ x : Euc m,
      ENNReal.ofReal (2*(B+3)/(hi-lo))+(k:ℝ≥0∞)⁻¹*∑ j,
        (retainedBookLaw (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (n j))
          (originalWrappedRetentionEvent ell v T θ m (n j))) (currentWrappedPayloadBad ell v t ρ x)≤ENNReal.ofReal rate)
    (hSignal : 0≤signal) (hRate : 0<rate) (hBlind0 : 0≤blind)
    (hγ : 0≤γ) (hGap : γ≤signal*(1-η)-risk-blind)
    (hBlindValue : 2*exp (-2*(m:ℝ))≤blind)
    (hLPeriod : 2*β+4+log (2*π)/2≤log ell)
    (hN : ∀ i, (n i:ℝ)≤exp (2*β*m))
    (hαMass : ENNReal.ofReal signal ≤ (1/2)*
      ((1-ENNReal.ofReal ((Fintype.card I:ℝ)*exp (-b/96)))-
        (Fintype.card I:ℝ≥0∞)*ENNReal.ofReal (exp (-(lo-1)^2/2)))*
      ENNReal.ofReal (1-(2/exp 1)^((m:ℝ)/2)))
    (hBudget : 2*(N:ℝ)≤η*(Fintype.card I:ℝ))
    (hExact : ∀ o s,pre.queryCount o s=(N:ℝ≥0∞))
    (hd : 1≤d) (hDim : (r:ℝ)+m+Cen≤d)
    (hMprior : 0≤Mprior)
    (hPrior : ∀ p : I → WrappedPrivateBook m n,
      (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂wrappedPrivateTruePrior c n ell v p)≤ENNReal.ofReal Mprior)
    (hMomentBudget : 2*Mprior+4*log 2*(r+m:ℕ)≤d)
    (hScore : ∀ (p : I → WrappedPrivateBook m n),
      (∀ i,1/2≤empiricalWrappedReal (wrappedPhaseCloud (p i).2.2) ell v 0) →
      ∀ t≥1,∀ x y : Euc (r+m),
      let prior := wrappedPrivateTruePrior c n ell v p
      let f := wrappedPrivateClippedField c n ell v T eps Finset.univ p
      let Lem := t⁻¹+Cscore*(r+m+Cen)/t^2
      ‖exactScore prior t x-exactScore prior t y‖≤Lem*‖x-y‖ ∧ ‖f t x-f t y‖≤Lem*‖x-y‖)
    (hCscore : 0≤Cscore)
    (HG : OriginalPaddedWitnessGuarantees (r+m) d eps (1+Cscore)
      (CurrentPaddablePromise (r+m) d eps Cscore)
      pre freshProg .clean off fresh risk P q) :
    ENNReal.ofReal (γ/(6*rate))≤q := by
  let μ := (wrappedPrivateBookLaw n ell v T θ lo hi : Measure (WrappedPrivateBook m n))
  let _ : IsProbabilityMeasure μ := wrapped_privateBook_probability n hk hl hInt hH
  have hμ : ∀ᵐ p ∂μ, wrappedPrivateBookGood n ell v T θ lo hi p :=
    wrapped_private_book_support n hl hInt hH hE
  have hLo : ∀ᵐ p ∂μ,lo≤p.2.1 := hμ.mono (fun _ h => h.1.1)
  have hBook : ∀ᵐ p ∂Measure.pi (fun _ : I => μ), ∀ i,wrappedPrivateBookGood n ell v T θ lo hi (p i) := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : I => μ) i).quasiMeasurePreserving.ae hμ
  have hAdm : ∀ᵐ p ∂Measure.pi (fun _ : I => μ), ∃ J : OriginalPaddableUnitInput (r+m) d eps,
      J∈originalPaddableUnitClass (r+m) d eps (1+Cscore) ∧
      CurrentPaddablePromise (r+m) d eps Cscore J ∧
      J.prior=smoothed (wrappedPrivateTruePrior c n ell v p) 1 ∧
      J.positiveOracle=(fun q : ProductPositiveQuery (r+m) =>
        wrappedPrivateBookOracle c n ell v T eps Finset.univ p (productOneShift q)) ∘
        positiveQueryProduct (r+m) := by
    filter_upwards [hBook] with p hp
    have hZ := wrapped_book_retained_normalizer_lower n p hθ1 hp
    have hAcc : ∀ t≥1,∀ x,sqrt t*‖wrappedPrivateClippedField c n ell v T eps Finset.univ p t x-
        exactScore (wrappedPrivateTruePrior c n ell v p) t x‖≤eps := by
      apply wrapped_retained_actual_pointwise_accuracy c n hn p hl hv hT he hC hR hL hb hθ hθ1 ha
        hLip hCenters hSep hp hLate
      intro t ht htT
      have hEarly' := hEarly t (by linarith) (by linarith)
      exact ⟨hEarly'.1,hEarly'.2.1,hEarly'.2.2.1,hEarly'.2.2.2.trans (by linarith)⟩
    obtain ⟨J,hPriorJ,hOracleJ,hClassJ,hPoint,hSharp⟩ :=
      current_wrapped_smoothed_input c n hn p hl hv he hCscore hd hDim hMprior
        (hPrior p) hMomentBudget hAcc (hScore p hZ)
    exact ⟨J,hClassJ,⟨hPoint,hSharp⟩,hPriorJ,hOracleJ⟩
  have hV (x : WrappedPhysicalQuery r m) (i : I) (_ : wrappedActualPick c x=some i)
      (ht : 1/2<x.1.1) (htT : x.1.1<2*T) :
      μ {p | wrappedPrivateCorrectionVisible c i n ell v x.1.1 eps x.2 p}≤ENNReal.ofReal rate := by
    have H := hVisScales x.1.1 ht.le htT.le
    have E := hEarly x.1.1 ht.le htT.le
    refine (current_wrapped_private_actual_visibility c i n hk hn hl hv (by linarith : 0<x.1.1)
      hθ1 hρ0 hρ1 he H.1 hL hLip hInt hB0 ha hR (hCenters i) hb
      (fun j hj => hSep j i hj) H.2.1 H.2.2 x.2 hH hE (E.2.1 i) ?_).trans
        (hVisAverage x.1.1 ht.le htT.le (physicalBlockSplit r m x.2).2)
    have hf : 0≤sqrt x.1.1*exp (-a^2/2)*(1+L+R) := by positivity
    have hBudget' := mul_le_mul_of_nonneg_left E.2.2.1 hf
    have hLateTerm : 0≤sqrt x.1.1*(2*exp (-a^2/2)*(exp (C*(m:ℝ)))^2*(1+L+R)) := by positivity
    change sqrt x.1.1*(exp (-a^2/2)*_*(1+L+R))≤eps/4
    nlinarith only [hBudget',E.2.2.2,hLateTerm]
  have hBlind (x : Euc m) : μ {p | wrappedPrivatePeriodicHit n ell (2*sqrt m) p x}≤ENNReal.ofReal blind := by
    refine (wrapped_private_blind_paper_scale n hk hl hInt hLPeriod x hN hE hH).trans ?_
    rw [← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    exact ENNReal.ofReal_le_ofReal hBlindValue
  exact current_original_wrapped_finite_lower pre freshProg c n hn hl hv hT μ off fresh
    hSignal hRate hBlind0 hγ hGap hb hSep hlo hLo hαMass hBudget hExact hV hBlind
    (CurrentPaddablePromise (r+m) d eps Cscore) hAdm HG

end
end DiffusionLower.CurrentManuscript
