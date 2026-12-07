import SqrtDiffusion.Algorithm.NovemberGridScoreHellinger

/-! Full-history (not merely terminal marginal) estimate, allowing future
postprocessing such as the smaller cap. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding
universe u
variable {N J : ℕ} {Z Ω : Type u} [MeasurableSpace Z] [MeasurableSpace Ω]
variable [MeasurableSpace.CountablyGenerated Z] [MeasurableSpace.CountablyGenerated Ω]
variable (selector : Kernel (State N Z) (Level J))
    (predictor : Kernel (State N Z × Level J) Ω) (dummy : Draw J Ω)
    [IsMarkovKernel selector] [IsMarkovKernel predictor]
    (E : Addr N J → Kernel Z Z) (D : Addr N J → Kernel (Z × Ω) Z)
    [∀ a, IsMarkovKernel (E a)] [∀ a, IsMarkovKernel (D a)]

theorem squaredHellinger_finiteGridHistory_le (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) : squaredHellinger (exactLaw selector predictor dummy E μ n) (implLaw selector predictor dummy D ν n) ≤
    4*squaredHellinger μ ν + 4*∫ h, ∑ i : Fin n,liveLoss E D i (recordedAugmentation i n i.isLt h)
      ∂exactLaw selector predictor dummy E μ n := by
  have h := squaredHellinger_sharedRecordingLaw_map_le_active
    (μ.map (startTag (N := N))) (ν.map (startTag (N := N)))
    (liftedRecording selector predictor dummy) (exactComplete (Ω := Ω) E) (implComplete D) n
    id measurable_id active
    (liftedCompletion_inactive (exactLookup E) (implementedLookup D))
  have heq (i : ℕ) (p : History N J Z Ω i × Draw J Ω) :
      (if active i p then sharedRecordingLocalLoss
          (exactComplete (Ω := Ω) E) (implComplete D) i p else 0) = liveLoss E D i p := by
    by_cases hp : (liftedInput i p).1.1.val < N
    · simpa [active, hp, liveLoss, sharedRecordingLocalLoss, exactComplete,
        implComplete, liftedCompletion, Kernel.comap_apply] using
          squaredHellinger_paddedCompletion_active (exactLookup E)
            (implementedLookup D) (liftedInput i p) hp
    · simp [active, liveLoss, hp]
  have hemb : MeasurableEmbedding (startTag (N := N) (Z := Z)) :=
    measurableEmbedding_prodMk_left (⟨0,Nat.zero_lt_succ N⟩ : Site N)
  rw [squaredHellinger_map μ ν hemb] at h
  simp only [heq] at h
  simpa only [Measure.map_id,exactLaw,implLaw] using h

end SqrtDiffusion.NovemberGridPadding
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
universe v
variable {N J : ℕ} {ι Ξ A : Type v} [Fintype ι] [MeasurableSpace A] [MeasurableSpace Ξ]
local notation "V" => EuclideanSpace ℝ ι

theorem analyticPanel_history_hellinger_le_score_bad_budget [MeasurableSpace.CountablyGenerated A]
    (D : State N V × Ξ → Draw J A) (pad : Draw J A) (hD : Measurable D)
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T] (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (hT : FreshCuts T τ) (S : Kernel (State N V) (Level J)) (R : Kernel (State N V × Level J) A)
    [IsMarkovKernel S] [IsMarkovKernel R]
    (hrow : ∀ x : State N V, x.1.val < N → τ.map (fun w => D (x,w)) = (S ⊗ₖ R) x)
    (prior : Measure V) [IsProbabilityMeasure prior] {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N) (n : ℕ)
    (G : (i : ℕ) → Set (Observed N J V A i)) (hG : ∀ i,MeasurableSet (G i))
    (mLearn : ℝ → V → V) (hmLearn : Measurable (Function.uncurry mLearn)) {εsc : ℝ}
    (hMSE : ∀ t ∈ Ioc a b, (∫⁻ z,posteriorScoreError prior mLearn (t,z) ∂Channel.outputLaw prior t) ≤
      ENNReal.ofReal (εsc^2))
    (impl : Addr N J → Kernel (V × A) V) [∀ a,IsMarkovKernel (impl a)]
    (ν : Measure V) [IsProbabilityMeasure ν] {d c Bbad : ℝ} (hd : 0 ≤ d) (hc : 0 < c) (hBbad : 0 ≤ Bbad)
    (hgood : ∀ (i : Fin n) p, (liftedInput i p).1.1.val < N → p ∈ G i → ∀ M : ℝ, 0 ≤ M →
      observedRowScore (panelTrAll prior hC hm heta b) (posteriorScoreError prior mLearn) (uniformClock a b) i p ≤ ENNReal.ofReal M →
      liveLoss (pairRows (analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N)) impl i p ≤ d+c*M)
    (hbad : (∫⁻ h,∑ i : Fin n,badVisitFlag i (G i) (recordedAugmentation i n i.isLt h)
      ∂exactLaw S R pad (pairRows (analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N))
        (initialMarginal (analyticPanelGridLaw prior hC hm heta hab N)) n) ≤ ENNReal.ofReal Bbad) :
    squaredHellinger (exactLaw S R pad (pairRows (analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N))
        (initialMarginal (analyticPanelGridLaw prior hC hm heta hab N)) n) (implLaw S R pad impl ν n) ≤
    4 * squaredHellinger (initialMarginal (analyticPanelGridLaw prior hC hm heta hab N)) ν +
      4 * (n*d+2*Bbad+c*((b-a)*εsc^2)) := by
  let K := pairRows (J := J) (analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N)
  let μ := initialMarginal (analyticPanelGridLaw prior hC hm heta hab N)
  let Tr := panelTrAll prior hC hm heta b
  let : ∀ t, IsMarkovKernel (Tr t) := panelTrAll_markov_supplier prior hC hm heta
  let E := observedRowScore (N := N) (J := J) (A := A) Tr (posteriorScoreError prior mLearn) (uniformClock a b)
  have hs := analyticPanel_exactLaw_gatedScore_le_length_mul_mse D pad hD T τ hT S R hrow prior hC hm heta
    hab hN n G mLearn hmLearn hMSE
  have hcost := integral_liveLoss_sum_le_budgets K impl n (exactLaw S R pad K μ n) G hG E
    (fun i => measurable_observedRowScore Tr (measurable_posteriorScoreError prior hmLearn) _ i)
    hd hc hBbad (mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg _)) hgood hbad hs
  exact (squaredHellinger_finiteGridHistory_le S R pad K impl μ ν n).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ)≤4)) _)


end SqrtDiffusion.NovemberGridPadding.SinglePath
