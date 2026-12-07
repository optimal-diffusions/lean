import SqrtDiffusion.Algorithm.NovemberGridScoreAccounting

/-! # Exact November history score budget

The LHS uses the same full history and `recordedAugmentation` as the finite-grid
Hellinger comparison. All deterministic-time Markov and marginal facts are supplied
by the analytic reverse panel. No input interval disjointness or stopped tower. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u
variable {N J : ℕ} {E A Ξ : Type u} [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace Ξ]

/-- Conditional interval score on the retained pre-transition record, i.e., after
the selector and predictor are known but before drawing the endpoint. -/
def observedRowScore (Tr : ℝ → Kernel (ℝ × E) E) (φ : ℝ × E → ℝ≥0∞)
    (time : Site N → ℝ) (i : ℕ) (p : Observed N J E A i) : ℝ≥0∞ :=
  let q := endpointInput i p
  rowScore Tr φ (time q.1.1) (time q.1.2) q.2

theorem measurable_observedRowScore (Tr : ℝ → Kernel (ℝ × E) E) [∀ t, IsMarkovKernel (Tr t)]
    {φ : ℝ × E → ℝ≥0∞} (hφ : Measurable φ) (time : Site N → ℝ) (i : ℕ) :
    Measurable (observedRowScore (J := J) (A := A) Tr φ time i) := by
  have h : Measurable (fun q : (Site N × Site N) × E => rowScore Tr φ (time q.1.1) (time q.1.2) q.2) :=
    measurable_from_prod_countable_right fun ab => measurable_rowScore (Tr := Tr) hφ (time ab.1) (time ab.2)
  exact h.comp (measurable_endpointInput i)

omit [MeasurableSpace Ξ] in
theorem observedRowScore_observed (D : State N E × Ξ → Draw J A) (pad : Draw J A)
    (Tr : ℝ → Kernel (ℝ × E) E) (φ : ℝ × E → ℝ≥0∞) (time : Site N → ℝ)
    (v : Sample N E Ξ) (i : ℕ) :
    observedRowScore Tr φ time i (observed D pad v i) = recordedRowScore D pad Tr φ time v i := by
  unfold observedRowScore endpointInput observed
  simp only [stateAt_recorded]
  rfl

omit [MeasurableSpace Ξ] in
theorem augmentation_recorded_eq_observed (D : State N E × Ξ → Draw J A) (pad : Draw J A)
    (v : Sample N E Ξ) {i n : ℕ} (hi : i < n) :
    recordedAugmentation i n hi (recorded D pad v n) = observed D pad v i := by
  simp only [recordedAugmentation, recorded_restrict, recorded, MeasurableEquiv.symm_apply_apply, observed]

variable {ι : Type u} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

/-- The manuscript's `eq:exact-score-sum`, for any nonnegative measurable loss,
any finite truncation and any chosen subset of retained records.  The exact
reverse path, transition rows and time marginals are instantiated, not premises.
The tape hypotheses are precisely the pre-existing realization requirements. -/
theorem analyticPanel_exactLaw_gatedScore_le_channel
    (D : State N V × Ξ → Draw J A) (pad : Draw J A) (hD : Measurable D)
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T] (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (hT : FreshCuts T τ) (S : Kernel (State N V) (Level J)) (R : Kernel (State N V × Level J) A)
    [IsMarkovKernel S] [IsMarkovKernel R]
    (hrow : ∀ x : State N V, x.1.val < N → τ.map (fun w => D (x,w)) = (S ⊗ₖ R) x)
    (prior : Measure V) [IsProbabilityMeasure prior] {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N) (n : ℕ)
    (G : (i : ℕ) → Set (Observed N J V A i)) {φ : ℝ × V → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ h, ∑ i : Fin n, (G i).indicator
      (observedRowScore (panelTrAll prior hC hm heta b) φ (uniformClock a b) i)
      (recordedAugmentation i n i.isLt h)
      ∂exactLaw S R pad (pairRows (analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N))
          (initialMarginal (analyticPanelGridLaw prior hC hm heta hab N)) n) ≤
    ∫⁻ t in Ioc a b,∫⁻ z, φ (t,z) ∂Channel.outputLaw prior t := by
  let Tr := panelTrAll prior hC hm heta b
  let : ∀ s, IsMarkovKernel (Tr s) := panelTrAll_markov_supplier prior hC hm heta
  let P := analyticPanelGridLaw prior hC hm heta hab N
  let K := analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N
  let M := panelPathMarkov prior hC hm heta hab (Channel.outputLaw prior a) (id : V → V) measurable_id
  let F := fun h : History N J V A n => ∑ i : Fin n,
    observedRowScore Tr φ (uniformClock a b) i (recordedAugmentation i n i.isLt h)
  have hF : Measurable F := Finset.measurable_sum _ (fun i _ =>
    (measurable_observedRowScore Tr hφ _ i).comp (measurable_recordedAugmentation i n i.isLt))
  have hg := sum_recordedRowScore_le_time_marginals D pad hD M hφ (uniformClock (N := N) a b)
    (uniformClock_mono hab) (fun k => (uniformClock_mem hN hab k).1)
    (fun k => (uniformClock_mem hN hab k).2) T n
  calc
    _ ≤ ∫⁻ h,F h ∂exactLaw S R pad (pairRows K) (initialMarginal P) n := by
      apply lintegral_mono; intro h; apply Finset.sum_le_sum; intro i _
      by_cases hx : recordedAugmentation i n i.isLt h ∈ G i
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    _ = ∫⁻ v,∑ i ∈ Finset.range n,recordedRowScore D pad Tr φ (uniformClock a b) v i ∂P.prod T := by
      rw [← recorded_law_eq_exactLaw D pad hD P T τ hT K (analyticPanelGrid_markov prior hC hm heta hab hN)
        (analyticPanelGrid_diagonal prior hC hm heta hab hN) S R hrow n,
        lintegral_map hF (measurable_recorded D pad hD n)]
      apply lintegral_congr; intro v
      simp only [F, augmentation_recorded_eq_observed, observedRowScore_observed,
        Fin.sum_univ_eq_sum_range]
    _ ≤ ∫⁻ t in Ioc a b,∫⁻ z,φ (t,z) ∂(analyticPanelBase prior hab).map (M.Zp t) := hg
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' : t ∈ Icc a b := ⟨ht.1.le,ht.2⟩
      have hproc : M.Zp t = fun w => reverseSolutionPath prior hC hm heta hab w ⟨t,ht'⟩ :=
        funext fun w => panelProc_of_mem prior hC hm heta hab (id : V → V) ht' w
      rw [hproc, show (analyticPanelBase prior hab).map
          (fun w => reverseSolutionPath prior hC hm heta hab w ⟨t,ht'⟩) = _ from
        reverseSolutionPath_eval_law prior hC hm heta hab ⟨t,ht'⟩]

/-- Score error in the manuscript's normalized variable: the estimated scaled
posterior mean minus the actual channel posterior mean, not a predictor-query loss. -/
def posteriorScoreError (prior : Measure V) [IsProbabilityMeasure prior] (mLearn : ℝ → V → V) (p : ℝ × V) : ℝ≥0∞ :=
  ENNReal.ofReal (‖mLearn p.1 p.2 - Channel.posteriorMean prior p.1 p.2‖ ^ 2)

theorem measurable_posteriorScoreError (prior : Measure V) [IsProbabilityMeasure prior]
    {mLearn : ℝ → V → V} (hmLearn : Measurable (Function.uncurry mLearn)) :
    Measurable (posteriorScoreError prior mLearn) :=
  ((hmLearn.sub (Channel.measurable_posteriorMean prior)).norm.pow_const 2).ennreal_ofReal

/-- A uniform channel MSE bound pays the gated full-history score cost at most
once: `(b-a) εsc²`.  This is the unscaled score cost; the local comparison's
prefactor `C/η` can be multiplied onto both sides. -/
theorem analyticPanel_exactLaw_gatedScore_le_length_mul_mse
    (D : State N V × Ξ → Draw J A) (pad : Draw J A) (hD : Measurable D)
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T] (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (hT : FreshCuts T τ) (S : Kernel (State N V) (Level J)) (R : Kernel (State N V × Level J) A)
    [IsMarkovKernel S] [IsMarkovKernel R]
    (hrow : ∀ x : State N V, x.1.val < N → τ.map (fun w => D (x,w)) = (S ⊗ₖ R) x)
    (prior : Measure V) [IsProbabilityMeasure prior] {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N) (n : ℕ)
    (G : (i : ℕ) → Set (Observed N J V A i)) (mLearn : ℝ → V → V)
    (hmLearn : Measurable (Function.uncurry mLearn)) {εsc : ℝ}
    (hMSE : ∀ t ∈ Ioc a b, (∫⁻ z,posteriorScoreError prior mLearn (t,z) ∂Channel.outputLaw prior t) ≤
      ENNReal.ofReal (εsc ^ 2)) :
    (∫⁻ h, ∑ i : Fin n, (G i).indicator (observedRowScore (panelTrAll prior hC hm heta b)
      (posteriorScoreError prior mLearn) (uniformClock a b) i) (recordedAugmentation i n i.isLt h)
      ∂exactLaw S R pad (pairRows (analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N))
          (initialMarginal (analyticPanelGridLaw prior hC hm heta hab N)) n) ≤
    ENNReal.ofReal ((b-a) * εsc^2) := by
  refine (analyticPanel_exactLaw_gatedScore_le_channel D pad hD T τ hT S R hrow prior hC hm heta
    hab hN n G (measurable_posteriorScoreError prior hmLearn)).trans ?_
  calc
    _ ≤ ∫⁻ _t in Ioc a b, ENNReal.ofReal (εsc^2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hMSE t ht
    _ = _ := by simp [Real.volume_Ioc, ENNReal.ofReal_mul (sub_nonneg.mpr hab), mul_comm]

end SqrtDiffusion.NovemberGridPadding.SinglePath
