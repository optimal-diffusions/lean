import SqrtDiffusion.Algorithm.NovemberGridLocalScoreClock

/-! Assembly of the local good-row comparison in the actual November exact history.
The local estimate takes a *finite upper bound* on that row's MSE. The theorem does
not silently assume a uniformly finite score budget over possible histories. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

/-- Safe promotion of a finite-budget local comparison: an infinite-cost row has
infinite upper bound (not zero through `toReal`). -/
theorem ofReal_row_le_of_finite_budgets {loss d c : ℝ} {energy : ℝ≥0∞}
    (hd : 0 ≤ d) (hc : 0 < c)
    (H : ∀ M : ℝ, 0 ≤ M → energy ≤ ENNReal.ofReal M → loss ≤ d+c*M) :
    ENNReal.ofReal loss ≤ ENNReal.ofReal d + ENNReal.ofReal c * energy := by
  by_cases e : energy = ∞
  · simp [e,(ENNReal.ofReal_pos.mpr hc).ne']
  · have ht := H energy.toReal ENNReal.toReal_nonneg (ENNReal.ofReal_toReal e).ge
    simpa [ENNReal.ofReal_add hd (mul_nonneg hc.le ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul hc.le,ENNReal.ofReal_toReal e] using ENNReal.ofReal_le_ofReal ht

universe u
variable {N J : ℕ} {E A : Type u} [MeasurableSpace E] [MeasurableSpace A]
variable (EX : Addr N J → Kernel E E) (IM : Addr N J → Kernel (E × A) E)
  [∀ a,IsMarkovKernel (EX a)] [∀ a,IsMarkovKernel (IM a)]

/-- Counting measure of bad *live* visits; terminal padding is never charged. -/
def badVisitFlag (i : ℕ) (G : Set (Observed N J E A i)) (p : Observed N J E A i) : ℝ≥0∞ :=
  ((fun p : Observed N J E A i => (liftedInput i p).1.1) ⁻¹' {s | s.val < N} ∩ Gᶜ).indicator
    (fun _ => 1) p

theorem measurable_badVisitFlag (i : ℕ) {G : Set (Observed N J E A i)} (hG : MeasurableSet G) :
    Measurable (badVisitFlag i G) :=
  measurable_const.indicator (((MeasurableSet.of_discrete : MeasurableSet {s : Site N | s.val < N}).preimage
    (measurable_fst.comp (measurable_fst.comp (measurable_liftedInput i)))).inter hG.compl)

theorem liveLoss_nonneg (i : ℕ) (p : Observed N J E A i) : 0 ≤ liveLoss EX IM i p := by
  classical
  dsimp only [liveLoss]
  split_ifs
  · exact squaredHellinger_nonneg _ _
  · rfl

/-- Good rows are charged their local numerical floor plus conditional score;
bad live rows pay the universal unhalved H² bound 2, inactive rows zero. -/
theorem liveLoss_le_good_bad_score (i : ℕ) (p : Observed N J E A i)
    (G : Set (Observed N J E A i)) (energy : Observed N J E A i → ℝ≥0∞)
    {d c : ℝ} (hd : 0 ≤ d) (hc : 0 < c)
    (H : (liftedInput i p).1.1.val < N → p ∈ G → ∀ M : ℝ, 0 ≤ M → energy p ≤ ENNReal.ofReal M →
      liveLoss EX IM i p ≤ d+c*M) :
    ENNReal.ofReal (liveLoss EX IM i p) ≤ ENNReal.ofReal d + 2*badVisitFlag i G p +
      ENNReal.ofReal c * G.indicator energy p := by
  classical
  by_cases ha : (liftedInput i p).1.1.val < N
  · by_cases hg : p ∈ G
    · simpa [badVisitFlag,ha,hg] using ofReal_row_le_of_finite_budgets hd hc (H ha hg)
    · have htwo : ENNReal.ofReal (liveLoss EX IM i p) ≤ 2 := by
        simpa only [liveLoss,ha,ite_true,ENNReal.ofReal_ofNat] using
          ENNReal.ofReal_le_ofReal (squaredHellinger_le_two (EX ((liftedInput i p).1.1,(liftedInput i p).2.1) (liftedInput i p).1.2)
            (IM ((liftedInput i p).1.1,(liftedInput i p).2.1) ((liftedInput i p).1.2,(liftedInput i p).2.2)))
      exact htwo.trans (by simp [badVisitFlag,ha,hg])
  · simp [liveLoss,ha]

/-- Genuine assembly over an exact history measure.  `hgood` has exactly the finite-MSE-
budget shape of the local physical comparison; no pointwise MSE cap is assumed.
The bad-visit input is an expected count, not just the probability of some failure. -/
theorem integral_liveLoss_sum_le_budgets (n : ℕ) (Q : Measure (History N J E A n)) [IsProbabilityMeasure Q]
    (G : (i : ℕ) → Set (Observed N J E A i)) (hG : ∀ i,MeasurableSet (G i))
    (energy : (i : ℕ) → Observed N J E A i → ℝ≥0∞) (hE : ∀ i, Measurable (energy i))
    {d c b B : ℝ} (hd : 0 ≤ d) (hc : 0 < c) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hgood : ∀ (i : Fin n) p, (liftedInput i p).1.1.val < N → p ∈ G i →
      ∀ M : ℝ, 0 ≤ M → energy i p ≤ ENNReal.ofReal M → liveLoss EX IM i p ≤ d+c*M)
    (hbad : (∫⁻ h, ∑ i : Fin n, badVisitFlag i (G i) (recordedAugmentation i n i.isLt h) ∂Q) ≤ ENNReal.ofReal b)
    (hscore : (∫⁻ h, ∑ i : Fin n, (G i).indicator (energy i) (recordedAugmentation i n i.isLt h) ∂Q) ≤ ENNReal.ofReal B) :
    (∫ h,∑ i : Fin n, liveLoss EX IM i (recordedAugmentation i n i.isLt h) ∂Q) ≤ n*d + 2*b + c*B := by
  classical
  let L := fun h : History N J E A n => ∑ i : Fin n,liveLoss EX IM i (recordedAugmentation i n i.isLt h)
  let Bad := fun h : History N J E A n => ∑ i : Fin n,badVisitFlag i (G i) (recordedAugmentation i n i.isLt h)
  let Score := fun h : History N J E A n => ∑ i : Fin n,(G i).indicator (energy i) (recordedAugmentation i n i.isLt h)
  have hBad : Measurable Bad := Finset.measurable_sum _ (fun i _ =>
    (measurable_badVisitFlag i (hG i)).comp (measurable_recordedAugmentation i n i.isLt))
  have hScore : Measurable Score := Finset.measurable_sum _ (fun i _ =>
    ((hE i).indicator (hG i)).comp (measurable_recordedAugmentation i n i.isLt))
  have hp (h : History N J E A n) : ENNReal.ofReal (L h) ≤ n*ENNReal.ofReal d+2*Bad h+ENNReal.ofReal c*Score h := by
    unfold L; rw [ENNReal.ofReal_sum_of_nonneg (fun (i : Fin n) _ => liveLoss_nonneg EX IM i (recordedAugmentation i n i.isLt h))]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
      liveLoss_le_good_bad_score EX IM i (recordedAugmentation i n i.isLt h) (G i) (energy i) hd hc (hgood i _))
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← Finset.mul_sum,Bad,Score] using hh
  have hr : 0 ≤ (n:ℝ)*d+2*b+c*B := by positivity
  change (∫ h,L h ∂Q) ≤ _
  by_cases hI : Integrable L Q
  · apply (ENNReal.ofReal_le_ofReal_iff hr).mp
    rw [ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun h => Finset.sum_nonneg fun i _ => liveLoss_nonneg EX IM i _)]
    calc
      _ ≤ ∫⁻ h, (n:ℝ≥0∞)*ENNReal.ofReal d+2*Bad h+ENNReal.ofReal c*Score h ∂Q := lintegral_mono hp
      _ = (n:ℝ≥0∞)*ENNReal.ofReal d+2*(∫⁻ h,Bad h ∂Q)+ENNReal.ofReal c*(∫⁻ h,Score h ∂Q) := by
        rw [lintegral_add_right (fun h => (n:ℝ≥0∞)*ENNReal.ofReal d+2*Bad h) (show Measurable (fun h => ENNReal.ofReal c*Score h) from measurable_const.mul hScore),lintegral_add_left (f := fun _ => (n:ℝ≥0∞)*ENNReal.ofReal d) measurable_const,
          lintegral_const_mul 2 hBad,lintegral_const_mul _ hScore]; simp
      _ ≤ (n:ℝ≥0∞)*ENNReal.ofReal d+2*ENNReal.ofReal b+ENNReal.ofReal c*ENNReal.ofReal B := by gcongr
      _ = _ := by rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
                         ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_mul hc.le]; simp
  · rw [integral_undef hI]; exact hr

variable {ι Ξ : Type u} [Fintype ι] [MeasurableSpace Ξ]
local notation "V" => EuclideanSpace ℝ ι

/-- Global uncapped output Hellinger assembly with the actual exact reverse rows.
`hgood` is only a local conditional comparison, and `hbad` is the outstanding
expected-count estimate for the supplied good gate. The global score budget is
*derived* from the deterministic channel MSE hypothesis. Takes the generic
measurable output map of the base finite-grid theorem, e.g. terminal scaling. -/
theorem analyticPanel_output_hellinger_le_score_bad_budget [MeasurableSpace.CountablyGenerated A]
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
    (ν : Measure V) [IsProbabilityMeasure ν] {Y : Type*} [MeasurableSpace Y]
    (out : V → Y) (hout : Measurable out) {d c Bbad : ℝ} (hd : 0 ≤ d) (hc : 0 < c) (hBbad : 0 ≤ Bbad)
    (hgood : ∀ (i : Fin n) p, (liftedInput i p).1.1.val < N → p ∈ G i → ∀ M : ℝ, 0 ≤ M →
      observedRowScore (panelTrAll prior hC hm heta b) (posteriorScoreError prior mLearn) (uniformClock a b) i p ≤ ENNReal.ofReal M →
      liveLoss (pairRows (analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N)) impl i p ≤ d+c*M)
    (hbad : (∫⁻ h,∑ i : Fin n,badVisitFlag i (G i) (recordedAugmentation i n i.isLt h)
      ∂exactLaw S R pad (pairRows (analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N))
        (initialMarginal (analyticPanelGridLaw prior hC hm heta hab N)) n) ≤ ENNReal.ofReal Bbad) :
    squaredHellinger ((exactLaw S R pad (pairRows (analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N))
        (initialMarginal (analyticPanelGridLaw prior hC hm heta hab N)) n).map (fun h => out (stateAt n h).2))
      ((implLaw S R pad impl ν n).map (fun h => out (stateAt n h).2)) ≤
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
  exact (squaredHellinger_finiteGridOutput_le S R pad K impl μ ν n out hout).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ)≤4)) _)

end SqrtDiffusion.NovemberGridPadding.SinglePath
