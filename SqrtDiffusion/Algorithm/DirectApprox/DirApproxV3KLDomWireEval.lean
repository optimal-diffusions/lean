import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireBase

/-!
# Wiring the domination of the query law into the v3 KL assembly: the evaluations of the program as pairs (history, own draw)

`docs/implementation/T5-v3-dom-wire.md`, Sections 1-2.  For every evaluation `e` of `DirApproxV3KLEval P` other than the cache:

* `dirKLEvalNominal`, `dirKLEvalAnchor`, `dirKLEvalOwn`: the computed nominal point `x̂_e`, its anchor `β_e` and the own Gaussian `g_e` of the
  evaluation, with `dirKLAsmEvalQuery e q = estimateQuery a x̂_e β_e g_e` (`dirKLAsmEvalQuery_eq`);
* `dirKLEvalNominal_dep`, `dirKLEvalAnchor_dep`: `x̂_e` and `β_e` read only the starting point and the draws of the slots before `e.1`;
* `dirKLPair`: the pair `(starting point and earlier draws, own draw)` maps `μ ⊗ seedLaw` measure-preservingly onto `(μ ⊗ pastLaw) ⊗ γ`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Probe

variable {ι : Type u} [Fintype ι]

/-- The own Gaussian of the antithetic probe `i < 2 J_cov`: `G_i` for `i < J_cov` and `-G_{i - J_cov}` otherwise. -/
def dirKLProbeOwn {Jc : ℕ} (i : Fin (2 * Jc)) (G : Fin Jc → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if h : i.val < Jc then G ⟨i.val, h⟩ else -G ⟨i.val - Jc, by omega⟩

theorem dirKLProbeQuery_eq {Jc : ℕ} (a : ℝ) (x anchor : EuclideanSpace ℝ ι) (G : Fin Jc → EuclideanSpace ℝ ι)
    (i : Fin (2 * Jc)) : dirKLProbeQuery a x anchor G i = Oracle.estimateQuery a x anchor (dirKLProbeOwn i G) := rfl

end Probe

section Defs

variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

/-- **The own Gaussian of the evaluation `e`** (the slot's draw for a node or validation estimate; one of the antithetic probes; `0` for the cache,
which has none). -/
def dirKLEvalOwn : (e : DirApproxV3KLEval P) → DirApproxV3KLFiber P ι e.1 → EuclideanSpace ℝ ι
  | ⟨.cache, _⟩, _ => 0
  | ⟨.startCov, i⟩, G => dirKLProbeOwn i G
  | ⟨.eulerCov _, i⟩, G => dirKLProbeOwn i G
  | ⟨.node _ _ _, _⟩, g => g
  | ⟨.auxCov _ _, i⟩, G => dirKLProbeOwn i G
  | ⟨.validation _ _, _⟩, g => g

/-- **The computed nominal point of the evaluation `e`** (the starting point for the starting probes and the cache). -/
def dirKLEvalNominal : DirApproxV3KLEval P → Ω → EuclideanSpace ℝ ι
  | ⟨.cache, _⟩, q => q.1
  | ⟨.startCov, _⟩, q => q.1
  | ⟨.eulerCov l, _⟩, q => dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ
  | ⟨.node kk i j, _⟩, q => dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j
  | ⟨.auxCov kk p, _⟩, q => dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p
  | ⟨.validation i j, _⟩, q => dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j

/-- **The anchor of the evaluation `e`** (the rescaled cache; `0` for the cache evaluation, which has no anchor). -/
def dirKLEvalAnchor : DirApproxV3KLEval P → Ω → EuclideanSpace ℝ ι
  | ⟨.cache, _⟩, _ => 0
  | ⟨.startCov, _⟩, q => dirApproxV3Cache score s q.1
  | ⟨.eulerCov l, _⟩, q => dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ
  | ⟨.node _ i j, _⟩, q => dirKLNodeAnchor P hJ s h score q.1 i j
  | ⟨.auxCov _ _, _⟩, q => dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1)
  | ⟨.validation i j, _⟩, q => dirKLValAnchor P hNv s h score q.1 i j

/-- **The query point of a non-cache evaluation is `estimateQuery a x̂_e β_e g_e`.** -/
theorem dirKLAsmEvalQuery_eq (e : DirApproxV3KLEval P) (he : e.1 ≠ .cache) (q : Ω) :
    dirKLAsmEvalQuery P hJ hNv s h score e q =
      Oracle.estimateQuery P.a (dirKLEvalNominal P hJ hNv s h score e q) (dirKLEvalAnchor P hJ hNv s h score e q)
        (dirKLEvalOwn P e (q.2 e.1)) := by
  obtain ⟨σ, i⟩ := e
  cases σ with
  | cache => exact absurd rfl he
  | startCov => rfl
  | eulerCov l => rfl
  | node kk i' j => rfl
  | auxCov kk p => rfl
  | validation i' j => rfl

end Defs

section Dependence

variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

/-- A function of the history reads only the starting point and the draws of the slots before `σ`. -/
def DirKLDepBefore {β : Type*} (σ : DirApproxV3KLSlot P) (F : Ω → β) : Prop :=
  ∀ (x : EuclideanSpace ℝ ι) (f f' : DirApproxV3KLFlat P ι), (∀ u, u < σ → f u = f' u) → F (x, f) = F (x, f')

/-- The rounds `j < m` of the actual seeds read only the node slots of the rounds `j < m`. -/
theorem dirKL_toV3_rounds_congr (f f' : DirApproxV3KLFlat P ι) (m : ℕ)
    (hm : ∀ (j : Fin P.K), j.val < m → ∀ i i' : Fin P.J, f (.node j i i') = f' (.node j i i')) :
    ∀ j, j < m → (dirApproxV3KLToSeeds f).toV3.rounds j = (dirApproxV3KLToSeeds f').toV3.rounds j := by
  intro j hj
  funext i i'
  by_cases hk : j < P.K
  · simp [dirApproxV3KLToSeeds, DirApproxV3KLSeeds.toV3, hk, hm ⟨j, hk⟩ hj i i']
  · simp [dirApproxV3KLToSeeds, DirApproxV3KLSeeds.toV3, hk]

theorem dirKLEvalNominal_dep (e : DirApproxV3KLEval P) :
    DirKLDepBefore P e.1 (dirKLEvalNominal P hJ hNv s h score e) := by
  obtain ⟨σ, i⟩ := e
  intro x f f' hff
  cases σ with
  | cache => rfl
  | startCov => rfl
  | eulerCov l => rfl
  | node kk i' j =>
    have hr := dirKL_toV3_rounds_congr P f f' kk.val (fun j' hj' a b =>
      hff _ (dirKLGood_node_lt_node (show j' < kk from hj') a b i' j))
    simp only [dirKLEvalNominal, dirKLNodeNominal]
    rw [dirApproxV3VStoredBefore_congr P hJ s h score x _ _ kk.val hr]
  | auxCov kk p =>
    have hr := dirKL_toV3_rounds_congr P f f' (kk.val + 1) (fun j' hj' a b => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
      · exact hff _ (dirKLGood_node_lt_aux_of_lt (show j' < kk from hlt) a b p)
      · have : j' = kk := Fin.ext heq
        subst this
        exact hff _ (dirKLGood_node_lt_aux j' a b p))
    simp only [dirKLEvalNominal, dirApproxV3VAuxPoint]
    rw [dirApproxV3VRoundData_congr P hJ s h score x _ _ kk.val (fun j hj => hr j (by omega))]
  | validation i' j =>
    have hr := dirKL_toV3_rounds_congr P f f' P.K (fun j' hj' a b =>
      hff _ (dirKLGood_node_lt_validation j' a b i' j))
    simp only [dirKLEvalNominal, dirKLValNominal]
    rw [dirApproxV3VStoredBefore_congr P hJ s h score x _ _ P.K hr]

theorem dirKLEvalAnchor_dep (e : DirApproxV3KLEval P) :
    DirKLDepBefore P e.1 (dirKLEvalAnchor P hJ hNv s h score e) := by
  obtain ⟨σ, i⟩ := e
  intro x f f' hff
  cases σ <;> rfl

end Dependence

section Pair

variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι
local notation "E" => EuclideanSpace ℝ ι

/-- The own probe draw is a standard Gaussian under the law of the probe array. -/
theorem dirKLProbeOwn_mp (Jc : ℕ) (i : Fin (2 * Jc)) :
    MeasurePreserving (dirKLProbeOwn (ι := ι) i) (dirApproxV3KLGaussProbes ι Jc) (stdGaussian E) := by
  unfold dirApproxV3KLGaussProbes
  by_cases hi : i.val < Jc
  · have : dirKLProbeOwn (ι := ι) i = Function.eval (⟨i.val, hi⟩ : Fin Jc) := by
      funext G
      simp [dirKLProbeOwn, hi]
    rw [this]
    exact measurePreserving_eval (fun _ : Fin Jc => stdGaussian E) ⟨i.val, hi⟩
  · have : dirKLProbeOwn (ι := ι) i =
        (fun g : E => -g) ∘ Function.eval (⟨i.val - Jc, by omega⟩ : Fin Jc) := by
      funext G
      simp [dirKLProbeOwn, hi]
    rw [this]
    exact (Tests.stdGaussian_measurePreserving_neg (ι := ι)).comp
      (measurePreserving_eval (fun _ : Fin Jc => stdGaussian E) ⟨i.val - Jc, by omega⟩)

/-- The own draw of a non-cache evaluation is a standard Gaussian under the law of its slot. -/
theorem dirKLEvalOwn_mp (e : DirApproxV3KLEval P) (he : e.1 ≠ .cache) :
    MeasurePreserving (dirKLEvalOwn P e) (dirApproxV3KLLaw P ι e.1) (stdGaussian E) := by
  obtain ⟨σ, i⟩ := e
  cases σ with
  | cache => exact absurd rfl he
  | startCov => exact dirKLProbeOwn_mp (P.Jcov) i
  | eulerCov l => exact dirKLProbeOwn_mp (P.Jcov) i
  | node kk i' j => exact MeasurePreserving.id _
  | auxCov kk p => exact dirKLProbeOwn_mp (P.Jcov) i
  | validation i' j => exact MeasurePreserving.id _

/-- **The pair (starting point and earlier draws, own draw)** of the evaluation `e`. -/
def dirKLPair (e : DirApproxV3KLEval P) (q : Ω) :
    (E × ApproxAsmPast (DirApproxV3KLFiber P ι) e.1) × E :=
  (approxAsmHist e.1 q, dirKLEvalOwn P e (q.2 e.1))

theorem measurable_dirKLPair (e : DirApproxV3KLEval P) (he : e.1 ≠ .cache) : Measurable (dirKLPair (ι := ι) P e) :=
  ((approxAsm_measurable_hist e.1).prodMk
    ((dirKLEvalOwn_mp P e he).measurable.comp ((measurable_pi_apply e.1).comp measurable_snd)))

/-- **The own draw is a fresh Gaussian independent of the starting point and the earlier draws**: `dirKLPair` maps `μ ⊗ seedLaw` onto
`(μ ⊗ pastLaw) ⊗ γ`. -/
theorem dirKLPair_mp (μ : Measure E) [IsFiniteMeasure μ] (e : DirApproxV3KLEval P) (he : e.1 ≠ .cache) :
    MeasurePreserving (dirKLPair P e) (μ.prod (dirApproxV3KLSeedLaw P ι))
      ((μ.prod (approxAsmPastLaw (dirApproxV3KLLaw P ι) e.1)).prod (stdGaussian E)) := by
  have h1 := dirApproxV3KLSlot_measurePreserving_histFresh P ι μ e.1
  have h2 : MeasurePreserving (Prod.map (id : E × ApproxAsmPast (DirApproxV3KLFiber P ι) e.1 → _) (dirKLEvalOwn P e))
      ((μ.prod (approxAsmPastLaw (dirApproxV3KLLaw P ι) e.1)).prod (dirApproxV3KLLaw P ι e.1))
      ((μ.prod (approxAsmPastLaw (dirApproxV3KLLaw P ι) e.1)).prod (stdGaussian E)) :=
    (MeasurePreserving.id _).prod (dirKLEvalOwn_mp P e he)
  exact h2.comp h1

end Pair

section Hist

variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι
local notation "E" => EuclideanSpace ℝ ι

/-- A default flat seed (all zero), used to complete the earlier draws. -/
def dirKLFlatZero : DirApproxV3KLFlat P ι :=
  dirApproxV3KLOfSeeds ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ => 0⟩

/-- **A function reading only the earlier draws, as a function of the history `(z, earlier draws)`.** -/
def dirKLHistFn {β : Type*} (σ : DirApproxV3KLSlot P) (F : Ω → β) :
    E × ApproxAsmPast (DirApproxV3KLFiber P ι) σ → β :=
  fun x => F (x.1, approxAsmFillPast (dirKLFlatZero P) σ x.2)

theorem dirKLHistFn_apply {β : Type*} {σ : DirApproxV3KLSlot P} {F : Ω → β} (hF : DirKLDepBefore P σ F) (q : Ω) :
    dirKLHistFn P σ F (approxAsmHist σ q) = F q :=
  hF _ _ _ (fun u hu => approxAsm_fillPast_pastMap (dirKLFlatZero P) σ q.2 u hu)

theorem measurable_dirKLHistFn {β : Type*} [MeasurableSpace β] (σ : DirApproxV3KLSlot P) {F : Ω → β}
    (hF : Measurable F) : Measurable (dirKLHistFn P σ F) :=
  hF.comp (measurable_fst.prodMk ((approxAsm_measurable_fillPast (dirKLFlatZero P) σ).comp measurable_snd))

end Hist

section Measurability

variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

theorem measurable_dirKLEvalNominal (hscore : Measurable (Function.uncurry score)) (e : DirApproxV3KLEval P) :
    Measurable (dirKLEvalNominal P hJ hNv s h score e) := by
  obtain ⟨σ, i⟩ := e
  cases σ with
  | cache => exact measurable_fst
  | startCov => exact measurable_fst
  | eulerCov l => exact dirKL_measurable_eulerPoint P s h score hscore l.succ
  | node kk i' j => exact dirKL_measurable_nodeNominal P hJ s h score hscore kk i' j
  | auxCov kk p => exact dirKL_measurable_auxPoint P hJ s h score hscore kk p
  | validation i' j => exact dirKL_measurable_valNominal P hJ hNv s h score hscore i' j

theorem measurable_dirKLEvalAnchor (hscore : Measurable (Function.uncurry score)) (e : DirApproxV3KLEval P) :
    Measurable (dirKLEvalAnchor P hJ hNv s h score e) := by
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  obtain ⟨σ, i⟩ := e
  cases σ with
  | cache => exact measurable_const
  | startCov => exact hc
  | eulerCov l =>
    unfold dirKLEvalAnchor dirApproxV3KLCenter dirApproxV3KLScale
    exact hc.const_smul (Tests.approxKLScale (Real.exp (3 * h)) P.J (l.succ : ℕ))
  | node kk i' j => exact dirKL_measurable_nodeAnchor P hJ s h score hscore i' j
  | auxCov kk p =>
    unfold dirKLEvalAnchor dirApproxV3LookAheadCenter
    exact hc.const_smul (Real.exp (3 * h))
  | validation i' j => exact dirKL_measurable_valAnchor P hNv s h score hscore i' j

end Measurability

section Trace

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem measurable_trace_channelCovarianceMatrix (u : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ ι => Matrix.trace (channelCovarianceMatrix prior u x)) := by
  classical
  have h1 := Channel.measurable_trace_posteriorCovariance prior
  have h2 : Measurable (fun x : EuclideanSpace ℝ ι => ((u, x) : ℝ × EuclideanSpace ℝ ι)) :=
    measurable_const.prodMk measurable_id
  have h3 := h1.comp h2
  have hm : Measurable (fun x : EuclideanSpace ℝ ι =>
      Channel.operatorTrace (ι := ι) (Channel.posteriorCovariance prior u x)) := by
    simpa only [Function.comp_def] using h3
  have e : (fun x : EuclideanSpace ℝ ι => Matrix.trace (channelCovarianceMatrix prior u x)) =
      fun x => Channel.operatorTrace (ι := ι) (Channel.posteriorCovariance prior u x) :=
    funext fun x => by
      have := Posterior.trace_channelCovMat prior u x
      unfold channelCovMat at this
      exact this
  rw [e]; exact hm

end Trace

end SqrtDiffusion.Algorithm.DirectApprox
