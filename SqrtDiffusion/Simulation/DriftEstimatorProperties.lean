import SqrtDiffusion.Simulation.DriftEstimatorEvaluation
import SqrtDiffusion.Simulation.SharedEndpointFlatSeed

/-! Formula, measurability, exact counts, and exceptional-input properties of the interpreter. -/

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace SqrtDiffusion.Simulation
attribute [local instance] Classical.propDecidable

lemma measurable_driftOrderIncrements {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ)
    {h : Ω → ℝ} {x y : Ω → EuclideanSpace ℝ (Fin d)} {q : Ω → RandomTimeBridgeOutput d n}
    (hh : Measurable h) (hx : Measurable x) (hy : Measurable y) (hq : Measurable q) :
    Measurable (fun ω => driftOrderIncrements d n (h ω) (x ω) (y ω) (q ω)) := by
  have hτ := measurable_bridgeGrid_joint n hh hq.fst
  have hv := measurable_bridgeCompletePoints n hx hy hq.snd
  apply Measurable.of_eval
  intro k
  exact (((measurable_pi_apply k.succ).comp hτ).sub
    ((measurable_pi_apply k.castSucc).comp hτ)).const_mul 2 |>.sqrt.inv.smul
    (((measurable_pi_apply k.succ).comp hv).sub ((measurable_pi_apply k.castSucc).comp hv))

/-- Joint parameter measurability is derived from the proved fold formula. -/
lemma measurable_driftOrderEval_value {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ)
    (f : DriftFunction d) (hf : Measurable (Function.uncurry f))
    {h : Ω → ℝ} {x y : Ω → EuclideanSpace ℝ (Fin d)} {q : Ω → RandomTimeBridgeOutput d n}
    (hh : Measurable h) (hx : Measurable x) (hy : Measurable y) (hq : Measurable q) :
    Measurable (fun ω => (driftOrderEval d n f (h ω) (x ω) (y ω) (q ω)).1) := by
  simp_rw [driftOrderEval_formula]
  apply ((measurable_simplexNormalizer n).comp hh).mul
  apply Finset.measurable_prod
  intro j _
  exact ((hf.comp (((measurable_pi_apply j).comp hq.fst).prodMk
    ((measurable_pi_apply j).comp hq.snd))).inner
      ((measurable_pi_apply j.succ).comp
        (measurable_driftOrderIncrements d n hh hx hy hq))).div_const _

lemma measurable_driftBaseEstimator_statistic {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) {h : Ω → ℝ}
    {x : Ω → EuclideanSpace ℝ (Fin d)} {F : Ω → SharedOutput d ν} {s : Ω → SharedSeed d ν}
    (hh : Measurable h) (hx : Measurable x) (hF : Measurable F) (hs : Measurable s) :
    Measurable (fun ω => (driftBaseEstimator d ν f (h ω) (x ω) (F ω) (s ω)).2.2.1) := by
  have hq := measurable_sharedBatch d ν hh hx hF hs
  have hv : Measurable (fun ω => 1 + ∑ i,
      (driftOrderEval d (ν i) f (h ω) (x ω) (sharedBatch d ν (h ω) (x ω) (F ω) (s ω)).1
        ((sharedBatch d ν (h ω) (x ω) (F ω) (s ω)).2 i)).1) := by
    apply measurable_const.add
    apply Finset.measurable_sum
    intro i _
    exact measurable_driftOrderEval_value d (ν i) f hf hh hx hq.fst
      ((measurable_pi_apply i).comp hq.snd)
  have heq : (fun ω => (driftBaseEstimator d ν f (h ω) (x ω) (F ω) (s ω)).2.2.1) =
      (fun ω => if sharedValid d ν (h ω) (s ω).2 then 1 + ∑ i,
        (driftOrderEval d (ν i) f (h ω) (x ω) (sharedBatch d ν (h ω) (x ω) (F ω) (s ω)).1
          ((sharedBatch d ν (h ω) (x ω) (F ω) (s ω)).2 i)).1 else 0) := by
    funext ω
    classical
    by_cases hv : sharedValid d ν (h ω) (s ω).2
    · simp [hv, driftBaseEstimator_formula f (x ω) (F ω) hv]
    · simp [driftBaseEstimator_of_invalid f (x ω) (F ω) hv, driftInvalid, hv]
  rw [heq]
  exact Measurable.ite (measurableSet_sharedValid_joint d ν hh hs.snd) hv measurable_const

lemma measurable_driftBaseEstimator_endpoint {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d) {h : Ω → ℝ}
    {x : Ω → EuclideanSpace ℝ (Fin d)} {F : Ω → SharedOutput d ν} {s : Ω → SharedSeed d ν}
    (hh : Measurable h) (hx : Measurable x) (hF : Measurable F) (hs : Measurable s) :
    Measurable (fun ω => (driftBaseEstimator d ν f (h ω) (x ω) (F ω) (s ω)).1) := by
  have heq : (fun ω => (driftBaseEstimator d ν f (h ω) (x ω) (F ω) (s ω)).1) =
      (fun ω => if sharedValid d ν (h ω) (s ω).2 then
        (sharedBatch d ν (h ω) (x ω) (F ω) (s ω)).1 else x ω) := by
    funext ω
    simp only [driftBaseEstimator]
    split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite (measurableSet_sharedValid_joint d ν hh hs.snd)
    (measurable_sharedBatch d ν hh hx hF hs).fst hx

lemma driftAttempt_accepted_eq (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν)
    (p : SharedSeed d ν × GaussianCoinSeed) :
    (driftAttempt d ν f h x F p).2.1 =
      if sharedValid d ν h p.1.2 ∧ gaussianCoinValid p.2 then
        decide (gaussianCoin p.2 ≤ clippedAcceptance (driftBaseEstimator d ν f h x F p.1).2.2.1)
      else false := by
  classical
  simp only [driftAttempt]
  split_ifs <;> simp_all

lemma measurable_driftAttempt_accepted {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) {h : Ω → ℝ}
    {x : Ω → EuclideanSpace ℝ (Fin d)} {F : Ω → SharedOutput d ν}
    {p : Ω → SharedSeed d ν × GaussianCoinSeed}
    (hh : Measurable h) (hx : Measurable x) (hF : Measurable F) (hp : Measurable p) :
    Measurable (fun ω => (driftAttempt d ν f (h ω) (x ω) (F ω) (p ω)).2.1) := by
  simp_rw [driftAttempt_accepted_eq]
  apply Measurable.ite ((measurableSet_sharedValid_joint d ν hh hp.fst.snd).inter
    (measurableSet_gaussianCoinValid.preimage hp.snd))
  · have hU := measurable_driftBaseEstimator_statistic d ν f hf hh hx hF hp.fst
    have hbool := (measurable_clippedAccept
      (fun ω => (driftBaseEstimator d ν f (h ω) (x ω) (F ω) (p ω).1).2.2.1) hU).comp
        (measurable_id.prodMk (measurable_gaussianCoin.comp hp.snd))
    convert hbool using 1
    funext ω
    by_cases hc : gaussianCoin (p ω).2 ≤
      clippedAcceptance (driftBaseEstimator d ν f (h ω) (x ω) (F ω) (p ω).1).2.2.1
    · simp [clippedAccept, hc]
    · simp [clippedAccept, hc]
  · exact measurable_const

lemma driftAttempt_returned_eq (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν)
    (p : SharedSeed d ν × GaussianCoinSeed) :
    (driftAttempt d ν f h x F p).2.2 =
      if (driftAttempt d ν f h x F p).2.1 then (driftBaseEstimator d ν f h x F p.1).1 else x := by
  classical
  simp only [driftAttempt]
  split_ifs <;> simp_all

lemma measurable_driftAttempt_returned {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) {h : Ω → ℝ}
    {x : Ω → EuclideanSpace ℝ (Fin d)} {F : Ω → SharedOutput d ν}
    {p : Ω → SharedSeed d ν × GaussianCoinSeed}
    (hh : Measurable h) (hx : Measurable x) (hF : Measurable F) (hp : Measurable p) :
    Measurable (fun ω => (driftAttempt d ν f (h ω) (x ω) (F ω) (p ω)).2.2) := by
  simp_rw [driftAttempt_returned_eq]
  exact Measurable.ite
    ((measurable_driftAttempt_accepted d ν f hf hh hx hF hp) (measurableSet_singleton true))
    (measurable_driftBaseEstimator_endpoint d ν f hh hx hF hp.fst) hx

/-- Exact manuscript query count comes from the charged fold, not a supplied cost bound. -/
theorem driftAttempt_manuscript_count (d m : ℕ) (f : DriftFunction d) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d (manuscriptOrders m))
    (p : SharedSeed d (manuscriptOrders m) × GaussianCoinSeed)
    (hp : sharedValid d (manuscriptOrders m) h p.1.2 ∧ gaussianCoinValid p.2) :
    (driftAttempt d (manuscriptOrders m) f h x F p).1.2.2.2.1 = m*(m+1)/2 := by
  simp [driftAttempt, hp, driftBaseEstimator_count f x F hp.1, manuscriptOrders_sum,
    perAttemptEvaluations_eq]

/-- Algebraic source factor, retaining its forward gap and endpoint displacement. -/
lemma drift_forward_factor (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    ⟪u, (Real.sqrt (2*δ))⁻¹ • v⟫ / Real.sqrt 2 = ⟪u,v⟫ / (2*Real.sqrt δ) := by
  rw [real_inner_smul_right, ← div_eq_inv_mul, div_div]
  congr 1
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc
    Real.sqrt 2 * Real.sqrt δ * Real.sqrt 2 =
        (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt δ := by ring
    _ = _ := by rw [hs]

/-- Manuscript expression is a theorem about the actual fold, not its contract. -/
theorem driftOrderEval_forward_formula (d n : ℕ) (f : DriftFunction d) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (q : RandomTimeBridgeOutput d n) :
    (driftOrderEval d n f h x y q).1 = simplexNormalizer n h *
      ∏ j : Fin n,
        ⟪f (q.1 j) (q.2 j),
          bridgeCompletePoints n x y q.2 j.succ.succ -
            bridgeCompletePoints n x y q.2 j.succ.castSucc⟫ /
          (2*Real.sqrt (bridgeGrid n h q.1 j.succ.succ -
            bridgeGrid n h q.1 j.succ.castSucc)) := by
  rw [driftOrderEval_formula]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact drift_forward_factor d _ _ _

lemma driftFamilyFold_trace (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (q : SharedOrders d ν) (is : List (Fin r)) :
    (driftFamilyFold d ν f h x y q is).2.2.2 = is.flatMap (fun i =>
      (List.ofFn fun j : Fin (ν i) => (i,j.val,(q i).1 j,(q i).2 j))) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [driftFamilyFold, driftOrderEval_trace, ih, List.map_ofFn, Function.comp_def]

/-- Every actual query is at its matching internal bridge site, strictly inside `(0,h)`. -/
theorem driftBaseEstimator_query_site {d r : ℕ} {ν : Fin r → ℕ} (f : DriftFunction d) {h : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) {s : SharedSeed d ν}
    (hs : sharedValid d ν h s.2) (site : Fin r × DriftSite d)
    (hsite : site ∈ (driftBaseEstimator d ν f h x F s).2.2.2.2) :
    ∃ i : Fin r, ∃ j : Fin (ν i),
      site = (i,j.val,((sharedBatch d ν h x F s).2 i).1 j,
        ((sharedBatch d ν h x F s).2 i).2 j) ∧ site.2.2.1 ∈ Ioo 0 h := by
  simp only [driftBaseEstimator, ite_eq_left hs, driftFamilyFold_trace] at hsite
  obtain ⟨i, _, hj⟩ := List.mem_flatMap.mp hsite
  obtain ⟨j, hji⟩ := List.mem_ofFn.mp hj
  refine ⟨i,j,hji.symm,?_⟩
  rw [← hji]
  exact (sharedBatch_times_mem_orderedTimes x F hs i).2 j

/-- Dimension zero still incurs the declared query count. -/
theorem driftOrderEval_dim_zero {n : ℕ} (hn : 0 < n) (f : DriftFunction 0) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin 0)) (q : RandomTimeBridgeOutput 0 n) :
    (driftOrderEval 0 n f h x y q).1 = 0 := by
  rw [driftOrderEval_formula]
  have hz : ∀ j : Fin n, f (q.1 j) (q.2 j) = 0 := fun _ => Subsingleton.elim _ _
  simp only [hz, inner_zero_left, zero_div]
  simp [Finset.prod_const, hn.ne']

lemma driftBaseEstimator_empty (d : ℕ) (f : DriftFunction d) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d (manuscriptOrders 0))
    (s : SharedSeed d (manuscriptOrders 0)) :
    driftBaseEstimator d (manuscriptOrders 0) f h x F s =
      (gaussianBridgeEndpoint d h x s.1, [], 1, 0, []) := by
  have hs : sharedValid d (manuscriptOrders 0) h s.2 := ⟨hh, fun i => Fin.elim0 i⟩
  simp [driftBaseEstimator, hs, sharedBatch_empty d hh, driftFamilyFold]

lemma driftBaseEstimator_fallback_eq_of_valid {d r : ℕ} {ν : Fin r → ℕ}
    (f : DriftFunction d) {h : ℝ} (x : EuclideanSpace ℝ (Fin d)) (F G : SharedOutput d ν)
    {s : SharedSeed d ν} (hs : sharedValid d ν h s.2) :
    driftBaseEstimator d ν f h x F s = driftBaseEstimator d ν f h x G s := by
  simp only [driftBaseEstimator, ite_eq_left hs, sharedBatch_fallback_eq_of_valid x F G hs]

/-- All fallback choices actually give the same base program, even on invalid raw input. -/
lemma driftBaseEstimator_fallback_eq (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) (F G : SharedOutput d ν) :
    driftBaseEstimator d ν f h x F = driftBaseEstimator d ν f h x G := by
  funext s
  by_cases hs : sharedValid d ν h s.2
  · exact driftBaseEstimator_fallback_eq_of_valid f x F G hs
  · simp [driftBaseEstimator_of_invalid f x F hs, driftBaseEstimator_of_invalid f x G hs]

lemma driftAttempt_fallback_eq (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) (F G : SharedOutput d ν) :
    driftAttempt d ν f h x F = driftAttempt d ν f h x G := by
  funext p
  simp only [driftAttempt, driftBaseEstimator_fallback_eq d ν f h x F G]

/-- The pointwise invalid guard is removed only almost everywhere in law arguments. -/
lemma driftAttempt_guard_ae (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ p ∂((sharedSeedLaw d ν).prod gaussianCoinLaw),
      sharedValid d ν h p.1.2 ∧ gaussianCoinValid p.2 := by
  have hs := sharedSeed_valid_ae d ν hh
  have hc := gaussianCoinValid_ae
  have hfst := measurePreserving_fst (μ := sharedSeedLaw d ν) (ν := gaussianCoinLaw)
  have hsnd := measurePreserving_snd (μ := sharedSeedLaw d ν) (ν := gaussianCoinLaw)
  rw [← hfst.map_eq] at hs
  rw [← hsnd.map_eq] at hc
  exact (ae_of_ae_map hfst.measurable.aemeasurable hs).and
    (ae_of_ae_map hsnd.measurable.aemeasurable hc)

lemma driftAttempt_accepted_ae_eq (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d))
    (F : SharedOutput d ν) :
    (fun p => (driftAttempt d ν f h x F p).2.1) =ᵐ[(sharedSeedLaw d ν).prod gaussianCoinLaw]
      (fun p => clippedAccept (fun s => (driftBaseEstimator d ν f h x F s).2.2.1)
        (p.1, gaussianCoin p.2)) := by
  filter_upwards [driftAttempt_guard_ae d ν hh] with p hp
  simp [driftAttempt_accepted_eq, hp, clippedAccept]

/-- A finite-coordinate view of the actual computed term list. -/
def driftBaseTerm (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (s : SharedSeed d ν)
    (i : Fin r) : ℝ := ((driftBaseEstimator d ν f h x F s).2.1[i.val]?).getD 0

lemma driftBaseTerm_eq (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (s : SharedSeed d ν)
    (i : Fin r) : driftBaseTerm d ν f h x F s i =
      if sharedValid d ν h s.2 then
        (driftOrderEval d (ν i) f h x (sharedBatch d ν h x F s).1
          ((sharedBatch d ν h x F s).2 i)).1 else 0 := by
  by_cases hs : sharedValid d ν h s.2
  · simp [driftBaseTerm, driftBaseEstimator, hs, driftFamilyFold_terms, List.map_ofFn]
  · simp [driftBaseTerm, driftBaseEstimator, hs, driftInvalid]

lemma measurable_driftBaseTerm {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (i : Fin r) {h : Ω → ℝ}
    {x : Ω → EuclideanSpace ℝ (Fin d)} {F : Ω → SharedOutput d ν} {s : Ω → SharedSeed d ν}
    (hh : Measurable h) (hx : Measurable x) (hF : Measurable F) (hs : Measurable s) :
    Measurable (fun ω => driftBaseTerm d ν f (h ω) (x ω) (F ω) (s ω) i) := by
  simp_rw [driftBaseTerm_eq]
  have hq := measurable_sharedBatch d ν hh hx hF hs
  exact Measurable.ite (measurableSet_sharedValid_joint d ν hh hs.snd)
    (measurable_driftOrderEval_value d (ν i) f hf hh hx hq.fst
      ((measurable_pi_apply i).comp hq.snd)) measurable_const

lemma driftBaseEstimator_manuscript_dim_zero (m : ℕ) (f : DriftFunction 0) {h : ℝ}
    (x : EuclideanSpace ℝ (Fin 0)) (F : SharedOutput 0 (manuscriptOrders m))
    {s : SharedSeed 0 (manuscriptOrders m)} (hs : sharedValid 0 (manuscriptOrders m) h s.2) :
    (driftBaseEstimator 0 (manuscriptOrders m) f h x F s).2.2.1 = 1 := by
  rw [driftBaseEstimator_formula f x F hs]
  have hz (i : Fin m) := driftOrderEval_dim_zero (Nat.succ_pos i.val) f h x
    (sharedBatch 0 (manuscriptOrders m) h x F s).1 ((sharedBatch 0 (manuscriptOrders m) h x F s).2 i)
  simp only [manuscriptOrders] at hz ⊢
  simp [hz]

lemma driftBaseEstimator_fallback_map_eq (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (F G : SharedOutput d ν) :
    (sharedSeedLaw d ν).map (driftBaseEstimator d ν f h x F) =
      (sharedSeedLaw d ν).map (driftBaseEstimator d ν f h x G) := by
  rw [driftBaseEstimator_fallback_eq d ν f h x F G]

/-- Coin pairing uses the independent uniform law of the actual four-normal coin. -/
theorem driftBase_uniform_coin_law (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) (hf : Measurable (Function.uncurry f)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) :
    ((sharedSeedLaw d ν).prod gaussianCoinLaw).map
      (fun p => ((driftBaseEstimator d ν f h x F p.1).2.2.1, gaussianCoin p.2)) =
      ((sharedSeedLaw d ν).map (fun s => (driftBaseEstimator d ν f h x F s).2.2.1)).prod uniformCoin := by
  have hU : Measurable (fun s => (driftBaseEstimator d ν f h x F s).2.2.1) :=
    measurable_driftBaseEstimator_statistic d ν f hf measurable_const measurable_const
      measurable_const measurable_id
  have hp : MeasurePreserving (fun s => (driftBaseEstimator d ν f h x F s).2.2.1)
      (sharedSeedLaw d ν)
      ((sharedSeedLaw d ν).map (fun s => (driftBaseEstimator d ν f h x F s).2.2.1)) := ⟨hU,rfl⟩
  exact (hp.prod (show MeasurePreserving gaussianCoin gaussianCoinLaw uniformCoin from
    ⟨measurable_gaussianCoin, gaussianCoin_law⟩)).map_eq

lemma measurable_driftBaseEstimator_terms {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) {h : Ω → ℝ}
    {x : Ω → EuclideanSpace ℝ (Fin d)} {F : Ω → SharedOutput d ν} {s : Ω → SharedSeed d ν}
    (hh : Measurable h) (hx : Measurable x) (hF : Measurable F) (hs : Measurable s) :
    Measurable (fun ω => (driftBaseEstimator d ν f (h ω) (x ω) (F ω) (s ω)).2.1) := by
  have hq := measurable_sharedBatch d ν hh hx hF hs
  have heq : (fun ω => (driftBaseEstimator d ν f (h ω) (x ω) (F ω) (s ω)).2.1) =
      (fun ω => if sharedValid d ν (h ω) (s ω).2 then List.ofFn (fun i =>
        (driftOrderEval d (ν i) f (h ω) (x ω) (sharedBatch d ν (h ω) (x ω) (F ω) (s ω)).1
          ((sharedBatch d ν (h ω) (x ω) (F ω) (s ω)).2 i)).1) else List.replicate r 0) := by
    funext ω
    simp only [driftBaseEstimator]
    split_ifs
    · simp [driftFamilyFold_terms, List.map_ofFn]
    · rfl
  rw [heq]
  apply Measurable.ite (measurableSet_sharedValid_joint d ν hh hs.snd) ?_ measurable_const
  apply (measurable_driftList_ofFn r).comp
  apply Measurable.of_eval
  intro i
  exact measurable_driftOrderEval_value d (ν i) f hf hh hx hq.fst
    ((measurable_pi_apply i).comp hq.snd)

/-- The whole actual coin-prechecked record equals its independent-coin adapter almost surely. -/
lemma driftAttempt_ae_eq_adapter (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d))
    (F : SharedOutput d ν) :
    driftAttempt d ν f h x F =ᵐ[(sharedSeedLaw d ν).prod gaussianCoinLaw]
      (fun p => let result := driftBaseEstimator d ν f h x F p.1
        let accept := decide (gaussianCoin p.2 ≤ clippedAcceptance result.2.2.1)
        (result,accept,if accept then result.1 else x)) := by
  filter_upwards [driftAttempt_guard_ae d ν hh] with p hp
  simp [driftAttempt, hp]

lemma driftAttempt_fallback_map_eq (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) (F G : SharedOutput d ν) :
    ((sharedSeedLaw d ν).prod gaussianCoinLaw).map (driftAttempt d ν f h x F) =
      ((sharedSeedLaw d ν).prod gaussianCoinLaw).map (driftAttempt d ν f h x G) := by
  rw [driftAttempt_fallback_eq d ν f h x F G]

end SqrtDiffusion.Simulation
