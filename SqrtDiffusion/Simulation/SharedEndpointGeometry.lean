import SqrtDiffusion.Simulation.RandomTimeBridgeIncrements

/-!
# Finite independent raw order blocks with one shared endpoint

The full raw guard precedes geometry and drift evaluation. No law or estimator
property is assumed by the data types. The horizon guard remains for empty families.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace SqrtDiffusion.Simulation

abbrev SharedBlocks (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) :=
  (i : Fin r) → RandomTimeBridgeSeed d (ν i)
abbrev SharedSeed (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) :=
  ScalarNormalBlock d × SharedBlocks d ν
abbrev SharedOrders (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) :=
  (i : Fin r) → RandomTimeBridgeOutput d (ν i)
abbrev SharedOutput (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) :=
  EuclideanSpace ℝ (Fin d) × SharedOrders d ν

def sharedBlocksLaw (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) : Measure (SharedBlocks d ν) :=
  Measure.pi fun i => randomTimeBridgeSeedLaw d (ν i)
def sharedSeedLaw (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) : Measure (SharedSeed d ν) :=
  (scalarNormalLaw d).prod (sharedBlocksLaw d ν)

instance (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) : IsProbabilityMeasure (sharedBlocksLaw d ν) := by
  unfold sharedBlocksLaw
  infer_instance
instance (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) : IsProbabilityMeasure (sharedSeedLaw d ν) := by
  unfold sharedSeedLaw
  infer_instance

def sharedValid (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (h : ℝ) (b : SharedBlocks d ν) : Prop :=
  0 < h ∧ ∀ i, randomTimeBridgeValid d (ν i) h (b i)

/-- An invalid coordinate discards the entire family. -/
def sharedEndpointSection (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : SharedOrders d ν) (b : SharedBlocks d ν) :
    SharedOrders d ν := by
  classical
  exact if sharedValid d ν h b then
    fun i => randomTimeBridge d (ν i) h x y (fallback i) (b i)
  else fallback

/-- Only one endpoint is generated and used literally by every order. -/
def sharedBatch (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (fallback : SharedOutput d ν) (s : SharedSeed d ν) :
    SharedOutput d ν := by
  classical
  exact if sharedValid d ν h s.2 then
    let y := gaussianBridgeEndpoint d h x s.1
    (y, fun i => randomTimeBridge d (ν i) h x y (fallback.2 i) (s.2 i))
  else fallback

lemma measurableSet_sharedValid_joint {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : Ω → ℝ} {b : Ω → SharedBlocks d ν}
    (hh : Measurable h) (hb : Measurable b) :
    MeasurableSet {ω | sharedValid d ν (h ω) (b ω)} := by
  unfold sharedValid
  exact (measurableSet_lt measurable_const hh).inter
    (by
      change MeasurableSet {ω | ∀ i, randomTimeBridgeValid d (ν i) (h ω) (b ω i)}
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_randomTimeBridgeValid_joint d (ν i) hh
        ((measurable_pi_apply i).comp hb))

lemma measurable_sharedEndpointSection {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : Ω → ℝ}
    {x y : Ω → EuclideanSpace ℝ (Fin d)} {fallback : Ω → SharedOrders d ν}
    {b : Ω → SharedBlocks d ν} (hh : Measurable h) (hx : Measurable x)
    (hy : Measurable y) (hf : Measurable fallback) (hb : Measurable b) :
    Measurable (fun ω => sharedEndpointSection d ν (h ω) (x ω) (y ω) (fallback ω) (b ω)) := by
  unfold sharedEndpointSection
  exact Measurable.ite (measurableSet_sharedValid_joint d ν hh hb)
    (Measurable.of_eval fun i => measurable_randomTimeBridge d (ν i) hh hx hy
      ((measurable_pi_apply i).comp hf) ((measurable_pi_apply i).comp hb)) hf

lemma measurable_sharedBatch {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : Ω → ℝ}
    {x : Ω → EuclideanSpace ℝ (Fin d)} {fallback : Ω → SharedOutput d ν}
    {s : Ω → SharedSeed d ν} (hh : Measurable h) (hx : Measurable x)
    (hf : Measurable fallback) (hs : Measurable s) :
    Measurable (fun ω => sharedBatch d ν (h ω) (x ω) (fallback ω) (s ω)) := by
  have hy := measurable_gaussianBridgeEndpoint d hh hx hs.fst
  unfold sharedBatch
  exact Measurable.ite (measurableSet_sharedValid_joint d ν hh hs.snd)
    (hy.prodMk (Measurable.of_eval fun i => measurable_randomTimeBridge d (ν i) hh hx hy
      ((measurable_pi_apply i).comp hf.snd) ((measurable_pi_apply i).comp hs.snd))) hf

lemma sharedEndpointSection_of_valid {d r : ℕ} {ν : Fin r → ℕ} {h : ℝ}
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : SharedOrders d ν) {b : SharedBlocks d ν}
    (hb : sharedValid d ν h b) : sharedEndpointSection d ν h x y fallback b =
      fun i => randomTimeBridge d (ν i) h x y (fallback i) (b i) := by
  simp [sharedEndpointSection, hb]

lemma sharedEndpointSection_of_invalid {d r : ℕ} {ν : Fin r → ℕ} {h : ℝ}
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : SharedOrders d ν) {b : SharedBlocks d ν}
    (hb : ¬sharedValid d ν h b) : sharedEndpointSection d ν h x y fallback b = fallback := by
  simp [sharedEndpointSection, hb]

lemma sharedBatch_of_valid {d r : ℕ} {ν : Fin r → ℕ} {h : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (fallback : SharedOutput d ν) {s : SharedSeed d ν}
    (hs : sharedValid d ν h s.2) : sharedBatch d ν h x fallback s =
      (gaussianBridgeEndpoint d h x s.1, fun i => randomTimeBridge d (ν i) h x
        (gaussianBridgeEndpoint d h x s.1) (fallback.2 i) (s.2 i)) := by
  simp [sharedBatch, hs]

lemma sharedBatch_of_invalid {d r : ℕ} {ν : Fin r → ℕ} {h : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (fallback : SharedOutput d ν) {s : SharedSeed d ν}
    (hs : ¬sharedValid d ν h s.2) : sharedBatch d ν h x fallback s = fallback := by
  simp [sharedBatch, hs]

lemma sharedBatch_of_nonpos {d r : ℕ} {ν : Fin r → ℕ} {h : ℝ} (hh : h ≤ 0)
    (x : EuclideanSpace ℝ (Fin d)) (fallback : SharedOutput d ν) (s : SharedSeed d ν) :
    sharedBatch d ν h x fallback s = fallback :=
  sharedBatch_of_invalid x fallback (fun hs => (not_lt_of_ge hh) hs.1)

lemma sharedBatch_of_invalid_order {d r : ℕ} {ν : Fin r → ℕ} {h : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (fallback : SharedOutput d ν) {s : SharedSeed d ν}
    (i : Fin r) (hi : ¬randomTimeBridgeValid d (ν i) h (s.2 i)) :
    sharedBatch d ν h x fallback s = fallback :=
  sharedBatch_of_invalid x fallback (fun hs => hi (hs.2 i))

lemma sharedValid_ae (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ b ∂sharedBlocksLaw d ν, sharedValid d ν h b := by
  have ha : ∀ i, ∀ᵐ b ∂sharedBlocksLaw d ν, randomTimeBridgeValid d (ν i) h (b i) := by
    intro i
    have hp := measurePreserving_eval (fun j => randomTimeBridgeSeedLaw d (ν j)) i
    have hv := randomTimeBridgeValid_ae d (ν i) hh
    rw [← hp.map_eq] at hv
    exact ae_of_ae_map hp.measurable.aemeasurable hv
  filter_upwards [ae_all_iff.mpr ha] with b hb
  exact ⟨hh, hb⟩

lemma sharedSeed_valid_ae (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ s ∂sharedSeedLaw d ν, sharedValid d ν h s.2 := by
  have hp := measurePreserving_snd (μ := scalarNormalLaw d) (ν := sharedBlocksLaw d ν)
  have hv := sharedValid_ae d ν hh
  rw [← hp.map_eq] at hv
  exact ae_of_ae_map hp.measurable.aemeasurable hv

lemma sharedBatch_times_mem_orderedTimes {d r : ℕ} {ν : Fin r → ℕ} {h : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (fallback : SharedOutput d ν) {s : SharedSeed d ν}
    (hs : sharedValid d ν h s.2) (i : Fin r) :
    ((sharedBatch d ν h x fallback s).2 i).1 ∈ orderedTimes (ν i) h := by
  rw [sharedBatch_of_valid x fallback hs]
  exact randomTimeBridge_times_mem_orderedTimes x _ _ (hs.2 i)

lemma sharedBatch_gap_pos {d r : ℕ} {ν : Fin r → ℕ} {h : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (fallback : SharedOutput d ν) {s : SharedSeed d ν}
    (hs : sharedValid d ν h s.2) (i : Fin r) (k : Fin (ν i+1)) :
    0 < bridgeGrid (ν i) h ((sharedBatch d ν h x fallback s).2 i).1 k.succ -
      bridgeGrid (ν i) h ((sharedBatch d ν h x fallback s).2 i).1 k.castSucc :=
  bridgeGrid_gap_pos (ν i) hs.1 (sharedBatch_times_mem_orderedTimes x fallback hs i) k

lemma sharedBatch_fallback_eq_of_valid {d r : ℕ} {ν : Fin r → ℕ} {h : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (F G : SharedOutput d ν) {s : SharedSeed d ν}
    (hs : sharedValid d ν h s.2) : sharedBatch d ν h x F s = sharedBatch d ν h x G s := by
  rw [sharedBatch_of_valid x F hs, sharedBatch_of_valid x G hs]
  refine Prod.ext rfl ?_
  funext i
  exact randomTimeBridge_fallback_eq_of_valid x _ _ _ (hs.2 i)

lemma sharedBatch_fallback_ae_eq (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) (F G : SharedOutput d ν) :
    sharedBatch d ν h x F =ᵐ[sharedSeedLaw d ν] sharedBatch d ν h x G := by
  filter_upwards [sharedSeed_valid_ae d ν hh] with s hs
  exact sharedBatch_fallback_eq_of_valid x F G hs

lemma sharedBatch_fallback_map_eq (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) (F G : SharedOutput d ν) :
    (sharedSeedLaw d ν).map (sharedBatch d ν h x F) =
      (sharedSeedLaw d ν).map (sharedBatch d ν h x G) :=
  Measure.map_congr (sharedBatch_fallback_ae_eq d ν hh x F G)

lemma sharedBatch_empty (d : ℕ) {h : ℝ} (hh : 0 < h) (ν : Fin 0 → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (s : SharedSeed d ν) :
    sharedBatch d ν h x F s = (gaussianBridgeEndpoint d h x s.1, F.2) := by
  rw [sharedBatch_of_valid x F ⟨hh, fun i => Fin.elim0 i⟩]
  exact Prod.ext rfl (Subsingleton.elim _ _)

end SqrtDiffusion.Simulation
