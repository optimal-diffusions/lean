import SqrtDiffusion.Simulation.RandomTimeBridgeEndpoint

/-!
# The actual random-time bridge's complete standardized-increment law

The endpoint is averaged using its independent scalar-normal block. All
increments are computed from the returned total output and retained endpoint,
including the fallback branch. The entire time array is independent of the
complete standard-Gaussian increment array. No fixed-endpoint or cross-order
increment independence is claimed.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace SqrtDiffusion.Simulation

lemma measurable_bridgeGrid_joint {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {h : Ω → ℝ} {t : Ω → Fin n → ℝ} (hh : Measurable h) (ht : Measurable t) :
    Measurable (fun ω => bridgeGrid n (h ω) (t ω)) := by
  unfold bridgeGrid
  fun_prop

lemma measurable_bridgeCompletePoints {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (n : ℕ) {x y : Ω → E} {z : Ω → Fin n → E}
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun ω => bridgeCompletePoints n (x ω) (y ω) (z ω)) := by
  apply Measurable.of_eval
  intro k
  refine Fin.cases ?_ (fun j => ?_) k
  · simpa only [bridgeCompletePoints, Fin.cons_zero] using hx
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [bridgeCompletePoints, Fin.cons_succ, Fin.snoc_last] using hy
    · simpa only [bridgeCompletePoints, Fin.cons_succ, Fin.snoc_castSucc, Function.comp_def] using
        (measurable_pi_apply i).comp hz

/-- Joint measurability of the already-audited fixed-time increment primitive. -/
lemma measurable_bridgeStandardizedIncrements {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ)
    {h : Ω → ℝ} {x : Ω → EuclideanSpace ℝ (Fin d)} {t : Ω → Fin n → ℝ}
    {p : Ω → ScalarNormalBlock d × BridgeNormalSeed d n}
    (hh : Measurable h) (hx : Measurable x) (ht : Measurable t) (hp : Measurable p) :
    Measurable (fun ω => bridgeStandardizedIncrements d n (h ω) (x ω) (t ω) (p ω)) := by
  have hy := measurable_gaussianBridgeEndpoint d hh hx hp.fst
  have hf : Measurable (fun ω (_ : Fin n) => x ω) := Measurable.of_eval fun _ => hx
  have hz := measurable_gaussianBridge d n hh hx hy hf ht hp.snd
  have hv := measurable_bridgeCompletePoints n hx hy hz
  have hτ := measurable_bridgeGrid_joint n hh ht
  apply Measurable.of_eval
  intro k
  exact (((measurable_pi_apply k.succ).comp hτ).sub
    ((measurable_pi_apply k.castSucc).comp hτ)).const_mul 2 |>.sqrt.inv.smul
    (((measurable_pi_apply k.succ).comp hv).sub ((measurable_pi_apply k.castSucc).comp hv))

/-- The source formula, computed from the complete returned points even on fallback. -/
def randomTimeBridgeIncrements (d n : ℕ) (h : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (fallback : RandomTimeBridgeOutput d n)
    (p : ScalarNormalBlock d × RandomTimeBridgeSeed d n) : BridgeVectorSeed d (n+1) :=
  let y := gaussianBridgeEndpoint d h x p.1
  let q := randomTimeBridge d n h x y fallback p.2
  let τ := bridgeGrid n h q.1
  let v := bridgeCompletePoints n x y q.2
  fun k => (Real.sqrt (2*(τ k.succ-τ k.castSucc)))⁻¹ • (v k.succ-v k.castSucc)

/-- This measurability includes every total fallback branch and arbitrary parameters. -/
lemma measurable_randomTimeBridgeIncrements {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ)
    {h : Ω → ℝ} {x : Ω → EuclideanSpace ℝ (Fin d)}
    {fallback : Ω → RandomTimeBridgeOutput d n}
    {p : Ω → ScalarNormalBlock d × RandomTimeBridgeSeed d n}
    (hh : Measurable h) (hx : Measurable x) (hf : Measurable fallback) (hp : Measurable p) :
    Measurable (fun ω => randomTimeBridgeIncrements d n (h ω) (x ω) (fallback ω) (p ω)) := by
  have hy := measurable_gaussianBridgeEndpoint d hh hx hp.fst
  have hq := measurable_randomTimeBridge d n hh hx hy hf hp.snd
  have hv := measurable_bridgeCompletePoints n hx hy hq.snd
  have hτ := measurable_bridgeGrid_joint n hh hq.fst
  apply Measurable.of_eval
  intro k
  exact (((measurable_pi_apply k.succ).comp hτ).sub
    ((measurable_pi_apply k.castSucc).comp hτ)).const_mul 2 |>.sqrt.inv.smul
    (((measurable_pi_apply k.succ).comp hv).sub ((measurable_pi_apply k.castSucc).comp hv))

lemma randomTimeBridgeIncrements_eq_primitive_of_valid {d n : ℕ} {h : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d n)
    (p : ScalarNormalBlock d × RandomTimeBridgeSeed d n)
    (hp : randomTimeBridgeValid d n h p.2) :
    randomTimeBridgeIncrements d n h x fallback p =
      bridgeStandardizedIncrements d n h x
        (gaussianTimeArray n h fallback.1 (gaussianTimeCoordinates n p.2.1))
        (p.1, bridgeFlatToSeed d n p.2.2) := by
  have ht := gaussianTimeArray_mem_orderedTimes n h fallback.1
    (gaussianTimeCoordinates n p.2.1) hp
  rw [bridgeStandardizedIncrements_eq_rec d n hp.1 x ht]
  funext k
  rw [bridgeStandardizedRec_eq_differences]
  dsimp only [randomTimeBridgeIncrements]
  rw [randomTimeBridge_points_eq_bridgeRec x _ fallback hp,
    randomTimeBridge_fst]
  rfl

/-- Reorder the independent blocks without changing or resampling a coordinate. -/
def randomTimeBridgeIncrementSeedReorder (d n : ℕ)
    (p : ScalarNormalBlock d × RandomTimeBridgeSeed d n) :
    ScalarNormalBlock (n+2) × (ScalarNormalBlock d × ScalarNormalBlock (n*d)) :=
  (p.2.1, (p.1, p.2.2))

lemma randomTimeBridgeIncrementSeedReorder_preserving (d n : ℕ) :
    MeasurePreserving (randomTimeBridgeIncrementSeedReorder d n)
      ((scalarNormalLaw d).prod (randomTimeBridgeSeedLaw d n))
      ((scalarNormalLaw (n+2)).prod ((scalarNormalLaw d).prod (scalarNormalLaw (n*d)))) := by
  have h₁ := (measurePreserving_prodAssoc (scalarNormalLaw d)
    (scalarNormalLaw (n+2)) (scalarNormalLaw (n*d))).symm
  have hswap : MeasurePreserving
      (@Prod.swap (ScalarNormalBlock d) (ScalarNormalBlock (n+2)))
      ((scalarNormalLaw d).prod (scalarNormalLaw (n+2)))
      ((scalarNormalLaw (n+2)).prod (scalarNormalLaw d)) :=
    Measure.measurePreserving_swap
  have h₂ := hswap.prod (MeasurePreserving.id (scalarNormalLaw (n*d)))
  have h₃ := measurePreserving_prodAssoc (scalarNormalLaw (n+2))
    (scalarNormalLaw d) (scalarNormalLaw (n*d))
  exact h₃.comp (h₂.comp h₁)

lemma randomTimeBridgeIncrements_ae_eq_primitive (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d n) :
    randomTimeBridgeIncrements d n h x fallback =ᵐ[
      (scalarNormalLaw d).prod (randomTimeBridgeSeedLaw d n)]
      (fun p => bridgeStandardizedIncrements d n h x
        (gaussianTimeArray n h fallback.1 (gaussianTimeCoordinates n p.2.1))
        (p.1, bridgeFlatToSeed d n p.2.2)) := by
  have hm := measurePreserving_snd (μ := scalarNormalLaw d) (ν := randomTimeBridgeSeedLaw d n)
  have ha := randomTimeBridgeValid_ae d n hh
  rw [← hm.map_eq] at ha
  have hav := ae_of_ae_map hm.measurable.aemeasurable ha
  filter_upwards [hav] with p hp
  exact randomTimeBridgeIncrements_eq_primitive_of_valid x fallback p hp

/-- The entire random time array and all actual standardized increments have
exactly the product of the simplex law and `n+1` standard vector Gaussian laws. -/
theorem randomTimeBridge_times_increments_law (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d n) :
    ((scalarNormalLaw d).prod (randomTimeBridgeSeedLaw d n)).map
      (fun p =>
        ((randomTimeBridge d n h x (gaussianBridgeEndpoint d h x p.1) fallback p.2).1,
         randomTimeBridgeIncrements d n h x fallback p)) =
      (simplexMeasure n h).prod
        (Measure.pi fun _ : Fin (n+1) => stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let f : ScalarNormalBlock (n+2) → Fin n → ℝ := fun a =>
    gaussianTimeArray n h fallback.1 (gaussianTimeCoordinates n a)
  let g : ScalarNormalBlock (n+2) →
      (ScalarNormalBlock d × ScalarNormalBlock (n*d)) → BridgeVectorSeed d (n+1) :=
    fun a p => bridgeStandardizedIncrements d n h x (f a) (p.1, bridgeFlatToSeed d n p.2)
  have hf : MeasurePreserving f (scalarNormalLaw (n+2)) (simplexMeasure n h) :=
    ⟨(measurable_gaussianTimeArray n h fallback.1).comp
      (measurable_gaussianTimeCoordinates n), gaussianTimeArray_flat_law n hh fallback.1⟩
  have hg : Measurable (Function.uncurry g) :=
    measurable_bridgeStandardizedIncrements d n measurable_const measurable_const
      (hf.measurable.comp measurable_fst)
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_bridgeFlatToSeed d n).comp (measurable_snd.comp measurable_snd)))
  have ha : ∀ᵐ a ∂scalarNormalLaw (n+2),
      (scalarNormalLaw d |>.prod (scalarNormalLaw (n*d))).map (g a) =
        Measure.pi fun _ : Fin (n+1) => stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    have ho := simplexMeasure_ae_orderedTimes n (h := h)
    rw [← hf.map_eq] at ho
    filter_upwards [ae_of_ae_map hf.measurable.aemeasurable ho] with a ha
    exact ((bridgeStandardizedIncrements_preserving d n hh x ha).comp
      ((MeasurePreserving.id (scalarNormalLaw d)).prod (bridgeFlatToSeed_preserving d n))).map_eq
  have hs := (hf.skew_product hg ha).comp (randomTimeBridgeIncrementSeedReorder_preserving d n)
  calc
    _ = ((scalarNormalLaw d).prod (randomTimeBridgeSeedLaw d n)).map
        (fun p => (f p.2.1, g p.2.1 (p.1, p.2.2))) := by
      apply Measure.map_congr
      filter_upwards [randomTimeBridgeIncrements_ae_eq_primitive d n hh x fallback] with p hp
      exact Prod.ext (randomTimeBridge_fst d n h x _ fallback p.2) hp
    _ = _ := hs.map_eq

/-- Order zero keeps the endpoint displacement as its sole actual increment. -/
@[simp] lemma randomTimeBridgeIncrements_order_zero (d : ℕ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d 0)
    (p : ScalarNormalBlock d × RandomTimeBridgeSeed d 0) :
    randomTimeBridgeIncrements d 0 h x fallback p 0 =
      (Real.sqrt (2*h))⁻¹ • (gaussianBridgeEndpoint d h x p.1 - x) := by
  simp [randomTimeBridgeIncrements, bridgeGrid, bridgeCompletePoints, Fin.snoc]

/-- The actual joint map is measure-preserving into the proved product law. -/
theorem randomTimeBridge_times_increments_preserving (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d n) :
    MeasurePreserving
      (fun p : ScalarNormalBlock d × RandomTimeBridgeSeed d n =>
        ((randomTimeBridge d n h x (gaussianBridgeEndpoint d h x p.1) fallback p.2).1,
         randomTimeBridgeIncrements d n h x fallback p))
      ((scalarNormalLaw d).prod (randomTimeBridgeSeedLaw d n))
      ((simplexMeasure n h).prod
        (Measure.pi fun _ : Fin (n+1) => stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  refine ⟨?_, randomTimeBridge_times_increments_law d n hh x fallback⟩
  exact (measurable_randomTimeBridge d n measurable_const measurable_const
    (measurable_gaussianBridgeEndpoint d measurable_const measurable_const measurable_fst)
    measurable_const measurable_snd).fst.prodMk
      (measurable_randomTimeBridgeIncrements d n measurable_const measurable_const
        measurable_const measurable_id)

/-- All actual increments jointly have the standard-Gaussian product law. -/
theorem randomTimeBridgeIncrements_preserving (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d n) :
    MeasurePreserving (randomTimeBridgeIncrements d n h x fallback)
      ((scalarNormalLaw d).prod (randomTimeBridgeSeedLaw d n))
      (Measure.pi fun _ : Fin (n+1) => stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let : IsProbabilityMeasure (simplexMeasure n h) := isProbabilityMeasure_simplexMeasure n hh
  exact measurePreserving_snd.comp
    (randomTimeBridge_times_increments_preserving d n hh x fallback)

/-- Independence concerns the whole time array and the whole increment array. -/
theorem randomTimeBridge_times_increments_indep (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d n) :
    IndepFun
      (fun p : ScalarNormalBlock d × RandomTimeBridgeSeed d n =>
        (randomTimeBridge d n h x (gaussianBridgeEndpoint d h x p.1) fallback p.2).1)
      (randomTimeBridgeIncrements d n h x fallback)
      ((scalarNormalLaw d).prod (randomTimeBridgeSeedLaw d n)) := by
  let : IsProbabilityMeasure (simplexMeasure n h) := isProbabilityMeasure_simplexMeasure n hh
  have hp := randomTimeBridge_times_increments_preserving d n hh x fallback
  have ht := measurePreserving_fst.comp hp
  have hi := measurePreserving_snd.comp hp
  apply (indepFun_iff_map_prod_eq_prod_map_map ht.measurable.aemeasurable
    hi.measurable.aemeasurable).2
  exact hp.map_eq.trans (congrArg₂ Measure.prod ht.map_eq.symm hi.map_eq.symm)

/-- The `n+1` increments are mutually independent after the endpoint is averaged. -/
theorem randomTimeBridgeIncrements_iIndepFun (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d n) :
    iIndepFun (fun k p => randomTimeBridgeIncrements d n h x fallback p k)
      ((scalarNormalLaw d).prod (randomTimeBridgeSeedLaw d n)) := by
  have hp := randomTimeBridgeIncrements_preserving d n hh x fallback
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun k => ((measurable_pi_apply k).comp hp.measurable).aemeasurable)).2
  change ((scalarNormalLaw d).prod (randomTimeBridgeSeedLaw d n)).map
    (randomTimeBridgeIncrements d n h x fallback) =
      Measure.pi (fun k => ((scalarNormalLaw d).prod (randomTimeBridgeSeedLaw d n)).map
        (fun p => randomTimeBridgeIncrements d n h x fallback p k))
  rw [hp.map_eq]
  congr 1
  funext k
  exact ((measurePreserving_eval
    (fun _ : Fin (n+1) => stdGaussian (EuclideanSpace ℝ (Fin d))) k).comp hp).map_eq.symm

end SqrtDiffusion.Simulation
