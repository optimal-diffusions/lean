import SqrtDiffusion.Simulation.GaussianBridgeDensityTransport
import SqrtDiffusion.Simulation.GaussianBridgeHeat

/-!
# The finite endpoint bridge has the actual heat-chain quotient density

The density is derived from the raw independent Gaussian inputs and the finite
conditional-normal map. All dimensions and all finite numbers of interior
points, including zero, are covered. No random-time or shared-order assembly
is asserted here.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Simulation

/-- Product of the heat kernels along the complete finite chain. -/
def bridgeChainDensity (d : ℕ) : (n : ℕ) → ℝ → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → BridgePoints d n → ℝ
  | 0, h, x, y, _, _ => heatDensity d h (y-x)
  | n+1, h, x, y, t, z =>
      heatDensity d (t 0) (z 0-x) *
        bridgeChainDensity d n (h-t 0) (z 0) y (fun i => t i.succ-t 0) (Fin.tail z)

/-- The exact fixed-endpoint heat-chain quotient. -/
def bridgeDensity (d n : ℕ) (h : ℝ) (x y : EuclideanSpace ℝ (Fin d))
    (t : Fin n → ℝ) (z : BridgePoints d n) : ℝ :=
  bridgeChainDensity d n h x y t z / heatDensity d h (y-x)

lemma measurable_bridgeChainDensity {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ)
    {h : Ω → ℝ} {x y : Ω → EuclideanSpace ℝ (Fin d)}
    {t : Ω → Fin n → ℝ} {z : Ω → BridgePoints d n}
    (hh : Measurable h) (hx : Measurable x) (hy : Measurable y)
    (ht : Measurable t) (hz : Measurable z) :
    Measurable (fun ω => bridgeChainDensity d n (h ω) (x ω) (y ω) (t ω) (z ω)) := by
  induction n generalizing h x y with
  | zero => exact (measurable_heatDensity d).comp (hh.prodMk (hy.sub hx))
  | succ n ih =>
    exact ((measurable_heatDensity d).comp
      (((measurable_pi_apply 0).comp ht).prodMk (((measurable_pi_apply 0).comp hz).sub hx))).mul
      (ih (hh.sub ((measurable_pi_apply 0).comp ht)) ((measurable_pi_apply 0).comp hz) hy
        (by fun_prop) (by fun_prop))

lemma measurable_bridgeDensity {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ)
    {h : Ω → ℝ} {x y : Ω → EuclideanSpace ℝ (Fin d)}
    {t : Ω → Fin n → ℝ} {z : Ω → BridgePoints d n}
    (hh : Measurable h) (hx : Measurable x) (hy : Measurable y)
    (ht : Measurable t) (hz : Measurable z) :
    Measurable (fun ω => bridgeDensity d n (h ω) (x ω) (y ω) (t ω) (z ω)) :=
  (measurable_bridgeChainDensity d n hh hx hy ht hz).div
    ((measurable_heatDensity d).comp (hh.prodMk (hy.sub hx)))

lemma bridgeChainDensity_pos (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h)
    (z : BridgePoints d n) : 0 < bridgeChainDensity d n h x y t z := by
  induction n generalizing h x y with
  | zero => exact heatDensity_pos d hh _
  | succ n ih =>
    exact mul_pos (heatDensity_pos d (ht.2 0).1 _)
      (ih (sub_pos.mpr (ht.2 0).2) (z 0) y (orderedTimes_shift_tail ht) (Fin.tail z))

lemma bridgeDensity_pos (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h)
    (z : BridgePoints d n) : 0 < bridgeDensity d n h x y t z :=
  div_pos (bridgeChainDensity_pos d n hh x y ht z) (heatDensity_pos d hh _)

lemma bridgeDensity_zero (d : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) (t : Fin 0 → ℝ) (z : BridgePoints d 0) :
    bridgeDensity d 0 h x y t z = 1 := by
  exact div_self (heatDensity_pos d hh (y-x)).ne'

lemma bridgeDensity_succ (d n : ℕ) {h : ℝ} (x y : EuclideanSpace ℝ (Fin d))
    {t : Fin (n+1) → ℝ} (ht : t ∈ orderedTimes (n+1) h) (z : BridgePoints d (n+1)) :
    bridgeDensity d (n+1) h x y t z =
      (heatDensity d (t 0) (z 0-x) * heatDensity d (h-t 0) (y-z 0) /
        heatDensity d h (y-x)) *
      bridgeDensity d n (h-t 0) (z 0) y (fun i => t i.succ-t 0) (Fin.tail z) := by
  have hb : heatDensity d (h-t 0) (y-z 0) ≠ 0 :=
    (heatDensity_pos d (sub_pos.mpr (ht.2 0).2) _).ne'
  unfold bridgeDensity
  rw [bridgeChainDensity]
  field_simp

/-- The finite conditional-normal recursion has its actual heat-quotient density. -/
theorem bridgeRec_eq_withDensity (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) :
    (bridgeVectorLaw d n).map (bridgeRec n h x y t) =
      (volume : Measure (BridgePoints d n)).withDensity
        (fun z => ENNReal.ofReal (bridgeDensity d n h x y t z)) := by
  induction n generalizing h x y with
  | zero =>
    simp only [bridgeDensity_zero d hh, ENNReal.ofReal_one]
    change (bridgeVectorLaw d 0).map (fun _ => (Fin.elim0 : BridgePoints d 0)) =
      (volume : Measure (BridgePoints d 0)).withDensity 1
    rw [withDensity_one]
    rw [Measure.map_const, measure_univ, one_smul]
    exact (Measure.volume_pi_eq_dirac _).symm
  | succ n ih =>
    let E := EuclideanSpace ℝ (Fin d)
    let u := t 0
    let tt : Fin n → ℝ := fun i => t i.succ-u
    let p : E → ℝ≥0∞ := fun z => ENNReal.ofReal
      (heatDensity d u (z-x) * heatDensity d (h-u) (y-z) / heatDensity d h (y-x))
    let q : E → BridgePoints d n → ℝ≥0∞ := fun a z =>
      ENNReal.ofReal (bridgeDensity d n (h-u) a y tt z)
    let f : E → E := bridgeStep h u x y
    let g : E → BridgeVectorSeed d n → BridgePoints d n := fun a => bridgeRec n (h-u) a y tt
    have hf : Measurable f := measurable_bridgeStep measurable_const measurable_const
      measurable_const measurable_const measurable_id
    have hg : Measurable (fun z : E × BridgeVectorSeed d n => g z.1 z.2) :=
      measurable_bridgeRec n measurable_const measurable_fst measurable_const
        measurable_const measurable_snd
    have hp : Measurable p := by
      unfold p heatDensity Oracle.affineGaussianDensity
      fun_prop
    have hq : Measurable (fun z : E × BridgePoints d n => q z.1 z.2) :=
      (measurable_bridgeDensity d n measurable_const measurable_fst measurable_const
        measurable_const measurable_snd).ennreal_ofReal
    have hskew := map_sequential_withDensity (stdGaussian E) (bridgeVectorLaw d n)
      (volume : Measure E) (volume : Measure (BridgePoints d n))
      f g p q hf hg hp hq
      (bridgeStep_eq_withDensity_heat d (ht.2 0).1 (ht.2 0).2 x y)
      (fun a => ih (sub_pos.mpr (ht.2 0).2) a y (orderedTimes_shift_tail ht))
    let F : E × BridgeVectorSeed d n → E × BridgePoints d n :=
      fun z => (f z.1, g (f z.1) z.2)
    have hF : Measurable F :=
      (hf.comp measurable_fst).prodMk (hg.comp ((hf.comp measurable_fst).prodMk measurable_snd))
    let C : E × BridgePoints d n → BridgePoints d (n+1) := fun z => Fin.cons z.1 z.2
    have hC : Measurable C := by fun_prop
    have hrec : bridgeRec (n+1) h x y t =
        (C ∘ F) ∘ (fun z : BridgeVectorSeed d (n+1) => (z 0, Fin.tail z)) := by
      funext z
      rfl
    rw [hrec, ← Measure.map_map (hC.comp hF) (bridgeVector_head_tail_preserving d n).measurable,
      (bridgeVector_head_tail_preserving d n).map_eq, ← Measure.map_map hC hF, hskew]
    change ((volume : Measure (E × BridgePoints d n)).withDensity
      (fun z => p z.1 * q z.1 z.2)).map
      (fun z => (Fin.cons z.1 z.2 : BridgePoints d (n+1))) = _
    rw [map_finCons_withDensity n (fun z => p z.1 * q z.1 z.2)
      (by exact (hp.comp measurable_fst).mul hq)]
    congr 1
    funext z
    rw [← ENNReal.ofReal_mul]
    · congr 1
      exact (bridgeDensity_succ d n x y ht z).symm
    · exact (div_pos (mul_pos (heatDensity_pos d (ht.2 0).1 _)
        (heatDensity_pos d (sub_pos.mpr (ht.2 0).2) _)) (heatDensity_pos d hh _)).le

/-- Source-facing actual law, from exactly `n*d` independent scalar normals.
The fixed fallback disappears only because the times satisfy strict validity. -/
theorem gaussianBridge_density (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : BridgePoints d n)
    {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) :
    (bridgeNormalLaw d n).map (gaussianBridge d n h x y fallback t) =
      (volume : Measure (BridgePoints d n)).withDensity
        (fun z => ENNReal.ofReal (bridgeDensity d n h x y t z)) := by
  have hmap : gaussianBridge d n h x y fallback t =
      bridgeRec n h x y t ∘ bridgeVectorNormals := by
    funext g
    exact gaussianBridge_of_valid x y fallback g ⟨hh, ht⟩
  have hm : Measurable (bridgeRec n h x y t) :=
    measurable_bridgeRec n measurable_const measurable_const measurable_const
      measurable_const measurable_id
  rw [hmap, ← Measure.map_map hm (measurable_bridgeVectorNormals d n),
    (bridgeVectorNormals_preserving d n).map_eq]
  exact bridgeRec_eq_withDensity d n hh x y ht

/-- The heat quotient integrates to one, as a consequence of the actual map law. -/
theorem lintegral_bridgeDensity (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) :
    (∫⁻ z, ENNReal.ofReal (bridgeDensity d n h x y t z)
      ∂(volume : Measure (BridgePoints d n))) = 1 := by
  have he := congrArg (fun μ : Measure (BridgePoints d n) => μ Set.univ)
    (bridgeRec_eq_withDensity d n hh x y ht)
  have hm : Measurable (bridgeRec n h x y t) :=
    measurable_bridgeRec n measurable_const measurable_const measurable_const
      measurable_const measurable_id
  rw [Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at he
  exact he.symm

end SqrtDiffusion.Simulation
