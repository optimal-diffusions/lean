import SqrtDiffusion.Diffusion.DyadicMesh
import SqrtDiffusion.Diffusion.BrownianSpatialPath
import Mathlib.Topology.Order.Lattice
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Actual maximal dyadic path increments and vanishing bad events

Only continuity and actual measurable path maps are used. No path moment,
modulus certificate or probability convergence hypothesis is supplied.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Filter Brownian
open scoped Topology NNReal ENNReal
variable {ι : Type*} [Fintype ι] {a b : ℝ}

/-- The finite maximum of actual adjacent state-increment norms. -/
def dyadicPathMaxIncrement (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (w : VectorPath a b ι) : ℝ :=
  (Finset.univ.sup (fun k : Fin (2^n) =>
    ‖w (dyadicMeshTime s t hst n k.succ)-w (dyadicMeshTime s t hst n k.castSucc)‖₊) : ℝ≥0)

theorem dyadicPathMaxIncrement_nonneg (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (w : VectorPath a b ι) : 0 ≤ dyadicPathMaxIncrement s t hst n w := NNReal.coe_nonneg _

theorem norm_dyadicPathIncrement_le (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (w : VectorPath a b ι) (k : Fin (2^n)) :
    ‖w (dyadicMeshTime s t hst n k.succ)-w (dyadicMeshTime s t hst n k.castSucc)‖ ≤
      dyadicPathMaxIncrement s t hst n w := by
  exact_mod_cast Finset.le_sup (f := fun j : Fin (2^n) =>
    ‖w (dyadicMeshTime s t hst n j.succ)-w (dyadicMeshTime s t hst n j.castSucc)‖₊) (Finset.mem_univ k)

theorem dyadicPathMaxIncrement_le (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (w : VectorPath a b ι) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ k : Fin (2^n),
      ‖w (dyadicMeshTime s t hst n k.succ)-w (dyadicMeshTime s t hst n k.castSucc)‖ ≤ ε) :
    dyadicPathMaxIncrement s t hst n w ≤ ε := by
  have hs : Finset.univ.sup (fun k : Fin (2^n) =>
      ‖w (dyadicMeshTime s t hst n k.succ)-w (dyadicMeshTime s t hst n k.castSucc)‖₊) ≤
        (⟨ε,hε⟩ : ℝ≥0) := Finset.sup_le (fun k _ => by exact_mod_cast hb k)
  exact_mod_cast hs

/-- The finite maximum is a continuous functional of the genuine continuous path. -/
theorem continuous_dyadicPathMaxIncrement (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    Continuous (dyadicPathMaxIncrement (ι := ι) s t hst n) := by
  have hh : Continuous (fun w : VectorPath a b ι => Finset.univ.sup (fun k : Fin (2^n) =>
      ‖w (dyadicMeshTime s t hst n k.succ)-w (dyadicMeshTime s t hst n k.castSucc)‖₊)) :=
    Continuous.finset_sup_apply (fun k _ =>
      ((continuous_eval_const _).sub (continuous_eval_const _)).nnnorm)
  exact continuous_subtype_val.comp hh

/-- Compact path continuity controls every cell simultaneously as the mesh shrinks. -/
theorem tendsto_dyadicPathMaxIncrement (s t : Icc a b) (hst : s ≤ t)
    (w : VectorPath a b ι) : Tendsto (fun n => dyadicPathMaxIncrement s t hst n w) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hu : UniformContinuous w := CompactSpace.uniformContinuous_of_continuous w.continuous
  obtain ⟨δ,hδ,hbound⟩ := (Metric.uniformContinuous_iff_le (f := fun u : Icc a b => w u)).mp hu
    (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (tendsto_dyadicMeshWidth s.val t.val) δ hδ
  refine ⟨N,?_⟩
  intro n hn
  have hw : dyadicMeshWidth s.val t.val n ≤ δ := by
    have hh := hN n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (dyadicMeshWidth_nonneg hst n)] at hh
    exact hh.le
  have hm : dyadicPathMaxIncrement s t hst n w ≤ ε/2 := by
    apply dyadicPathMaxIncrement_le s t hst n w (by positivity)
    intro k
    have hd : dist (dyadicMeshTime s t hst n k.succ) (dyadicMeshTime s t hst n k.castSucc) ≤ δ := by
      change |dyadicMeshPoint s.val t.val n (k.val+1)-dyadicMeshPoint s.val t.val n k.val| ≤ δ
      rw [dyadicMeshPoint_succ_sub,abs_of_nonneg (dyadicMeshWidth_nonneg hst n)]
      exact hw
    simpa only [dist_eq_norm] using hbound hd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (dyadicPathMaxIncrement_nonneg s t hst n w)]
  linarith

/-- Pointwise eventual absence of the actual bad maximum makes its finite mass vanish. -/
theorem tendsto_measure_dyadicPathMaxIncrement (μ : Measure (VectorPath a b ι)) [IsFiniteMeasure μ]
    (s t : Icc a b) (hst : s ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => μ {w | δ < dyadicPathMaxIncrement s t hst n w}) atTop (𝓝 0) := by
  have hconv : TendstoInMeasure μ (fun n => dyadicPathMaxIncrement s t hst n) atTop
      (fun _ => (0:ℝ)) := tendstoInMeasure_of_tendsto_ae
    (fun n => (continuous_dyadicPathMaxIncrement s t hst n).measurable.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun w => tendsto_dyadicPathMaxIncrement s t hst w))
  have htail := tendstoInMeasure_iff_norm.mp hconv δ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : ℕ => (0:ℝ≥0∞)) tendsto_const_nhds htail (fun _ => bot_le)
  intro n
  apply measure_mono
  intro w hw
  simpa only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs] using
    (show δ ≤ |dyadicPathMaxIncrement s t hst n w| from hw.le.trans (le_abs_self _))

end SqrtDiffusion.Diffusion
