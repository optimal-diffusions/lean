import SqrtDiffusion.Diffusion.CanonicalStoppingPrefix
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Measure.Continuity

/-! Actual first spatial exits on the canonical continuous-path carrier.
The closed hit set supplies its minimum, prefix supnorms supply raw stopping
measurability, and finite full-path norms supply exhaustion without moments. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

omit [MeasurableSpace H] in
private theorem spatialHitSet_compact (_hab : a≤b) (R : ℝ) (omega : H × VectorPath a b ι) :
    IsCompact {t : Icc a b | R≤‖omega.2 t‖} :=
  (isClosed_le continuous_const omega.2.continuous.norm).isCompact

/-- The actual earliest closed spatial-threshold hit, or infinity when the
full continuous path never reaches the threshold. No exit witness is supplied. -/
def canonicalSpatialExit (hab : a≤b) (R : ℝ) (omega : H × VectorPath a b ι) : WithTop (Icc a b) := by
  classical
  exact if hs : ({t : Icc a b | R≤‖omega.2 t‖} : Set (Icc a b)).Nonempty then
    (Classical.choose ((spatialHitSet_compact hab R omega).exists_isLeast hs) : Icc a b)
  else ⊤

omit [MeasurableSpace H] in
private theorem spatialExit_le_iff_exists (hab : a≤b) (R : ℝ)
    (t : Icc a b) (omega : H × VectorPath a b ι) :
    canonicalSpatialExit hab R omega≤(t : WithTop (Icc a b)) ↔
      ∃ r : Icc a b,r≤t ∧ R≤‖omega.2 r‖ := by
  unfold canonicalSpatialExit
  split_ifs with hs
  · rw [WithTop.coe_le_coe]
    have hleast := Classical.choose_spec ((spatialHitSet_compact hab R omega).exists_isLeast hs)
    constructor
    · intro ht
      exact ⟨_,ht,hleast.1⟩
    · rintro ⟨r,hrt,hr⟩
      exact (hleast.2 hr).trans hrt
  · constructor
    · intro ht
      exact False.elim ((not_le_of_gt (WithTop.coe_lt_top t)) ht)
    · rintro ⟨r,_hr,hr⟩
      exact False.elim (hs ⟨r,hr⟩)

omit [MeasurableSpace H] in
/-- An exit has occurred by t exactly when the actual prefix supnorm reaches
the threshold, including a hit at the initial or final endpoint. -/
theorem canonicalSpatialExit_le_iff (hab : a≤b) {R : ℝ} (hR : 0<R)
    (t : Icc a b) (omega : H × VectorPath a b ι) :
    canonicalSpatialExit hab R omega≤(t : WithTop (Icc a b)) ↔
      R≤‖vectorPast (a := a) t.property.2 omega.2‖ := by
  rw [spatialExit_le_iff_exists]
  constructor
  · rintro ⟨r,hrt,hr⟩
    exact hr.trans ((vectorPast (a := a) t.property.2 omega.2).norm_coe_le_norm ⟨r.val,r.property.1,hrt⟩)
  · intro hn
    by_contra hnot
    have hall : ∀ r : Icc a t.val,‖vectorPast (a := a) t.property.2 omega.2 r‖<R := by
      intro r
      exact not_le.mp (fun hr => hnot ⟨⟨r.val,r.property.1,r.property.2.trans t.property.2⟩,r.property.2,hr⟩)
    exact not_lt_of_ge hn (((vectorPast (a := a) t.property.2 omega.2).norm_lt_iff hR).mpr hall)

/-- The actual closed spatial exit is a stopping time in the unchanged raw
canonical prefix filtration. No filtration completion is required. -/
theorem isStoppingTime_canonicalSpatialExit (hab : a≤b) {R : ℝ} (hR : 0<R) :
    IsStoppingTime (brownianHistoryFiltration (H := H) (ι := ι) hab) (canonicalSpatialExit hab R) := by
  intro t
  let : MeasurableSpace (H × VectorPath a b ι) := brownianHistoryFiltration hab t
  have hm : Measurable[brownianHistoryFiltration hab t]
      (fun omega : H × VectorPath a b ι => vectorPast (a := a) t.property.2 omega.2) :=
    measurable_snd.comp (measurable_prefixObservation_at (H := H) (ι := ι) hab t)
  have hs : MeasurableSet[brownianHistoryFiltration hab t]
      {omega : H × VectorPath a b ι | R≤‖vectorPast (a := a) t.property.2 omega.2‖} :=
    measurableSet_le measurable_const hm.norm
  convert hs using 1
  ext omega
  exact canonicalSpatialExit_le_iff hab hR t omega

omit [MeasurableSpace H] in
/-- Strictly before the actual exit the coordinate is inside the actual ball. -/
theorem canonicalSpatialExit_before (hab : a≤b) {R : ℝ} (hR : 0<R)
    (t : Icc a b) (omega : H × VectorPath a b ι)
    (ht : (t : WithTop (Icc a b))<canonicalSpatialExit hab R omega) : ‖omega.2 t‖<R := by
  apply not_le.mp
  intro hn
  have hp := hn.trans ((vectorPast (a := a) t.property.2 omega.2).norm_coe_le_norm ⟨t.val,t.property.1,le_rfl⟩)
  exact not_le_of_gt ht ((canonicalSpatialExit_le_iff hab hR t omega).mpr hp)

omit [MeasurableSpace H] in
/-- No exit occurs exactly when the finite full-path supnorm is below R. -/
theorem canonicalSpatialExit_top_iff (hab : a≤b) {R : ℝ} (hR : 0<R)
    (omega : H × VectorPath a b ι) : canonicalSpatialExit hab R omega=⊤ ↔ ‖omega.2‖<R := by
  unfold canonicalSpatialExit
  split_ifs with hs
  · have hleast := Classical.choose_spec ((spatialHitSet_compact hab R omega).exists_isLeast hs)
    constructor
    · intro h
      exact False.elim (WithTop.coe_ne_top h)
    · intro hn
      exact False.elim (not_lt_of_ge (hleast.1.trans (omega.2.norm_coe_le_norm _)) hn)
  · constructor
    · intro _
      apply (omega.2.norm_lt_iff hR).mpr
      intro t
      exact not_le.mp (fun ht => hs ⟨t,ht⟩)
    · intro _
      rfl

omit [MeasurableSpace H] in
/-- Actual spatial exits exhaust every continuous full path pointwise, with no
integrability or probabilistic nonexplosion hypothesis. -/
theorem canonicalSpatialExit_eventually_top (hab : a≤b) (omega : H × VectorPath a b ι) :
    ∀ᶠ n : ℕ in atTop,canonicalSpatialExit hab ((n : ℝ)+1) omega=⊤ := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖omega.2‖
  apply eventually_atTop.mpr
  refine ⟨N,fun n hn => ?_⟩
  apply (canonicalSpatialExit_top_iff hab (by positivity) omega).mpr
  have hNn : (N : ℝ)≤n := by exact_mod_cast hn
  linarith

/-- Finite measures see the actual exit probabilities vanish. The conclusion
is derived from finite path norms, with no source moment or explosion bound. -/
theorem tendsto_measure_canonicalSpatialExit_ne_top (hab : a≤b)
    (Q : Measure (H × VectorPath a b ι)) [IsFiniteMeasure Q] :
    Tendsto (fun n : ℕ => Q {omega | canonicalSpatialExit hab ((n : ℝ)+1) omega≠⊤}) atTop (𝓝 0) := by
  let A : ℕ → Set (H × VectorPath a b ι) := fun n => {omega | (n : ℝ)+1≤‖omega.2‖}
  have hA n : MeasurableSet (A n) := measurableSet_le measurable_const measurable_snd.norm
  have hmono : Antitone A := by
    intro n m hnm omega homega
    dsimp [A] at homega ⊢
    have hnm' : (n : ℝ)≤m := by exact_mod_cast hnm
    linarith
  have hnull : ⋂ n,A n=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro omega homega
    obtain ⟨N,hN⟩ := exists_nat_gt ‖omega.2‖
    have h := mem_iInter.mp homega N
    dsimp [A] at h
    linarith
  have ht := tendsto_measure_iInter_atTop (fun n => (hA n).nullMeasurableSet) hmono
    (by exact ⟨0,measure_ne_top Q _⟩)
  rw [hnull,measure_empty] at ht
  convert ht using 1
  funext n
  congr 1
  ext omega
  have hn : 0<(n : ℝ)+1 := by positivity
  simp only [mem_ofPred_eq,A,ne_eq,canonicalSpatialExit_top_iff hab hn,not_lt]

end SqrtDiffusion.Diffusion
