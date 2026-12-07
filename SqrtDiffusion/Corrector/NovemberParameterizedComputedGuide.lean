import SqrtDiffusion.Corrector.NovemberExecutableGuide

/-! Joint measurability of the finite stored predictor and its computed
physical guide, including arbitrary measurable dependence on the attained
history and on previously drawn tapes. No measurability oracle for the
computed guide is assumed. -/

open MeasureTheory Set SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Corrector.RemainingDrift
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {L ι : Type} [MeasurableSpace L] [Fintype ι] {r : ℕ}
local notation "E" => EuclideanSpace ℝ ι
variable (m : NodalMesh r) (z c : L → EuclideanSpace ℝ ι)
  (O : L → ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (hz : Measurable z) (hc : Measurable c)
  (hO : ∀ k, Measurable (fun p : L × EuclideanSpace ℝ ι => O p.1 k p.2))

include hc hO in
private theorem measurable_nodalDatum (prev : L → ℕ → E) (hp : ∀ k, Measurable (fun l => prev l k)) (k : ℕ) :
    Measurable (fun l => datum m (c l) (O l) (prev l) k) := by
  by_cases hk : k=0
  · simp only [datum,hk,ite_true]; exact measurable_const
  · simp only [datum,hk,ite_false]
    exact ((hO k).comp (measurable_id.prodMk (hp k))).sub ((measurable_const (a := Real.exp (m.time k))).smul hc)

private theorem measurable_nodalEuler {L' : Type} [MeasurableSpace L'] (x v : L' → E)
    (a : L' → ℝ) (hx : Measurable x) (hv : Measurable v) (ha : Measurable a) :
    Measurable (fun l => euler (x l) (v l) (a l)) :=
  hx.add (((Real.measurable_exp.comp ha).sub measurable_const).smul hv)

include hz hc hO in
/-- Each full, adaptively queried stored coordinate is Borel in the history/seed label. -/
theorem measurable_computedHistory (i k : ℕ) :
    Measurable (fun l => history m (z l) (c l) (O l) i k) := by
  induction i generalizing k with
  | zero => exact hz
  | succ i ih =>
    by_cases hk : k=i+1
    · subst k
      simp only [history,Function.update_self]
      have he (v : ℝ) := measurable_nodalEuler z c (fun _ => v) hz hc measurable_const
      by_cases hi : i<m.startup
      · simp only [hi,ite_true]; exact he _
      · simp only [hi,ite_false]
        apply ((he _).add ((ih i).sub (he _))).add
        apply (measurable_const (a := m.time (i+1)-m.time i)).smul
        apply Finset.measurable_sum
        intro j _
        exact (measurable_const (a := m.primitive j)).smul (measurable_nodalDatum m c O hc hO _ ih (m.stencil i j))
    · simpa only [history,Function.update_of_ne hk] using ih k

omit [Fintype ι] in
private theorem measurable_glue_label (clock : ℕ → ℝ) (cell : L → ℕ → ℝ → E)
    (initial : L → E) (hi : Measurable initial)
    (hj : ∀ j, Measurable (fun q : L × ℝ => cell q.1 j q.2)) (N : ℕ) :
    Measurable (fun q : L × ℝ => glue clock (cell q.1) (initial q.1) N q.2) := by
  induction N with
  | zero => exact hi.comp measurable_fst
  | succ i ih => exact ih.ite (measurable_snd measurableSet_Iic) (hj i)

include hz hc hO in
/-- The within-cell predictable trajectory and its velocity are jointly Borel
in the *same* arbitrary program history and elapsed time. -/
theorem measurable_computedCellFields (w : CellWeights m)
    (hw : ∀ j,Continuous (w.weight j)) (i : ℕ) :
    Measurable (fun q : L × ℝ => causalPoint m w (z q.1) (c q.1) (O q.1) i q.2) ∧
    Measurable (fun q : L × ℝ => causalVelocity m w (z q.1) (c q.1) (O q.1) i q.2) := by
  have he := measurable_nodalEuler (fun q : L × ℝ => z q.1) (fun q => c q.1) Prod.snd
    (hz.comp measurable_fst) (hc.comp measurable_fst) measurable_snd
  have hev : Measurable (fun q : L × ℝ => Real.exp q.2 • c q.1) :=
    (Real.measurable_exp.comp measurable_snd).smul (hc.comp measurable_fst)
  by_cases hi : i<m.startup
  · simpa only [causalPoint,causalVelocity,hi,ite_true] using And.intro he hev
  · simp only [causalPoint,causalVelocity,hi,ite_false,cellPosition,cellVelocity]
    have hh := measurable_computedHistory m z c O hz hc hO
    have hp : Measurable (fun q : L × ℝ => position m (z q.1) (c q.1) (O q.1) i) :=
      (hh i i).comp measurable_fst
    have h0 : Measurable (fun q : L × ℝ => euler (z q.1) (c q.1) (m.time i)) := (measurable_nodalEuler z c (fun _ => m.time i) hz hc measurable_const).comp
      (measurable_fst (α := L) (β := ℝ))
    have hd (j : Fin (r+1)) : Measurable (fun q : L × ℝ =>
        datum m (c q.1) (O q.1) (history m (z q.1) (c q.1) (O q.1) i) (m.stencil i j)) := (measurable_nodalDatum m c O hc hO _ (hh i) (m.stencil i j)).comp
      (measurable_fst (α := L) (β := ℝ))
    have ht : Measurable (fun q : L × ℝ => (q.2-m.time i)/(m.time (i+1)-m.time i)) :=
      (measurable_snd.sub measurable_const).div_const _
    constructor
    · apply (he.add (hp.sub h0)).add
      apply (measurable_const (a := m.time (i+1)-m.time i)).smul
      apply Finset.measurable_sum
      intro j _
      have hj : Continuous (w.antiderivative j) := continuous_iff_continuousAt.mpr
        (fun u => (w.deriv j u).continuousAt)
      exact (hj.measurable.comp ht).smul (hd j)
    · apply hev.add
      apply Finset.measurable_sum
      intro j _
      exact ((hw j).measurable.comp ht).smul (hd j)

include hz hc hO in
/-- Joint measurability of forcing and guide, not merely fixed-history Borel slices. -/
theorem measurable_computedGuideFields (w : CellWeights m)
    (hw : ∀ j,Continuous (w.weight j)) (N : ℕ) (η : ℝ) :
    Measurable (fun q : L × ℝ => computedGuideMean m w (z q.1) (c q.1) (O q.1) N η q.2) ∧
    Measurable (fun q : L × ℝ => computedGuideForce m w (z q.1) (c q.1) (O q.1) N η q.2) := by
  have hj := measurable_computedCellFields m z c O hz hc hO w hw
  let parent := fun q : L × ℝ => (q.1,lag η q.2)
  have hLag : Measurable (fun q : L × ℝ => lag η q.2) := measurable_const.mul measurable_snd
  have hm : Measurable parent := measurable_fst.prodMk hLag
  have hp := (measurable_glue_label m.time (fun l => causalPoint m w (z l) (c l) (O l)) z hz
    (fun i => (hj i).1) N).comp hm
  have hv := (measurable_glue_label m.time (fun l => causalVelocity m w (z l) (c l) (O l))
    (fun _ => 0) measurable_const (fun i => (hj i).2) N).comp hm
  have hcache : Measurable (fun q : L × ℝ => c q.1) := hc.comp measurable_fst
  have hini : Measurable (fun q : L × ℝ => z q.1) := hz.comp measurable_fst
  have he := measurable_nodalEuler _ _ _ hini hcache hLag
  have hneg : Measurable (fun q : L × ℝ => Real.exp (-η*q.2)) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_snd)
  have hExp : Measurable (fun q : L × ℝ => Real.exp q.2) := Real.measurable_exp.comp measurable_snd
  constructor
  · exact ((hneg.smul hini).add ((hExp.sub hneg).smul hcache)).add (hneg.smul (hp.sub he))
  · have hscale : Measurable (fun q : L × ℝ => scale η q.2) :=
      Real.measurable_exp.comp (measurable_const.mul measurable_snd)
    exact ((measurable_const.mul hExp).smul hcache).add
      ((measurable_const.mul hscale.inv).smul (hv.sub ((Real.measurable_exp.comp hLag).smul hcache)))

end SqrtDiffusion.Corrector.November
