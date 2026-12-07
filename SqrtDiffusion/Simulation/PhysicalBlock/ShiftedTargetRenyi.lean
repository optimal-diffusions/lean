import SqrtDiffusion.Simulation.PhysicalBlock.ForwardShift

/-! A physical forward target on an absolute-time block satisfies the actual
recentered sampler bound. Only the drift bound on that block is required. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin (E)

/-- Shift, recenter and localize the independent target equation. The output on
the right remains the original uncut, guarded physical sampler. -/
theorem shiftedTarget_to_output_renyi_bound (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hb : 0 ≤ beta) (hp : 2 ≤ p)
    {eta alpha a delta : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha) (hdelta : 0 < delta)
    (hfb : ∀ u ∈ Icc a (a+delta), ∀ z, ‖f u z‖ ≤ beta)
    (gamma : ℝ → E d) (hg : Measurable gamma) (x : E d)
    (hsmall : momentFactor eta delta beta p ≤ 1/5)
    (hs : 2*beta^2*delta/eta ≤ 1/128)
    (r : ℝ → E d → ℝ) (hr : Measurable (Function.uncurry r))
    (hri : ∀ t ∈ Ioc a (a+delta), Integrable (r t) volume)
    (hrb : ∀ t ∈ Ioc a (a+delta), (∫ z, |r t z|) ≤ 1)
    (heq : ∀ t ∈ Ioc a (a+delta), ∀ᵐ y ∂(volume : Measure (E d)),
      r t y = referenceDensity d eta alpha gamma a t x y +
        physicalForwardOperator d eta alpha gamma f r a t y)
    (P : Measure (E d)) [IsProbabilityMeasure P]
    (hpositive : ∀ᵐ y ∂(volume : Measure (E d)), 0 ≤ r (a+delta) y)
    (hmass : (∫ y, r (a+delta) y) = 1)
    (hTarget : P = (volume : Measure (E d)).withDensity (fun y => ENNReal.ofReal (r (a+delta) y))) :
    let S := outputLaw d m (fun u y => f (a+u) y) eta alpha delta (blockGuide d alpha gamma a x)
    P ≪ S ∧ Integrable (fun y => ((P.rnDeriv S y).toReal)^2) S ∧
      Real.log (∫ y, ((P.rnDeriv S y).toReal)^2 ∂S) ≤ 8*(1/4:ℝ)^m+8*(2:ℝ)^(-p-2) := by
  let F := fun u y => f (a+u) y
  let fc := physCut d delta (fun _ : Unit => F) ()
  let G := blockGuide d alpha gamma a x
  let R := fun u y => r (a+u) y
  have hF : Measurable (Function.uncurry F) :=
    hf.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hFF : Measurable (fun q : (Unit × ℝ) × E d => F q.1.2 q.2) :=
    hF.comp (measurable_fst.snd.prodMk measurable_snd)
  have hfc : Measurable (Function.uncurry fc) :=
    measurable_physCut_comp d delta (f := fun _ : Unit => F) hFF
      (l := fun _ : ℝ × E d => ()) (u := Prod.fst) (x := Prod.snd)
      measurable_const measurable_fst measurable_snd
  have hfcB : ∀ u z, ‖fc u z‖ ≤ beta := by
    apply norm_physCut_le hdelta.le (fun _ : Unit => F) ()
    intro u hu z
    exact hfb (a+u) ⟨by linarith [hu.1],by linarith [hu.2]⟩ z
  have hfcEq : ∀ u ∈ Icc (0:ℝ) delta, ∀ y, fc u y = F u y := by
    intro u hu y
    exact physCut_of_mem (fun _ : Unit => F) () y hu
  have hG : Measurable G := measurable_blockGuide_time d alpha hg a x
  have hR : Measurable (Function.uncurry R) :=
    hr.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have htime (t : ℝ) (ht : t ∈ Ioc (0:ℝ) delta) : a+t ∈ Ioc a (a+delta) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hEq : ∀ t ∈ Ioc (0:ℝ) delta, ∀ᵐ y ∂(volume : Measure (E d)),
      R t y = referenceDensity d eta alpha G 0 t (G 0) y +
        physicalForwardOperator d eta alpha G fc R 0 t y := by
    intro t ht
    filter_upwards [heq (a+t) (htime t ht)] with y hy
    have hd : referenceDensity d eta alpha G 0 t (G 0) y =
        referenceDensity d eta alpha gamma a (a+t) x y := by
      dsimp [G]
      rw [blockGuide_zero,referenceDensity_blockGuide,add_zero]
    have ho : physicalForwardOperator d eta alpha G fc R 0 t y =
        physicalForwardOperator d eta alpha gamma f r a (a+t) y := by
      rw [physicalForwardOperator_congr d eta alpha G fc F R 0 t y
        (fun u hu z => hfcEq u ⟨hu.1.le,hu.2.le.trans ht.2⟩ z)]
      dsimp [G,F,R]
      rw [physicalForwardOperator_blockGuide,add_zero]
    rw [hd,ho]
    exact hy
  have hout : outputLaw d m fc eta alpha delta G = outputLaw d m F eta alpha delta G :=
    outputLaw_congr d m fc F eta alpha delta G
      (fun u hu y => hfcEq u ⟨hu.1.le,hu.2.le⟩ y)
  have hbnd := physicalTarget_to_output_renyi_bound d m fc hfc beta p hb hp hfcB
    heta halpha hdelta G hG hsmall hs R hR
    (fun t ht => hri (a+t) (htime t ht))
    (fun t ht => hrb (a+t) (htime t ht)) hEq P hpositive hmass hTarget
  rw [hout] at hbnd
  exact hbnd

end SqrtDiffusion.Simulation.PhysicalTime
