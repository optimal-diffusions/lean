import SqrtDiffusion.Simulation.PhysicalTimeNestedRecord

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Joint measurability of the endpoint and shared nested statistic. No drift bound is needed. -/
theorem measurable_skeleton_pair (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) (m : ℕ)
    (t : Ω → ℝ) (leaf : Ω → E d) (q : Ω → Fin m → StepSeed d)
    (ht : Measurable t) (hl : Measurable leaf) (hq : Measurable q) :
    Measurable (fun ω =>
      ((skeleton d f eta alpha gamma (leaf ω) (t ω) (List.ofFn (q ω))).1,
       (skeleton d f eta alpha gamma (leaf ω) (t ω) (List.ofFn (q ω))).2.1)) := by
  have hV : Measurable (variance eta alpha) := by
    unfold variance
    split_ifs <;> fun_prop
  have hD : Measurable (damping alpha) := by unfold damping; fun_prop
  induction m generalizing t leaf with
  | zero =>
    simp only [List.ofFn_zero, skeleton]
    exact ((hg.comp ht).add (((hV.comp ht).sqrt).smul hl)).prodMk measurable_const
  | succ m ih =>
    let v : Ω → ℝ := fun ω => gaussianCoin ((q ω) 0).1
    let u : Ω → ℝ := fun ω => t ω * (1-(v ω)^2)
    have hv : Measurable v := measurable_gaussianCoin.comp ((measurable_pi_apply 0).comp hq).fst
    have hu : Measurable u := ht.mul (measurable_const.sub (hv.pow_const 2))
    have htail : Measurable (fun ω => fun i : Fin m => (q ω) i.succ) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hq
    have hi := ih u leaf (fun ω i => (q ω) i.succ) hu hl htail
    have hG : Measurable (fun ω => ((q ω) 0).2) := ((measurable_pi_apply 0).comp hq).snd
    have hquery := hf.comp (hu.prodMk hi.fst)
    have hscale : Measurable (fun ω => weightScale eta alpha (t ω) (u ω)) := by
      unfold weightScale
      exact ((measurable_const.mul ((ht.mul (ht.sub hu)).sqrt)).mul
        (hD.comp (ht.sub hu))).div ((hV.comp (ht.sub hu)).sqrt)
    have hw := hscale.mul (hquery.inner hG)
    have hout := ((hg.comp ht).add ((hD.comp (ht.sub hu)).smul
      (hi.fst.sub (hg.comp hu)))).add (((hV.comp (ht.sub hu)).sqrt).smul hG)
    simpa only [List.ofFn_succ, skeleton, referenceDraw, referenceMean,
      v, u, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.smul_apply', Pi.sub_apply, Function.comp_def, Function.uncurry_apply_pair] using
      hout.prodMk (measurable_const.add (hw.mul hi.snd))

attribute [local instance] Classical.propDecidable

theorem execute_output_eq (d m : ℕ) (f : ℝ → E d → E d) (eta alpha h : ℝ)
    (gamma : ℝ → E d) (q : Seed d m) :
    (execute d m f eta alpha h gamma q).2.1 =
      if (valid d h (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1) ∧
          gaussianCoin q.2.2.1 ≤ acceptance
            (skeleton d f eta alpha gamma q.2.1 h (List.ofFn q.1)).2.1
      then (skeleton d f eta alpha gamma q.2.1 h (List.ofFn q.1)).1
      else gamma h + Real.sqrt (variance eta alpha h) • q.2.2.2 := by
  classical
  unfold execute localStep
  split_ifs <;> simp_all

/-- The actual output, including its independent fallback and guards, is measurable. -/
theorem measurable_execute_output (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha h : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    Measurable (fun q : Seed d m => (execute d m f eta alpha h gamma q).2.1) := by
  have hr := measurable_skeleton_pair f hf eta alpha gamma hg m
    (fun _ : Seed d m => h) (fun q => q.2.1) Prod.fst
    measurable_const measurable_snd.fst measurable_fst
  have hguard : MeasurableSet {q : Seed d m |
      valid d h (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1} :=
    (OneCoin.measurableSet_valid m (fun _ => h) Prod.fst measurable_const measurable_fst).inter
      (measurableSet_gaussianCoinValid.preimage measurable_snd.snd.fst)
  have ha : Measurable (fun q : Seed d m => acceptance
      (skeleton d f eta alpha gamma q.2.1 h (List.ofFn q.1)).2.1) :=
    measurable_const.min (measurable_const.max (hr.snd.sub_const (1/2)))
  have hc := measurable_gaussianCoin.comp (measurable_snd.snd.fst :
    Measurable (fun q : Seed d m => q.2.2.1))
  simp_rw [execute_output_eq]
  exact Measurable.ite (hguard.inter (measurableSet_le hc ha)) hr.fst
    (measurable_const.add (measurable_snd.snd.snd.const_smul
      (Real.sqrt (variance eta alpha h))))

/-- Actual one-coin physical-time output law; no approximation assertion. -/
def outputLaw (d m : ℕ) (f : ℝ → E d → E d) (eta alpha h : ℝ)
    (gamma : ℝ → E d) : Measure (E d) :=
  (seedLaw d m).map (fun q => (execute d m f eta alpha h gamma q).2.1)

theorem isProbabilityMeasure_outputLaw (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha h : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    IsProbabilityMeasure (outputLaw d m f eta alpha h gamma) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_execute_output d m f hf eta alpha h gamma hg).aemeasurable).mpr inferInstance

end SqrtDiffusion.Simulation.PhysicalTime
