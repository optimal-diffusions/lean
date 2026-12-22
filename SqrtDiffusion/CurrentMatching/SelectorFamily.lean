import DiffusionLower.Companion.ProgramLeafMeasurability
import SqrtDiffusion.Algorithm.DigestionPaidRows

/-! Joint arbitrary-reply measurability of the current sampler's literal
one-cache covariance selector, before fixing a score field. -/
noncomputable section
open MeasureTheory
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Algorithm.UniformDyadicSelector SqrtDiffusion.Algorithm.Digestion
namespace SqrtDiffusion.CurrentMatching
open DiffusionLower.Companion
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "E" => EuclideanSpace ℝ (Fin d)
set_option maxHeartbeats 800000

/-- Every partial execution of one squared probe exposes a measurable next
physical query and measurable completion data for arbitrary raw replies. -/
theorem paidProbeSq_family {s a : Ω → ℝ} {z cache g : Ω → E}
    (hs : Measurable s) (ha : Measurable a) (hz : Measurable z)
    (hc : Measurable cache) (hg : Measurable g) :
    ProgramMeasurability.FamilyMeasurable (fun w => paidProbeSq (s w) (a w) (z w) (cache w) (g w)) 0 := by
  have hb : Measurable (fun w => Real.sqrt (1+a w)) := (measurable_const.add ha).sqrt
  have hq := measurable_scoreQuery (hs.add hb.log)
    (hb.inv.smul ((hz.add (ha.smul hc)).add (ha.sqrt.smul hg)))
  exact ProgramMeasurability.map _ _ 0 0 (ProgramMeasurability.normalizedAsk hq)
    ((((hb.comp measurable_fst).inv.smul measurable_snd).sub
      (hc.comp measurable_fst)).norm.pow_const 2)

/-- The entire finite bank retains arbitrary-reply measurability, jointly in
all numerical inputs, its cache, and the externally sampled probe vectors. -/
theorem paidProbeSum_family {q : ℕ} {s a : Ω → ℝ} {z cache : Ω → E}
    {g : Ω → Fin q → E} (hs : Measurable s) (ha : Measurable a)
    (hz : Measurable z) (hc : Measurable cache) (hg : Measurable g) :
    ProgramMeasurability.FamilyMeasurable (fun w => paidProbeSum (s w) (a w) (z w) (cache w) (List.ofFn (g w))) 0 := by
  induction q with
  | zero => simpa only [List.ofFn_zero,paidProbeSum] using ProgramMeasurability.done (d:=d) (X:=ℝ) 0 measurable_const
  | succ q ih =>
    have htail : Measurable (fun w (i : Fin q) => g w i.succ) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hg
    have hp := paidProbeSq_family hs ha hz hc ((measurable_pi_apply 0).comp hg)
    have hrest := (ih htail).precomp (measurable_fst : Measurable (Prod.fst : Ω × ℝ → Ω))
    simpa only [List.ofFn_succ,paidProbeSum,Function.comp_apply] using
      ProgramMeasurability.bind _ _ 0 0 hp (ProgramMeasurability.map _ (fun a : (Ω × ℝ) × ℝ => a.1.2+a.2) 0 0 hrest
        (measurable_fst.snd.add measurable_snd))

/-- The literal fixed-precision selector, including the forced-fine branch
and cache reuse, is measurable after every finite arbitrary reply prefix. -/
theorem fixedPaidSelectorAt_family {N J i q : ℕ} (hi : i < N) (hf a σ : ℝ)
    {s : Ω → ℝ} {z : Ω → E} {g : Ω → Fin q → E}
    (hs : Measurable s) (hz : Measurable z) (hg : Measurable g) :
    ProgramMeasurability.FamilyMeasurable (fun w => fixedPaidSelectorAt (J:=J) hi hf a σ (s w) (z w) (g w)) (0,0) := by
  have hcache := ProgramMeasurability.normalizedAsk (measurable_scoreQuery hs hz)
  unfold fixedPaidSelectorAt
  refine ProgramMeasurability.bind _ (fun w : Ω × E =>
    if capacity J i hi = 0 then .done ((0 : Level J),w.2) else
      (paidProbeSum (s w.1) a (z w.1) w.2 (List.ofFn (g w.1))).map fun ss =>
        (⟨chooseLevel J i hi hf σ (Real.sqrt (ss/((q:ℝ)*a))),
          Nat.lt_succ_of_le (chooseLevel_valid hi hf σ _).1.1⟩,w.2))
    0 (0,0) hcache ?_
  by_cases hcap : capacity J i hi = 0
  · simp only [hcap,ite_true]
    exact ProgramMeasurability.done (0,0) (measurable_const.prodMk measurable_snd)
  · simp only [hcap,ite_false]
    have hp := paidProbeSum_family (a:=fun _ : Ω × E => a) (hs.comp measurable_fst) measurable_const
      (hz.comp measurable_fst) measurable_snd (hg.comp measurable_fst)
    have hF : Measurable (fun b : (Ω × E) × ℝ => Real.sqrt (b.2/((q:ℝ)*a))) :=
      (measurable_snd.div_const _).sqrt
    have hchoice : Measurable (fun b : (Ω × E) × ℝ =>
        (⟨chooseLevel J i hi hf σ (Real.sqrt (b.2/((q:ℝ)*a))),
          Nat.lt_succ_of_le (chooseLevel_valid hi hf σ _).1.1⟩ : Level J)) := by
      apply measurable_to_countable'
      intro j
      have h := ((measurable_choice (J:=J) hi hf σ).comp hF) (measurableSet_singleton j.val)
      convert h using 1
      ext b
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Fin.ext_iff,Function.comp_apply]
    exact ProgramMeasurability.map _ _ 0 (0,0) hp (hchoice.prodMk measurable_fst.snd)

end SqrtDiffusion.CurrentMatching
