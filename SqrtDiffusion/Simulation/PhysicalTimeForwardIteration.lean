import SqrtDiffusion.Simulation.PhysicalTimeForwardIntegrability

/-!
# Finite physical forward coefficients and their literal L1 bounds

Reconstructed after the 2026-10-17 workspace reset from the published physical
forward operator. The independent statement review is recorded separately.
These are positive-time density statements; the zero-time law is Dirac.
No target-equals-series premise, smallness gate, or global drift bound is used.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- The literal nested physical forward integral is jointly measurable in its
terminal time and position. No integrability convention is used in this
measurability statement; all quantitative applications prove integrability. -/
theorem measurable_physicalForwardOperator (d : ℕ) (eta alpha s : ℝ)
    (gamma : ℝ → E d) (f : ℝ → E d → E d)
    (hg : Measurable gamma) (hf : Measurable (Function.uncurry f))
    (p : ℝ → E d → ℝ) (hp : Measurable (Function.uncurry p)) :
    Measurable (fun q : ℝ × E d =>
      physicalForwardOperator d eta alpha gamma f p s q.1 q.2) := by
  have hm : Measurable (fun q : (((ℝ × E d) × ℝ) × E d) =>
      p q.1.2 q.2 * referenceForwardFactor d eta alpha gamma q.1.2 q.1.1.1
        (f q.1.2 q.2) q.2 q.1.1.2) :=
    (hp.comp (measurable_fst.snd.prodMk measurable_snd)).mul
      (measurable_referenceForwardFactor d eta alpha hg measurable_fst.snd
        measurable_fst.fst.fst
        (hf.comp (measurable_fst.snd.prodMk measurable_snd))
        measurable_snd measurable_fst.fst.snd)
  have hi : Measurable (fun q : (ℝ × E d) × ℝ =>
      ∫ z, p q.2 z * referenceForwardFactor d eta alpha gamma q.2 q.1.1
        (f q.2 z) z q.1.2) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  have hs : MeasurableSet {q : (ℝ × E d) × ℝ | q.2 ∈ Ioo s q.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.fst)
  have hh : Measurable (fun q : ℝ × E d => ∫ u : ℝ,
      if u ∈ Ioo s q.1 then
        (∫ z, p u z * referenceForwardFactor d eta alpha gamma u q.1 (f u z) z q.2)
      else 0) :=
    (hi.ite hs measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  convert hh using 1
  funext q
  unfold physicalForwardOperator
  simpa only [Set.indicator] using (integral_indicator (μ := (volume : Measure ℝ))
    (f := fun u : ℝ => ∫ z, p u z *
      referenceForwardFactor d eta alpha gamma u q.1 (f u z) z q.2)
    (measurableSet_Ioo : MeasurableSet (Ioo s q.1))).symm

/-- The literal physical correction densities, before summation or target identification. -/
def physicalForwardCoefficient (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (f : ℝ → E d → E d) : ℕ → ℝ → E d → ℝ
  | 0, t, y => referenceDensity d eta alpha gamma 0 t (gamma 0) y
  | n+1, t, y => physicalForwardOperator d eta alpha gamma f
      (physicalForwardCoefficient d eta alpha gamma f n) 0 t y

theorem measurable_physicalForwardCoefficient (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → E d) (f : ℝ → E d → E d)
    (hg : Measurable gamma) (hf : Measurable (Function.uncurry f)) (n : ℕ) :
    Measurable (Function.uncurry (physicalForwardCoefficient d eta alpha gamma f n)) := by
  induction n with
  | zero =>
      exact measurable_referenceDensity d eta alpha hg measurable_const measurable_fst
        measurable_const measurable_snd
  | succ n ih =>
      exact measurable_physicalForwardOperator d eta alpha 0 gamma f hg hf _ ih

/-- The physical contraction factor; it has no damping or guide dependence. -/
def physicalForwardRatio (eta H beta : ℝ) : ℝ := beta * Real.sqrt (2*H/eta)

lemma physicalForwardRatio_nonneg (eta H : ℝ) {beta : ℝ} (hb : 0 ≤ beta) :
    0 ≤ physicalForwardRatio eta H beta := mul_nonneg hb (Real.sqrt_nonneg _)

/-- Every finite physical correction has a genuine L1 section and geometric
bound. The drift bound is needed only on the original physical time interval. -/
theorem physicalForwardCoefficient_integrable_bound (d : ℕ) {eta alpha H beta : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hb : 0 ≤ beta)
    (gamma : ℝ → E d) (f : ℝ → E d → E d)
    (hg : Measurable gamma) (hf : Measurable (Function.uncurry f))
    (hfb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ beta) (n : ℕ) :
    ∀ t ∈ Ioc (0:ℝ) H,
      Integrable (physicalForwardCoefficient d eta alpha gamma f n t) volume ∧
      (∫ y, |physicalForwardCoefficient d eta alpha gamma f n t y|) ≤
        physicalForwardRatio eta H beta ^ n := by
  induction n with
  | zero =>
      intro t ht
      have hi := referenceDensity_integrable_mass_one d heta halpha ht.1 gamma (gamma 0)
      refine ⟨hi.1, ?_⟩
      simp only [physicalForwardCoefficient, pow_zero]
      simpa only [abs_of_pos (referenceDensity_pos d heta halpha ht.1 gamma (gamma 0) _)] using hi.2.le
  | succ n ih =>
      intro t ht
      have hq := physicalForwardRatio_nonneg eta H hb
      have hi := integrable_physicalForwardOperator_bound d heta halpha ht.1 hb
        (pow_nonneg hq n) gamma f hg hf
        (fun u hu z => hfb u ⟨hu.1.le, hu.2.le.trans ht.2⟩ z)
        (physicalForwardCoefficient d eta alpha gamma f n)
        (measurable_physicalForwardCoefficient d eta alpha gamma f hg hf n)
        (fun u hu => (ih u ⟨hu.1,hu.2.le.trans ht.2⟩).1)
        (fun u hu => (ih u ⟨hu.1,hu.2.le.trans ht.2⟩).2)
      refine ⟨hi.2.1, hi.2.2.trans ?_⟩
      simp only [sub_zero]
      calc
        _ ≤ physicalForwardRatio eta H beta ^ n * beta * Real.sqrt (2*H/eta) :=
          mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
              (by linarith [ht.2] : 2*t ≤ 2*H) heta.le))
            (mul_nonneg (pow_nonneg hq n) hb)
        _ = physicalForwardRatio eta H beta ^ (n+1) := by
          rw [pow_succ,physicalForwardRatio]
          ring

end SqrtDiffusion.Simulation.PhysicalTime
