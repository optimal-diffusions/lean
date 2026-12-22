import SqrtDiffusion.CurrentUpper.ParametrixProgramLaw

/-! The literal source corrector: exactly n legal perturbation evaluations,
actual arbitrary weak endpoint, sharp TV, and the singleton-panel boundary. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin

theorem parametrixProgram_zero_value (d n : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (q : Seed d n) (g : ℝ → E d → E d) :
    (DriftProgram.run g (parametrixProgram d n eta alpha 0 gamma q)).1=gamma 0 := by
  classical
  cases n with
  | zero =>
    unfold parametrixProgram
    split_ifs <;> simp only [List.ofFn_zero,parametrixSkeletonProgram,DriftProgram.run_map,
      DriftProgram.run,DriftProgram.run_pad_value,PhysicalTime.variance_zero,Real.sqrt_zero,zero_smul,add_zero]
    all_goals exact ite_self _
  | succ n =>
    have hv : ¬(valid d 0 (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1) := by
      simp only [List.ofFn_succ,valid,zero_mul,lt_self_iff_false,and_false,false_and,not_false_eq_true]
    simp only [parametrixProgram,ite_eq_right hv,DriftProgram.run_pad_value,PhysicalTime.variance_zero,
      Real.sqrt_zero,zero_smul,add_zero]

theorem parametrixProgram_zero_law (d n : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (g : ℝ → E d → E d) :
    (seedLaw d n).map (fun q => (DriftProgram.run g (parametrixProgram d n eta alpha 0 gamma q)).1)=
      Measure.dirac (gamma 0) := by
  simp_rw [parametrixProgram_zero_value]
  simp

/-- Source lemma 913. Gaussian reference access means its transition parameters
and simulation at chosen times; the program uses these, fresh randomness, and
exactly n perturbation instructions, fixed before the perturbation is supplied. -/
theorem parametrix_corrector {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {eta H C R : ℝ} (hH : 0≤H) (heta : 0<eta) (hC : 0≤C) (hR : 0≤R)
    (x : E d) (F : ℝ → E d) (hFm : Measurable (fun u : Icc (0:ℝ) H => F u))
    (hFb : ∀ u∈Icc (0:ℝ) H,‖F u‖≤C) (g : ℝ → E d → E d)
    (hgm : Measurable (fun p : Icc (0:ℝ) H × E d => g p.1 p.2))
    (hgb : ∀ (u : Icc (0:ℝ) H) z,‖g u z‖≤R)
    {fil : Filtration (Icc (0:ℝ) H) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 H (Fin d)}
    (hsol : IsWeakAdditiveSolution hH eta x (fun t z => F t-eta • z+g t z) fil Q B X)
    (n : ℕ) (hn : 1≤n) (hbudget : R^2*H/eta*((n:ℝ)+1)≤1/128) :
    let gamma := parametrixSourceGuide eta H x F
    let hg : Measurable gamma := (continuous_parametrixSourceGuide hH heta.le hC x F hFm hFb).measurable
    totalVariationDistance (parametrixWeakEndpoint hsol : Measure (E d))
      (parametrixProgramProbability d n eta eta H hH gamma hg g hgm : Measure (E d))≤(1/2:ℝ)^(n+1) := by
  intro gamma hg
  rcases eq_or_lt_of_le hH with hzero | hpos
  · have h0 : H=0 := hzero.symm
    subst H
    let : IsProbabilityMeasure Q := hsol.brownian.probability
    have hP : (parametrixWeakEndpoint hsol : Measure (E d))=Measure.dirac x := by
      change Q.map (fun omega => X omega ⟨0,hH,le_rfl⟩)=_
      rw [Measure.map_congr hsol.initial]
      simp
    have hS : (parametrixProgramProbability d n eta eta 0 hH gamma hg g hgm : Measure (E d))=Measure.dirac x := by
      change (seedLaw d n).map _=_
      rw [parametrixProgram_zero_law]
      simp only [gamma,parametrixSourceGuide,SqrtDiffusion.Algorithm.intervalACExtension_zero,parametrixGuide_zero]
    simpa only [hP,hS,totalVariationDistance_self] using
      (show (0:ℝ)≤(1/2:ℝ)^(n+1) by positivity)
  · have hb := parametrix_arbitrary_weak_tv hpos heta hC hR x F hFm hFb g hgm hgb hsol n hn hbudget
    dsimp only [parametrixOutputProbability] at hb
    have hlaw := parametrixProgram_output_law d n eta eta H hH gamma g
    dsimp only [gamma] at hlaw
    change totalVariationDistance (parametrixWeakEndpoint hsol : Measure (E d))
      ((seedLaw d n).map (fun q => (DriftProgram.run g (parametrixProgram d n eta eta H gamma q)).1))≤_
    simpa only [ProbabilityMeasure.coe_mk,← hlaw] using hb

end SqrtDiffusion.CurrentUpper
