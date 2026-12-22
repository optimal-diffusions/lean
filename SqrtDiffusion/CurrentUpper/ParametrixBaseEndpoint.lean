import SqrtDiffusion.CurrentUpper.ParametrixRegressions

/-! The original unperturbed weak endpoint is exactly the Gaussian reference.
No base-law or mean identity is assumed in the access adapter. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin
open scoped Topology ENNReal

theorem parametrix_zero_extension {d : ℕ} (H : ℝ) :
    intervalDriftExtension (h := H) (fun (_ : ℝ) (_ : E d) => 0)=fun _ _ => 0 := by
  funext u z
  unfold intervalDriftExtension intervalZero
  split <;> rfl

/-- The original bounded-force weak endpoint equals the actual Gaussian law,
including H=0. The law equality is derived from genuine weak uniqueness/rates. -/
theorem parametrix_base_endpoint_law {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {eta H C : ℝ} (hH : 0≤H) (heta : 0<eta) (hC : 0≤C)
    (x : E d) (F : ℝ → E d) (hFm : Measurable (fun u : Icc (0:ℝ) H => F u))
    (hFb : ∀ u∈Icc (0:ℝ) H,‖F u‖≤C)
    {fil : Filtration (Icc (0:ℝ) H) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 H (Fin d)}
    (hsol : IsWeakAdditiveSolution hH eta x (fun t z => F t-eta • z) fil Q B X) :
    Q.map (fun omega => X omega ⟨H,hH,le_rfl⟩)=
      referenceLaw d eta eta (parametrixSourceGuide eta H x F) 0 H x := by
  let gamma:=parametrixSourceGuide eta H x F
  have hg : Measurable gamma := (continuous_parametrixSourceGuide hH heta.le hC x F hFm hFb).measurable
  have hz : gamma 0=x := by simp only [gamma,parametrixSourceGuide,SqrtDiffusion.Algorithm.intervalACExtension_zero,parametrixGuide_zero]
  let : IsProbabilityMeasure Q := hsol.brownian.probability
  let P:=parametrixWeakEndpoint hsol
  let G:=referenceLaw d eta eta gamma 0 H x
  rcases eq_or_lt_of_le hH with hzero | hpos
  · have h0 : H=0 := hzero.symm
    subst H
    have hP : Q.map (fun omega => X omega ⟨0,hH,le_rfl⟩)=Measure.dirac x := by
      rw [Measure.map_congr hsol.initial]
      simp
    rw [hP,referenceLaw_self]
  · have hsol0 : IsWeakAdditiveSolution hH eta x (fun t z => F t-eta • z+(0:E d)) fil Q B X := by
      simpa only [add_zero] using hsol
    have hseq (k : ℕ) : totalVariationDistance (P : Measure (E d)) G≤(1/2:ℝ)^(k+2) := by
      have hApprox := parametrix_arbitrary_weak_tv hpos heta hC (by norm_num : (0:ℝ)≤0) x F hFm hFb
        (fun _ _ => 0) measurable_const (fun _ _ => by simp) hsol0 (k+1) (by omega) (by simp)
      dsimp only [parametrixOutputProbability] at hApprox
      have hout:=parametrix_zero_output_law d (k+1) heta heta.le hpos gamma hg
      have hz':parametrixSourceGuide eta H x F 0=x:=hz
      dsimp only [gamma] at hout
      simpa only [ProbabilityMeasure.coe_mk,parametrix_zero_extension,hout,hz',show k+1+1=k+2 by omega,
        parametrixWeakEndpoint,P,G,gamma] using hApprox
    have hlim : Tendsto (fun k : ℕ => (1/2:ℝ)^(k+2)) atTop (𝓝 0) := by
      simpa only [pow_add,zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_const ((1/2:ℝ)^2)
    have htv : totalVariationDistance (P : Measure (E d)) G≤0 := ge_of_tendsto hlim (Eventually.of_forall hseq)
    change (P : Measure (E d))=G
    apply Measure.ext
    intro A hA
    have hdiff := (abs_measureReal_sub_le_totalVariationDistance (P : Measure (E d)) G A hA).trans htv
    have heq : (P : Measure (E d)).real A=G.real A := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hdiff (abs_nonneg _)))
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq

end SqrtDiffusion.CurrentUpper
