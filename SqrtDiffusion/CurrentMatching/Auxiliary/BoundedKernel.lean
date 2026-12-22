import SqrtDiffusion.CurrentMatching.Auxiliary.LimitKernel
import Mathlib.Analysis.SpecificLimits.Basic

/-! Every bounded jointly Borel labelled drift has an exact Markov endpoint
kernel. Original weak witnesses need only exist separately at each label. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace SqrtDiffusion.CurrentMatching.Auxiliary
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {L Ω : Type*} [MeasurableSpace L] [MeasurableSpace Ω] {d : ℕ} {h eta : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def approximationError (n : ℕ) : ℝ:=1/((n:ℝ)+5)

theorem approximationError_pos (n : ℕ) : 0<approximationError n := by unfold approximationError; positivity

theorem approximationError_lt (n : ℕ) : approximationError n<1/4 := by
  unfold approximationError
  have hn : 0≤(n:ℝ):=Nat.cast_nonneg n
  apply (div_lt_iff₀ (by positivity : 0<(n:ℝ)+5)).2
  linarith

theorem tendsto_approximationError : Tendsto approximationError atTop (𝓝 0) := by
  have H:=(tendsto_add_atTop_iff_nat 5).2
    (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0))
  change Tendsto (fun n : ℕ => 1/((n:ℝ)+5)) atTop (𝓝 0)
  simpa only [Nat.cast_add,Nat.cast_ofNat] using H

theorem exists_bounded_endpointKernel (hh : 0≤h) (heta : 0<eta)
    (f : L → ℝ → E → E) (start : L → E) (beta : ℝ) (hbeta : 0≤beta)
    (hf : Measurable (fun p : (L × Icc (0:ℝ) h) × E => f p.1.1 p.1.2 p.2)) (hx : Measurable start)
    (hbound : ∀ l (t : Icc (0:ℝ) h) y,‖f l t y‖≤beta)
    (F : L → Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω))
    (Q : L → Measure Ω) (B X : L → Ω → VectorPath 0 h (Fin d))
    (hsol : ∀ l,IsWeakAdditiveSolution hh eta (start l) (f l) (F l) (Q l) (B l) (X l)) :
    ∃ K : Kernel L E,IsMarkovKernel K ∧
      ∀ l,K l=(Q l).map (fun omega => X l omega ⟨h,hh,le_rfl⟩) := by
  let P : L → ProbabilityMeasure E:=fun l => weakEndpointLaw (hsol l)
  let K : ℕ → Kernel L E:=fun n => boundedApproximationKernel hh f start beta eta (approximationError n) hf hx
  have hTV : ∀ l,Tendsto (fun n => SqrtDiffusion.totalVariationDistance (P l) (K n l)) atTop (𝓝 0) := by
    intro l
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_approximationError
      (fun _ => SqrtDiffusion.totalVariationDistance_nonneg _ _)
      (fun n => boundedApproximation_tv hh heta f start beta (approximationError n) hbeta
        (approximationError_pos n) (approximationError_lt n) hf hx hbound l (hsol l))
  let out : Kernel L E:=⟨fun l => (P l : Measure E),measurable_probabilityFamily_of_tv_limit P K hTV⟩
  have hMarkov : IsMarkovKernel out:=⟨fun l => (P l).prop⟩
  refine ⟨out,hMarkov,?_⟩
  intro l
  exact weakEndpointLaw_eq (hsol l)

end SqrtDiffusion.CurrentMatching.Auxiliary
