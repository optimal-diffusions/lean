import SqrtDiffusion.Algorithm.Execution.DispatchFreshEquivalence
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Finite, unnormalized history laws with the entire history retained -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution ScoreProgram
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ)
variable (score : ℝ → ExactControllerValue data → ExactControllerValue data)
variable (hscore : Measurable (Function.uncurry score))
variable {H : Type*} [MeasurableSpace H]
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "S" => DispatchSeedTape schedule shift hx0 hx1

/-- The history coordinate is preserved, with no normalization or conditioning. -/
def dispatchHistoryRun (pending : List P) (d : H → M) (q : H × S) : H × R :=
  (q.1, run score (dispatchProgram schedule shift hx0 hx1 Cstar N q.2 pending (d q.1)))

include hscore in
theorem measurable_dispatchHistoryRun (pending : List P) (d : H → M) (hd : Measurable d) :
    Measurable (dispatchHistoryRun schedule shift hx0 hx1 Cstar N score pending d) := by
  apply measurable_fst.prodMk
  simpa only [Function.comp_def] using
    (measurable_dispatchRun schedule shift hx0 hx1 Cstar N score hscore pending).comp
      ((hd.comp measurable_fst).prodMk measurable_snd)

def dispatchHistoryLaw (pending : List P) (d : H → M) (μ : Measure H) : Measure (H × R) :=
  (μ.prod (dispatchTapeLaw schedule shift hx0 hx1)).map
    (dispatchHistoryRun schedule shift hx0 hx1 Cstar N score pending d)

/-- Equality with the fresh-draw history kernel is only asserted on reachable inputs. -/
theorem dispatchHistoryLaw_eq_compProd (pending : List P) (d : H → M) (hd : Measurable d)
    (μ : Measure H) [IsFiniteMeasure μ]
    (hr : ∀ᵐ h ∂μ, ∃ z, ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending (d h))) :
    dispatchHistoryLaw schedule shift hx0 hx1 Cstar N score pending d μ =
      μ.compProd ((freshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore pending).comap d hd) := by
  ext B hB
  rw [dispatchHistoryLaw, Measure.map_apply
    (measurable_dispatchHistoryRun schedule shift hx0 hx1 Cstar N score hscore pending d hd) hB,
    Measure.prod_apply ((measurable_dispatchHistoryRun schedule shift hx0 hx1 Cstar N score hscore pending d hd) hB),
    Measure.compProd_apply hB]
  apply lintegral_congr_ae
  filter_upwards [hr] with h hh
  obtain ⟨z, hz⟩ := hh
  rw [Kernel.comap_apply, ← dispatchTape_eq_fresh schedule shift hx0 hx1 Cstar N score hscore pending (d h) z hz]
  have hm : Measurable (fun t : S => run score
      (dispatchProgram schedule shift hx0 hx1 Cstar N t pending (d h))) := by
    simpa only [Function.comp_def, id_eq] using
      (measurable_dispatchRun schedule shift hx0 hx1 Cstar N score hscore pending).comp
        (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hm (hB.preimage measurable_prodMk_left)]
  rfl

include hscore in
/-- In particular a restricted history measure keeps its exact mass, including zero. -/
theorem dispatchHistoryLaw_mass (pending : List P) (d : H → M) (hd : Measurable d)
    (μ : Measure H) [IsFiniteMeasure μ] :
    dispatchHistoryLaw schedule shift hx0 hx1 Cstar N score pending d μ Set.univ = μ Set.univ := by
  rw [dispatchHistoryLaw, Measure.map_apply
    (measurable_dispatchHistoryRun schedule shift hx0 hx1 Cstar N score hscore pending d hd) MeasurableSet.univ]
  rw [Set.preimage_univ, Measure.prod_apply MeasurableSet.univ]
  simp

end SqrtDiffusion.Algorithm
