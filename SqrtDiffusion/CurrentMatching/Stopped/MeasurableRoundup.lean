import SqrtDiffusion.CurrentMatching.Stopped.Roundup
import Mathlib.MeasureTheory.Function.Floor

noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {a b : ℝ}

theorem measurable_roundIndex (hab : a<b) (n : ℕ) : Measurable (roundIndex hab n) := by
  have hNat : Measurable (fun t : Icc a b => Nat.ceil (((2:ℝ)^n)*(t.val-a)/(b-a))) :=
    (((measurable_subtype_coe.sub_const a).const_mul ((2:ℝ)^n)).div_const (b-a)).nat_ceil
  apply measurable_to_countable'
  intro j
  convert hNat (measurableSet_singleton j.val) using 1
  ext t
  simp only [mem_preimage,mem_singleton_iff]
  exact Fin.ext_iff

theorem measurable_roundTime (hab : a<b) (n : ℕ) : Measurable (roundTime hab n) :=
  (measurable_of_countable (brownianApproximationTimes hab.le n)).comp (measurable_roundIndex hab n)

end SqrtDiffusion.CurrentMatching.Stopped
