import DiffusionLower.Smoothness.Kernel
import DiffusionLower.Ambiguity.CommonOracle

/-!
# The smooth-only input class

Milestone M7, the strengthening the measurable-class theorems do **not**
imply.  `ass:score` asks only for joint measurability, so the headline bounds
are suprema over `Input d d⋆ δ ε_sc`.  Restricting to inputs whose field is
also jointly `C^∞` *shrinks* that supremum, so a lower bound over the smooth
class is strictly stronger and has to be re-derived; it does not follow from
the measurable-class statement.

This file sets up the class and its risks, and records the direction that is
free (`smoothUniform… ≤ uniform…`).  The obstructions themselves transfer
because every one of them is proved by exhibiting a *constructed* input: once
that input is known to be smooth, the same `le_iSup` step lands in the smaller
supremum.
-/

open MeasureTheory InformationTheory
open scoped ENNReal ContDiff

namespace DiffusionLower

variable {d : ℕ}

/-- A field is smooth when it is jointly `C^∞` at positive noise variances. -/
def IsSmoothField (d : ℕ) (s : Field d) : Prop :=
  ContDiffOn ℝ ∞ (fun q : ℝ × Euc d => s q.1 q.2) (positiveTime d)

/-- An admissible input whose field is jointly smooth, as in the source's
strengthening remark. -/
structure SmoothInput (d : ℕ) (dstar δ esc : ℝ) extends Input d dstar δ esc where
  smooth : IsSmoothField d toInput.field

namespace SmoothInput

variable {dstar δ esc : ℝ}

instance isProbabilityMeasure_prior (I : SmoothInput d dstar δ esc) :
    IsProbabilityMeasure I.toInput.prior := I.toInput.prior_ok.isProbability

end SmoothInput

section SmoothRisks

variable {Ω : Type*} [MeasurableSpace Ω]
variable (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) (dstar δ esc : ℝ)

/-- `q(𝒜)` restricted to smooth inputs. -/
noncomputable def smoothUniformCount : ℝ≥0∞ :=
  ⨆ I : SmoothInput d dstar δ esc, A.expectedCount I.toInput.oracle μ

/-- `r_→(𝒜)` restricted to smooth inputs. -/
noncomputable def smoothUniformForwardKL : ℝ≥0∞ :=
  ⨆ I : SmoothInput d dstar δ esc, klDiv I.toInput.target (outputLaw A μ I.toInput)

/-- `r_←(𝒜)` restricted to smooth inputs. -/
noncomputable def smoothUniformReverseKL : ℝ≥0∞ :=
  ⨆ I : SmoothInput d dstar δ esc, klDiv (outputLaw A μ I.toInput) I.toInput.target

theorem expectedCount_le_smoothUniformCount (I : SmoothInput d dstar δ esc) :
    A.expectedCount I.toInput.oracle μ ≤ smoothUniformCount A μ dstar δ esc :=
  le_iSup (fun J : SmoothInput d dstar δ esc => A.expectedCount J.toInput.oracle μ) I

theorem forwardKL_le_smoothUniform (I : SmoothInput d dstar δ esc) :
    klDiv I.toInput.target (outputLaw A μ I.toInput) ≤
      smoothUniformForwardKL A μ dstar δ esc :=
  le_iSup (fun J : SmoothInput d dstar δ esc =>
    klDiv J.toInput.target (outputLaw A μ J.toInput)) I

theorem reverseKL_le_smoothUniform (I : SmoothInput d dstar δ esc) :
    klDiv (outputLaw A μ I.toInput) I.toInput.target ≤
      smoothUniformReverseKL A μ dstar δ esc :=
  le_iSup (fun J : SmoothInput d dstar δ esc =>
    klDiv (outputLaw A μ J.toInput) J.toInput.target) I

/-- The free direction: the smooth supremum is at most the measurable one. -/
theorem smoothUniformCount_le_uniformCount :
    smoothUniformCount A μ dstar δ esc ≤ uniformCount A μ dstar δ esc :=
  iSup_le fun I => expectedCount_le_uniformCount A μ dstar δ esc I.toInput

theorem smoothUniformForwardKL_le_uniformForwardKL :
    smoothUniformForwardKL A μ dstar δ esc ≤ uniformForwardKL A μ dstar δ esc :=
  iSup_le fun I => forwardKL_le_uniform A μ dstar δ esc I.toInput

theorem smoothUniformReverseKL_le_uniformReverseKL :
    smoothUniformReverseKL A μ dstar δ esc ≤ uniformReverseKL A μ dstar δ esc :=
  iSup_le fun I => reverseKL_le_uniform A μ dstar δ esc I.toInput

/-- The terminal total-variation error over the smooth class. -/
noncomputable def smoothUniformTV [IsProbabilityMeasure μ] : ℝ :=
  ⨆ I : SmoothInput d dstar δ esc,
    SqrtDiffusion.totalVariationDistance I.toInput.target (outputLaw A μ I.toInput)

theorem tv_le_smoothUniformTV [IsProbabilityMeasure μ] (I : SmoothInput d dstar δ esc) :
    SqrtDiffusion.totalVariationDistance I.toInput.target (outputLaw A μ I.toInput) ≤
      smoothUniformTV A μ dstar δ esc := by
  refine le_ciSup (f := fun J : SmoothInput d dstar δ esc =>
    SqrtDiffusion.totalVariationDistance J.toInput.target (outputLaw A μ J.toInput)) ?_ I
  exact ⟨1, by rintro r ⟨J, rfl⟩; exact SqrtDiffusion.totalVariationDistance_le_one _ _⟩

theorem smoothUniformTV_le_of_forwardKL [IsProbabilityMeasure μ] {eps : ℝ} (heps : 0 ≤ eps)
    (hrisk : smoothUniformForwardKL A μ dstar δ esc ≤ ENNReal.ofReal (eps ^ 2)) :
    smoothUniformTV A μ dstar δ esc ≤ eps := by
  refine Real.iSup_le (fun I => ?_) heps
  have hh := SqrtDiffusion.totalVariationDistance_le_sqrt_of_klDiv_le
    I.toInput.target (outputLaw A μ I.toInput) (eps ^ 2) (by positivity)
    ((forwardKL_le_smoothUniform A μ dstar δ esc I).trans hrisk)
  rwa [Real.sqrt_sq heps] at hh

theorem smoothUniformTV_le_of_reverseKL [IsProbabilityMeasure μ] {eps : ℝ} (heps : 0 ≤ eps)
    (hrisk : smoothUniformReverseKL A μ dstar δ esc ≤ ENNReal.ofReal (eps ^ 2)) :
    smoothUniformTV A μ dstar δ esc ≤ eps := by
  refine Real.iSup_le (fun I => ?_) heps
  have hh := SqrtDiffusion.totalVariationDistance_le_sqrt_of_klDiv_le
    (outputLaw A μ I.toInput) I.toInput.target (eps ^ 2) (by positivity)
    ((reverseKL_le_smoothUniform A μ dstar δ esc I).trans hrisk)
  rw [Real.sqrt_sq heps] at hh
  rwa [SqrtDiffusion.totalVariationDistance_comm]

/-- Termination required only on smooth inputs. -/
def SmoothTerminatesAS : Prop :=
  ∀ I : SmoothInput d dstar δ esc, μ {x : Ω | A.Halts I.toInput.oracle x}ᶜ = 0

theorem smoothTerminatesAS_of_terminatesAS (h : TerminatesAS A μ dstar δ esc) :
    SmoothTerminatesAS A μ dstar δ esc := fun I => h I.toInput

end SmoothRisks

/-! ### The two-point obstructions over the smooth class -/

namespace Ambiguity

variable {Ω : Type*} [MeasurableSpace Ω]
variable (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω)
  [IsProbabilityMeasure μ] {dstar δ esc : ℝ}

/-- Hellinger separation between two smooth inputs with the same oracle gives a
forward-KL obstruction over the smooth class. -/
theorem hellinger_le_smoothUniformForwardKL (I J : SmoothInput d dstar δ esc)
    (h : I.toInput.oracle = J.toInput.oracle) :
    ENNReal.ofReal
        (SqrtDiffusion.squaredHellinger I.toInput.target J.toInput.target / 4) ≤
      smoothUniformForwardKL A μ dstar δ esc := by
  have hsame := outputLaw_eq_of_oracle_eq A μ I.toInput J.toInput h
  rcases quarter_hellinger_le_one_error I.toInput.target J.toInput.target
    (outputLaw A μ I.toInput) with hI | hJ
  · exact (ENNReal.ofReal_le_ofReal hI).trans
      ((SqrtDiffusion.ofReal_squaredHellinger_le_klDiv _ _).trans
        (forwardKL_le_smoothUniform A μ _ _ _ I))
  · simp only [hsame] at hJ
    exact (ENNReal.ofReal_le_ofReal hJ).trans
      ((SqrtDiffusion.ofReal_squaredHellinger_le_klDiv _ _).trans
        (forwardKL_le_smoothUniform A μ _ _ _ J))

/-- The reverse-KL form. -/
theorem hellinger_le_smoothUniformReverseKL (I J : SmoothInput d dstar δ esc)
    (h : I.toInput.oracle = J.toInput.oracle) :
    ENNReal.ofReal
        (SqrtDiffusion.squaredHellinger I.toInput.target J.toInput.target / 4) ≤
      smoothUniformReverseKL A μ dstar δ esc := by
  have hsame := outputLaw_eq_of_oracle_eq A μ I.toInput J.toInput h
  rcases quarter_hellinger_le_one_error I.toInput.target J.toInput.target
    (outputLaw A μ I.toInput) with hI | hJ
  · rw [SqrtDiffusion.squaredHellinger_comm I.toInput.target
      (outputLaw A μ I.toInput)] at hI
    exact (ENNReal.ofReal_le_ofReal hI).trans
      ((SqrtDiffusion.ofReal_squaredHellinger_le_klDiv _ _).trans
        (reverseKL_le_smoothUniform A μ _ _ _ I))
  · simp only [hsame] at hJ
    rw [SqrtDiffusion.squaredHellinger_comm J.toInput.target
      (outputLaw A μ J.toInput)] at hJ
    exact (ENNReal.ofReal_le_ofReal hJ).trans
      ((SqrtDiffusion.ofReal_squaredHellinger_le_klDiv _ _).trans
        (reverseKL_le_smoothUniform A μ _ _ _ J))

/-- Total variation separation between two smooth inputs with the same oracle
gives a forward-KL obstruction over the smooth class. -/
theorem tv_sq_le_smoothUniformForwardKL (I J : SmoothInput d dstar δ esc)
    (h : I.toInput.oracle = J.toInput.oracle) :
    ENNReal.ofReal
        (SqrtDiffusion.totalVariationDistance I.toInput.target J.toInput.target ^ 2 / 4) ≤
      smoothUniformForwardKL A μ dstar δ esc := by
  have hsame := outputLaw_eq_of_oracle_eq A μ I.toInput J.toInput h
  rcases quarter_tv_sq_le_one_error I.toInput.target J.toInput.target
    (outputLaw A μ I.toInput) with hI | hJ
  · exact (ENNReal.ofReal_le_ofReal hI).trans
      ((SqrtDiffusion.ofReal_totalVariationDistance_sq_le_klDiv _ _).trans
        (forwardKL_le_smoothUniform A μ _ _ _ I))
  · simp only [hsame] at hJ
    exact (ENNReal.ofReal_le_ofReal hJ).trans
      ((SqrtDiffusion.ofReal_totalVariationDistance_sq_le_klDiv _ _).trans
        (forwardKL_le_smoothUniform A μ _ _ _ J))

/-- The reverse-KL form. -/
theorem tv_sq_le_smoothUniformReverseKL (I J : SmoothInput d dstar δ esc)
    (h : I.toInput.oracle = J.toInput.oracle) :
    ENNReal.ofReal
        (SqrtDiffusion.totalVariationDistance I.toInput.target J.toInput.target ^ 2 / 4) ≤
      smoothUniformReverseKL A μ dstar δ esc := by
  have hsame := outputLaw_eq_of_oracle_eq A μ I.toInput J.toInput h
  rcases quarter_tv_sq_le_one_error I.toInput.target J.toInput.target
    (outputLaw A μ I.toInput) with hI | hJ
  · rw [SqrtDiffusion.totalVariationDistance_comm I.toInput.target
      (outputLaw A μ I.toInput)] at hI
    exact (ENNReal.ofReal_le_ofReal hI).trans
      ((SqrtDiffusion.ofReal_totalVariationDistance_sq_le_klDiv _ _).trans
        (reverseKL_le_smoothUniform A μ _ _ _ I))
  · simp only [hsame] at hJ
    rw [SqrtDiffusion.totalVariationDistance_comm J.toInput.target
      (outputLaw A μ J.toInput)] at hJ
    exact (ENNReal.ofReal_le_ofReal hJ).trans
      ((SqrtDiffusion.ofReal_totalVariationDistance_sq_le_klDiv _ _).trans
        (reverseKL_le_smoothUniform A μ _ _ _ J))

end Ambiguity

end DiffusionLower
