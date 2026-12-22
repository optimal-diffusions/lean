import SqrtDiffusion.CurrentMatching.PositiveKernelModel
import DiffusionLower.CurrentManuscript.FirstQuery

/-! Both KL orientations of the public-history constant query floor. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy
open SqrtDiffusion.CurrentMatching.KernelCompiler

def forwardKLOn {d : ℕ} {D δ esc : ℝ} (κ : Policy d) [IsMarkovKernel κ]
    (S : Set (Input d D δ esc)) : ℝ≥0∞ :=
  ⨆ I : S, InformationTheory.klDiv I.val.target (output κ I.val)

def reverseKLOn {d : ℕ} {D δ esc : ℝ} (κ : Policy d) [IsMarkovKernel κ]
    (S : Set (Input d D δ esc)) : ℝ≥0∞ :=
  ⨆ I : S, InformationTheory.klDiv (output κ I.val) I.val.target

/-- The selected class in termination, KL accuracy, and query-count
supremum is exactly the same arbitrary S. Both KL orientations are admitted. -/
theorem constant_query_kl {d : ℕ} {D δ esc C ε : ℝ} (hd : 0 < d) (hD : 1 ≤ D)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 ≤ esc) (hC : 1 ≤ C)
    (hε : 0 ≤ ε) (hε' : ε ≤ Real.sqrt 2 / 8)
    (κ : Policy d) [IsMarkovKernel κ] (S : Set (Input d D δ esc))
    (hClass : allTimeBothScoresClass d D δ esc C ⊆ S)
    (hterm : terminatesOn κ S)
    (hKL : forwardKLOn κ S ≤ ENNReal.ofReal (ε^2) ∨
      reverseKLOn κ S ≤ ENNReal.ofReal (ε^2)) :
    ENNReal.ofReal (1 / 4) ≤ countOn κ S := by
  obtain ⟨A,hA⟩ := exists_positive_realization κ
  obtain ⟨hcount,hst,hout⟩ := hA D δ esc S
  have hf : positiveForwardKLOn A tapeLaw S = forwardKLOn κ S := by
    unfold positiveForwardKLOn forwardKLOn
    congr 1
    funext I
    rw [(hout hterm).1 I]
  have hr : positiveReverseKLOn A tapeLaw S = reverseKLOn κ S := by
    unfold positiveReverseKLOn reverseKLOn
    congr 1
    funext I
    rw [(hout hterm).1 I]
  rw [← hcount]
  apply CurrentManuscript.constant_query_kl hd hD hδ hδ1 he hC hε hε'
    A tapeLaw S hClass (hst.mpr hterm)
  rw [hf,hr]
  exact hKL

theorem constant_query_forwardKL {d : ℕ} {D δ esc C ε : ℝ} (hd : 0 < d) (hD : 1 ≤ D)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 ≤ esc) (hC : 1 ≤ C)
    (hε : 0 ≤ ε) (hε' : ε ≤ Real.sqrt 2 / 8)
    (κ : Policy d) [IsMarkovKernel κ] (S : Set (Input d D δ esc))
    (hClass : allTimeBothScoresClass d D δ esc C ⊆ S)
    (hterm : terminatesOn κ S) (hKL : forwardKLOn κ S ≤ ENNReal.ofReal (ε^2)) :
    ENNReal.ofReal (1 / 4) ≤ countOn κ S :=
  constant_query_kl hd hD hδ hδ1 he hC hε hε' κ S hClass hterm (Or.inl hKL)

theorem constant_query_reverseKL {d : ℕ} {D δ esc C ε : ℝ} (hd : 0 < d) (hD : 1 ≤ D)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 ≤ esc) (hC : 1 ≤ C)
    (hε : 0 ≤ ε) (hε' : ε ≤ Real.sqrt 2 / 8)
    (κ : Policy d) [IsMarkovKernel κ] (S : Set (Input d D δ esc))
    (hClass : allTimeBothScoresClass d D δ esc C ⊆ S)
    (hterm : terminatesOn κ S) (hKL : reverseKLOn κ S ≤ ENNReal.ofReal (ε^2)) :
    ENNReal.ofReal (1 / 4) ≤ countOn κ S :=
  constant_query_kl hd hD hδ hδ1 he hC hε hε' κ S hClass hterm (Or.inr hKL)

end DiffusionLower.CurrentManuscript.PublicPolicy
