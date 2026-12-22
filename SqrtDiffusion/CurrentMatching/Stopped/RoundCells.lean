import SqrtDiffusion.CurrentMatching.Stopped.Roundup
import SqrtDiffusion.CurrentMatching.Stopped.History

/-! Actual upward-rounded exit cells belong to the deterministic past
at the selected right endpoint, including the initial atom. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
variable (hab : a<b)
variable (F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))
variable (T : Ω → Icc a b) (hT : IsStoppingTime F (fun omega => (T omega : WithTop (Icc a b))))

def roundCell (n : ℕ) (j : Fin (2^n+1)) : Set Ω := {omega | roundIndex hab n (T omega)=j}

include hT in
theorem measurableSet_roundCell (n : ℕ) (j : Fin (2^n+1)) :
    MeasurableSet[F (brownianApproximationTimes hab.le n j)] (roundCell hab T n j) := by
  have hLe (i : Fin (2^n+1)) : MeasurableSet[F (brownianApproximationTimes hab.le n i)]
      {omega | roundIndex hab n (T omega)≤ i} := by
    convert hT (brownianApproximationTimes hab.le n i) using 1
    ext omega
    simp only [mem_ofPred_eq,WithTop.coe_le_coe]
    exact roundIndex_le_iff hab n (T omega) i
  have hLow : MeasurableSet[F (brownianApproximationTimes hab.le n j)]
      (⋃ (i : Fin (2^n+1)) (_hi : i<j),{omega | roundIndex hab n (T omega)≤ i}) := by
    apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.iUnion
    intro hi
    exact (F.mono (monotone_brownianApproximationTimes hab.le n hi.le)) _ (hLe i)
  convert (hLe j).diff hLow using 1
  ext omega
  simp only [roundCell,mem_ofPred_eq,mem_sdiff,mem_iUnion,not_exists]
  constructor
  · intro h
    refine ⟨h.le,?_⟩
    intro i hi hgi
    exact not_le_of_gt hi (h.symm ▸ hgi)
  · intro h
    apply le_antisymm h.1
    by_contra hn
    exact h.2 _ (lt_of_not_ge hn) le_rfl

omit [MeasurableSpace Ω] in
theorem roundCell_exit (n : ℕ) (j : Fin (2^n+1)) {omega : Ω} (h : omega∈roundCell hab T n j) :
    T omega≤brownianApproximationTimes hab.le n j :=
  (roundIndex_le_iff hab n (T omega) j).1 (le_of_eq h)

omit [MeasurableSpace Ω] in
theorem roundCell_partition (n : ℕ) : (⋃ j : Fin (2^n+1),roundCell hab T n j)=univ := by
  ext omega
  simp only [mem_iUnion,mem_univ,iff_true]
  exact ⟨roundIndex hab n (T omega),rfl⟩

omit [MeasurableSpace Ω] in
theorem roundCell_disjoint (n : ℕ) : Pairwise (fun i j => Disjoint (roundCell hab T n i) (roundCell hab T n j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro omega hi hj
  exact hij (hi.symm.trans hj)

end SqrtDiffusion.CurrentMatching.Stopped
