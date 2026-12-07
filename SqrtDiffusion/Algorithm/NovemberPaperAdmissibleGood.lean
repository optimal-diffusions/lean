import SqrtDiffusion.Algorithm.NovemberGridBadCount
import SqrtDiffusion.Algorithm.NovemberGridGaussianSelector

/-! For the Hellinger receiver it is convenient to make the nominal good
set empty on inadmissible addresses. Actual bad counts are unchanged
because the literal selector cannot select those addresses. -/
open MeasureTheory Set
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u
variable {N J : ℕ} {Z A Ξ : Type u} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]

def goodAtAdmissibleOnly (G : Site N → Level J → Set (Z × A)) :
    Site N → Level J → Set (Z × A) := by
  classical
  exact fun s j => if admissible s j then G s j else ∅

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ] in
theorem mem_goodAtAdmissibleOnly {G : Site N → Level J → Set (Z × A)} {s : Site N} {j : Level J}
    {x : Z × A} : x ∈ goodAtAdmissibleOnly G s j ↔ admissible s j ∧ x ∈ G s j := by
  by_cases h : admissible s j <;> simp [goodAtAdmissibleOnly,h]

omit [MeasurableSpace Ξ] in
theorem measurableSet_goodAtAdmissibleOnly
    (G : Site N → Level J → Set (Z × A)) (hG : ∀ s j,MeasurableSet (G s j))
    (s : Site N) (j : Level J) : MeasurableSet (goodAtAdmissibleOnly G s j) := by
  by_cases h : admissible s j
  · simpa only [goodAtAdmissibleOnly,ite_eq_left h] using hG s j
  · simp only [goodAtAdmissibleOnly,ite_eq_right h,MeasurableSet.empty]

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ] in
theorem rawBadRow_goodAtAdmissibleOnly
    (G : Site N → Level J → Set (Z × A)) (Dr : State N Z × Ξ → Draw J A) (s : Site N)
    (hDr : ∀ p : Z × Ξ, admissible s (Dr ((s,p.1),p.2)).1) :
    rawBadRow Dr (goodAtAdmissibleOnly G) s = rawBadRow Dr G s := by
  ext p
  simp only [rawBadRow,mem_ofPred_eq,mem_goodAtAdmissibleOnly,hDr p,true_and]

omit [MeasurableSpace A] in
open GaussianSelector in
theorem rawBadRow_seededSelector_goodAtAdmissibleOnly
    {ι U : Type u} [Fintype ι] [MeasurableSpace U] {q : ℕ}
    (G : Site N → Level J → Set (EuclideanSpace ℝ ι × A))
    (clock : Site N → ℝ) (hf σa σh : ℝ) (oracle : ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (predict : (State N (EuclideanSpace ℝ ι) × Level J) × U → A) (s : Site N)
    (hs : s.val < N) :
    let pick := select (N := N) (J := J) (q := q) clock hf σa σh oracle
    let Dr := seededRound pick predict
    rawBadRow Dr (goodAtAdmissibleOnly G) s = rawBadRow Dr G s := by
  intro pick Dr
  apply rawBadRow_goodAtAdmissibleOnly
  intro p
  exact select_admissible clock hf σa σh oracle (s,p.1) p.2.1 hs

end SqrtDiffusion.NovemberGridPadding.SinglePath
