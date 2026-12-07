import SqrtDiffusion.Diffusion.BrownianHistoryFiltration
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Literal prefix dependence and Galmarino's property for the unchanged raw
canonical filtration. These are deterministic statements about actual
measurable sets and stopping times, with no measure or law assumptions. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

/-- Every event in the actual canonical past depends only on its prefix. -/
theorem canonicalPast_mem_iff_of_prefix (hab : a≤b) (t : Icc a b)
    (A : Set (H × VectorPath a b ι))
    (hA : MeasurableSet[brownianHistoryFiltration hab t] A)
    (omega omega' : H × VectorPath a b ι)
    (hp : prefixObservation t omega=prefixObservation t omega') : omega∈A ↔ omega'∈A := by
  obtain ⟨S,_hS,hS⟩ := hA
  rw [← hS]
  change prefixObservation t omega∈S ↔ prefixObservation t omega'∈S
  rw [hp]

/-- Actual progressive coefficient values depend only on the corresponding
canonical prefix. This follows from measurability, without a supplied causal
representation of the coefficient. -/
theorem canonicalProgressive_eq_of_prefix (hab : a≤b)
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (t : Icc a b) (omega omega' : H × VectorPath a b ι)
    (hp : prefixObservation t omega=prefixObservation t omega') :
    Theta t omega=Theta t omega' :=
  (hTheta.adapted t).factorsThrough hp

omit [MeasurableSpace H] in
private theorem eq_of_final_prefix (hab : a≤b) (omega omega' : H × VectorPath a b ι)
    (hp : prefixObservation ⟨b,hab,le_rfl⟩ omega=prefixObservation ⟨b,hab,le_rfl⟩ omega') :
    omega=omega' := by
  apply Prod.ext
  · exact congrArg Prod.fst hp
  · apply ContinuousMap.ext
    intro t
    exact congrArg (fun p : H × VectorPath a b ι => p.2 t) hp

/-- Equality through one actual stopping time forces equality of that stopping
time on the two canonical paths. The entire label is retained in each prefix. -/
theorem canonicalStoppingTime_eq_of_prefix (hab : a≤b)
    (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau)
    (omega omega' : H × VectorPath a b ι)
    (hp : ∀ t : Icc a b,(t : WithTop (Icc a b))≤tau omega →
      prefixObservation t omega=prefixObservation t omega') : tau omega=tau omega' := by
  by_cases htop : tau omega=⊤
  · have he := eq_of_final_prefix hab omega omega' (hp ⟨b,hab,le_rfl⟩ (by rw [htop]; exact le_top))
    rw [he]
  · obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp htop
    have hrle : tau omega'≤(r : WithTop (Icc a b)) :=
      (canonicalPast_mem_iff_of_prefix hab r {w | tau w≤(r : WithTop (Icc a b))}
        (htau r) omega omega' (hp r hr.le)).mp hr.ge
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (hrle.trans_lt (WithTop.coe_lt_top r)).ne
    have hsle : (s : WithTop (Icc a b))≤tau omega := by rw [hs,← hr]; exact hrle
    have hsr : tau omega≤(s : WithTop (Icc a b)) :=
      (canonicalPast_mem_iff_of_prefix hab s {w | tau w≤(s : WithTop (Icc a b))}
        (htau s) omega omega' (hp s hsle)).mpr hs.ge
    exact le_antisymm (by rw [← hs]; exact hsr) (by rw [← hr]; exact hrle)

/-- Actual stopped-sigma events depend only on the path through its stopping
time. No stopped-law agreement or event factorization is a premise. -/
theorem canonicalStopped_mem_iff_of_prefix (hab : a≤b)
    (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau)
    (A : Set (H × VectorPath a b ι)) (hA : MeasurableSet[htau.measurableSpace] A)
    (omega omega' : H × VectorPath a b ι)
    (hp : ∀ t : Icc a b,(t : WithTop (Icc a b))≤tau omega →
      prefixObservation t omega=prefixObservation t omega') : omega∈A ↔ omega'∈A := by
  by_cases htop : tau omega=⊤
  · have he := eq_of_final_prefix hab omega omega' (hp ⟨b,hab,le_rfl⟩ (by rw [htop]; exact le_top))
    rw [he]
  · obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp htop
    have he := canonicalStoppingTime_eq_of_prefix hab tau htau omega omega' hp
    have hm := canonicalPast_mem_iff_of_prefix hab r (A∩{w | tau w≤(r : WithTop (Icc a b))})
      (hA.2 r) omega omega' (hp r hr.le)
    simpa only [mem_inter_iff,mem_ofPred_eq,← he,← hr,le_refl,and_true] using hm

end SqrtDiffusion.Diffusion
