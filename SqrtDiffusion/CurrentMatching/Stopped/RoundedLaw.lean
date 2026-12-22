import SqrtDiffusion.CurrentMatching.Stopped.CutReplacement
import SqrtDiffusion.CurrentMatching.Stopped.RoundCells
import SqrtDiffusion.CurrentMatching.Stopped.MeasurableRoundup

/-! Finite upward-rounded reconstruction: exact equality of full path laws
before passing to a stopping-time limit. Every cell uses its right past. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
variable (hab : a<b)
variable (T : H × VectorPath a b ι → Icc a b)
variable (hT : IsStoppingTime (brownianHistoryFiltration hab.le) (fun omega => (T omega : WithTop (Icc a b))))

abbrev finiteTau (omega : H × VectorPath a b ι) : WithTop (Icc a b) := (T omega : WithTop (Icc a b))

def roundedReconstruct (n : ℕ) (p : (H × VectorPath a b ι) × VectorPath a b ι) : H × VectorPath a b ι :=
  reconstructAt (roundTime hab n (T p.1)) (freeze hab.le (finiteTau T) p.1,p.2)

include hT

theorem measurable_finiteTime : Measurable T := by
  simpa only [WithTop.untopD_coe] using hT.measurable'.untopD ⟨b,hab.le,le_rfl⟩

theorem measurable_roundedReconstruct (n : ℕ) : Measurable (roundedReconstruct hab T n) := by
  have hTm:=measurable_finiteTime hab T hT
  have hRm : Measurable (fun p : (H × VectorPath a b ι) × VectorPath a b ι => roundTime hab n (T p.1)) :=
    ((measurable_roundTime hab n).comp hTm).comp measurable_fst
  have hFrozen : Measurable (fun p : (H × VectorPath a b ι) × VectorPath a b ι => freeze hab.le (finiteTau T) p.1) :=
    (measurable_freeze hab.le (finiteTau T) hT).comp measurable_fst
  apply hFrozen.fst.prodMk
  exact hFrozen.snd.add (measurable_snd.sub
    (continuous_stoppedAt.measurable.comp (measurable_snd.prodMk hRm)))

set_option maxHeartbeats 1200000 in
theorem rounded_cell_law (Q : Measure (H × VectorPath a b ι))
    (B : H × VectorPath a b ι → VectorPath a b ι)
    (hB : IsFilteredBrownianPath hab.le (brownianHistoryFiltration hab.le) Q B)
    (n : ℕ) (j : Fin (2^n+1)) :
    (Q.restrict (roundCell hab T n j)).map (fun omega => roundedReconstruct hab T n (omega,B omega))=
      ((Q.prod (vectorPathLaw hab.le ι)).restrict ((roundCell hab T n j)×ˢuniv)).map (roundedReconstruct hab T n) := by
  let : IsProbabilityMeasure Q:=hB.probability
  let A:=roundCell hab T n j
  let r:=brownianApproximationTimes hab.le n j
  have hA : MeasurableSet[brownianHistoryFiltration hab.le r] A:=measurableSet_roundCell hab _ T hT n j
  have hAm : MeasurableSet A:=(brownianHistoryFiltration hab.le).le r _ hA
  let C:=frozenPast hab.le (finiteTau T) r
  have hC : Measurable[brownianHistoryFiltration hab.le r] C:=measurable_frozenPast hab.le (finiteTau T) hT r
  have hCr (omega) (h : omega∈A) : C omega=freeze hab.le (finiteTau T) omega :=
    frozenPast_eq hab.le (finiteTau T) hT r omega (WithTop.coe_le_coe.mpr (roundCell_exit hab T n j h))
  have hRound (omega) (h : omega∈A) : roundTime hab n (T omega)=r := by
    change brownianApproximationTimes hab.le n (roundIndex hab n (T omega))=r
    rw [show roundIndex hab n (T omega)=j from h]
  have hLeft : (fun omega => roundedReconstruct hab T n (omega,B omega))=ᵐ[Q.restrict A]
      (fun omega => reconstructAt r (C omega,B omega)) := by
    apply (ae_restrict_iff' hAm).2
    exact ae_of_all _ fun omega h => by
      change reconstructAt (roundTime hab n (T omega)) (freeze hab.le (finiteTau T) omega,B omega)=reconstructAt r (C omega,B omega)
      rw [hRound omega h,hCr omega h]
  have hRight : (fun p => reconstructAt r (C p.1,p.2))=ᵐ[(Q.prod (vectorPathLaw hab.le ι)).restrict (A×ˢuniv)]
      roundedReconstruct hab T n := by
    apply (ae_restrict_iff' (hAm.prod MeasurableSet.univ)).2
    exact ae_of_all _ fun p h => by
      change reconstructAt r (C p.1,p.2)=reconstructAt (roundTime hab n (T p.1)) (freeze hab.le (finiteTau T) p.1,p.2)
      rw [hRound p.1 h.1,hCr p.1 h.1]
  calc
    _=(Q.restrict A).map (fun omega => reconstructAt r (C omega,B omega)) := Measure.map_congr hLeft
    _=((Q.restrict A).prod (vectorPathLaw hab.le ι)).map (fun p => reconstructAt r (C p.1,p.2)) :=
      cut_replacement hB r A hA C hC
    _=_ := by rw [Measure.restrict_prod_eq_prod_univ]; exact Measure.map_congr hRight

set_option maxHeartbeats 1200000 in
theorem rounded_law (Q : Measure (H × VectorPath a b ι))
    (B : H × VectorPath a b ι → VectorPath a b ι)
    (hB : IsFilteredBrownianPath hab.le (brownianHistoryFiltration hab.le) Q B) (n : ℕ) :
    Q.map (fun omega => roundedReconstruct hab T n (omega,B omega))=
      (Q.prod (vectorPathLaw hab.le ι)).map (roundedReconstruct hab T n) := by
  let : IsProbabilityMeasure Q:=hB.probability
  have hA (j : Fin (2^n+1)) : MeasurableSet (roundCell hab T n j):=
    (brownianHistoryFiltration hab.le).le _ _ (measurableSet_roundCell hab _ T hT n j)
  have hSplit : Q=Measure.sum (fun j : Fin (2^n+1) => Q.restrict (roundCell hab T n j)) := by
    rw [← Measure.restrict_iUnion (roundCell_disjoint hab T n) hA,roundCell_partition hab T n,Measure.restrict_univ]
  have hProdPartition : (⋃ j : Fin (2^n+1),(roundCell hab T n j)×ˢ(univ : Set (VectorPath a b ι)))=univ := by
    ext p
    simp only [mem_iUnion,mem_prod,mem_univ,and_true,iff_true]
    exact ⟨roundIndex hab n (T p.1),rfl⟩
  have hProdDisjoint : Pairwise (fun i j : Fin (2^n+1) => Disjoint
      ((roundCell hab T n i)×ˢ(univ : Set (VectorPath a b ι))) ((roundCell hab T n j)×ˢuniv)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro p hi hj
    exact disjoint_left.mp (roundCell_disjoint hab T n hij) hi.1 hj.1
  have hProdSplit : Q.prod (vectorPathLaw hab.le ι)=Measure.sum (fun j : Fin (2^n+1) =>
      (Q.prod (vectorPathLaw hab.le ι)).restrict ((roundCell hab T n j)×ˢuniv)) := by
    rw [← Measure.restrict_iUnion hProdDisjoint (fun j => (hA j).prod MeasurableSet.univ),hProdPartition,Measure.restrict_univ]
  have hLeftMeas : Measurable (fun omega => roundedReconstruct hab T n (omega,B omega)) :=
    (measurable_roundedReconstruct hab T hT n).comp (measurable_id.prodMk hB.measurable)
  have hRightMeas:=measurable_roundedReconstruct hab T hT n
  conv_lhs => rw [hSplit,Measure.map_sum hLeftMeas.aemeasurable]
  conv_rhs => rw [hProdSplit,Measure.map_sum hRightMeas.aemeasurable]
  congr 1
  funext j
  exact rounded_cell_law hab T hT Q B hB n j

end SqrtDiffusion.CurrentMatching.Stopped
