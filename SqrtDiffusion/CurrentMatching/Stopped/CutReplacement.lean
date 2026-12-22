import SqrtDiffusion.CurrentMatching.Stopped.FutureTailLaw

/-! Exact replacement of the full future after one deterministic cut,
on an arbitrary event and history observable belonging to that past. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι Ω H : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace H]
variable {a b : ℝ} {hab : a≤b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

def addTail (p : (H × VectorPath a b ι) × VectorPath a b ι) : H × VectorPath a b ι := (p.1.1,p.1.2+p.2)

theorem measurable_addTail : Measurable (addTail (H:=H) (ι:=ι) (a:=a) (b:=b)) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)

def reconstructAt (r : Icc a b) (p : (H × VectorPath a b ι) × VectorPath a b ι) : H × VectorPath a b ι :=
  addTail (p.1,futureTail r p.2)

theorem measurable_reconstructAt (r : Icc a b) : Measurable (reconstructAt (H:=H) (ι:=ι) r) :=
  measurable_addTail.comp (measurable_fst.prodMk ((measurable_futureTail r).comp measurable_snd))

set_option maxHeartbeats 800000 in
theorem cut_replacement (hB : IsFilteredBrownianPath hab F Q B)
    (r : Icc a b) (A : Set Ω) (hA : MeasurableSet[F r] A)
    (C : Ω → H × VectorPath a b ι) (hC : Measurable[F r] C) :
    (Q.restrict A).map (fun omega => reconstructAt r (C omega,B omega))=
      ((Q.restrict A).prod (vectorPathLaw hab ι)).map (fun p => reconstructAt r (C p.1,p.2)) := by
  let : IsProbabilityMeasure Q:=hB.probability
  have hCa : Measurable C:=hC.mono (F.le r) le_rfl
  have hPair : Measurable (fun omega => (C omega,futureTail r (B omega))):=
    hCa.prodMk ((measurable_futureTail r).comp hB.measurable)
  have hPush:=congrArg (fun μ : Measure ((H × VectorPath a b ι) × VectorPath a b ι) => μ.map addTail)
    (joint_futureTail_law_restrict hB r A hA C hC)
  rw [Measure.map_map measurable_addTail hPair] at hPush
  have hProd:=Measure.map_prod_map (Q.restrict A) (vectorPathLaw hab ι) hCa (measurable_futureTail r)
  rw [hProd,Measure.map_map measurable_addTail (hCa.prodMap (measurable_futureTail r))] at hPush
  exact hPush

end SqrtDiffusion.CurrentMatching.Stopped
