import SqrtDiffusion.CurrentMatching.Stopped.FutureTail

/-! Restricted deterministic-cut replacement by one independent full
Brownian path. The entire future path, rather than just its endpoint, is kept. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι Ω T : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace T]
variable {a b : ℝ} {hab : a≤b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

theorem joint_futureTail_law_restrict (hB : IsFilteredBrownianPath hab F Q B)
    (r : Icc a b) (A : Set Ω) (hA : MeasurableSet[F r] A) (C : Ω → T) (hC : Measurable[F r] C) :
    (Q.restrict A).map (fun omega => (C omega,futureTail r (B omega)))=
      ((Q.restrict A).map C).prod ((vectorPathLaw hab ι).map (futureTail r)) := by
  let : IsProbabilityMeasure Q:=hB.probability
  have hCa : Measurable C:=hC.mono (F.le r) le_rfl
  have hCut : Measurable (fun omega => (C omega,vectorFuture r.property.1 r.property.2 (B omega))):=
    hCa.prodMk ((measurable_vectorFuture r.property.1 r.property.2).comp hB.measurable)
  have hMap : Measurable (fun p : T × VectorPath r.val b ι => (p.1,extendFuture r p.2)):=
    measurable_fst.prodMk ((measurable_extendFuture r).comp measurable_snd)
  have H:=congrArg (fun μ : Measure (T × VectorPath r.val b ι) => μ.map (fun p => (p.1,extendFuture r p.2)))
    (joint_future_law_restrict hB r A hA C hC)
  rw [Measure.map_map hMap hCut] at H
  have hfun : (fun p : T × VectorPath r.val b ι => (p.1,extendFuture r p.2)) ∘
      (fun omega => (C omega,vectorFuture r.property.1 r.property.2 (B omega)))=
      (fun omega => (C omega,futureTail r (B omega))) := by
    funext omega
    exact Prod.ext rfl (futureTail_eq_extendFuture r (B omega)).symm
  rw [hfun] at H
  rw [vectorPathLaw_futureTail hab r]
  apply H.trans
  have hProd:=Measure.map_prod_map ((Q.restrict A).map C) (vectorPathLaw r.property.2 ι)
    measurable_id (measurable_extendFuture r)
  have hEta : (Prod.map (id : T → T) (extendFuture (ι:=ι) r))=
      (fun p : T × VectorPath r.val b ι => (p.1,extendFuture r p.2)) := by
    funext p
    rfl
  rw [Measure.map_id,hEta] at hProd
  exact hProd.symm

end SqrtDiffusion.CurrentMatching.Stopped
