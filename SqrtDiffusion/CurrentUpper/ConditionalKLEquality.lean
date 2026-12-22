import SqrtDiffusion.CurrentUpper.RecordedKLEquality

/-! Expected conditional entropy identity, including infinite values. A.e.
absolute continuity suffices; the integrand is represented by joint kernel
Radon--Nikodym derivatives before applying Tonelli. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable [MeasurableSpace.CountablyGenerated B]

theorem klDiv_compProd_eq_lintegral_of_ac (mu : Measure A) [IsProbabilityMeasure mu]
    (K L : Kernel A B) [IsMarkovKernel K] [IsMarkovKernel L]
    (hac : ∀ᵐa ∂mu,K a≪L a) :
    klDiv (mu ⊗ₘ K) (mu ⊗ₘ L)=∫⁻a,klDiv (K a) (L a) ∂mu:=by
  have hprod : mu ⊗ₘ K≪mu ⊗ₘ L:=Measure.AbsolutelyContinuous.compProd_right hac
  have hm : Measurable (fun p : A×B => ENNReal.ofReal (klFun (K.rnDeriv L p.1 p.2).toReal)):=
    (measurable_klFun.comp (Kernel.measurable_rnDeriv K L).ennreal_toReal).ennreal_ofReal
  rw [klDiv_eq_lintegral_klFun_of_ac hprod]
  calc
    _=∫⁻p,ENNReal.ofReal (klFun (K.rnDeriv L p.1 p.2).toReal) ∂mu ⊗ₘ L:=by
      apply lintegral_congr_ae
      filter_upwards [rnDeriv_measure_compProd_right mu K L] with p hp
      rw [hp]
    _=∫⁻a,∫⁻b,ENNReal.ofReal (klFun (K.rnDeriv L a b).toReal) ∂L a ∂mu:=
      Measure.lintegral_compProd hm
    _=_:=by
      apply lintegral_congr_ae
      filter_upwards [hac] with a ha
      rw [klDiv_eq_lintegral_klFun_of_ac ha]
      apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ:=K) (η:=L) (a:=a)] with b hb
      rw [hb]

end SqrtDiffusion.CurrentUpper
