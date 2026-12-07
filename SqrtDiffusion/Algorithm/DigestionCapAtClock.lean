import SqrtDiffusion.Algorithm.NovemberGridCappedPhysicalTarget

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {N J : ℕ} {A Ξ : Type u} [MeasurableSpace A] [MeasurableSpace Ξ]
variable {ι : Type u} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

theorem analyticPanel_cap_transfer_at_clock [MeasurableSpace.CountablyGenerated A]
    (D : State N V × Ξ → Draw J A) (pad : Draw J A) (hD : Measurable D)
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T] (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (hT : FreshCuts T τ) (S : Kernel (State N V) (Level J)) (R : Kernel (State N V × Level J) A)
    [IsMarkovKernel S] [IsMarkovKernel R]
    (hrow : ∀ x : State N V,x.1.val < N → τ.map (fun w => D (x,w)) = (S ⊗ₖ R) x)
    (prior : Measure V) [IsProbabilityMeasure prior] {C a b η δ : ℝ}
    (hC : 0 ≤ C) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal C)
    (hη : 0 ≤ η) (hδ : 0 < δ) (hab : a ≤ b) (hEnd : b = -Real.log δ/2) (hN : 0 < N)
    (m : ℕ) (Q : Measure (History N J V A m)) [IsProbabilityMeasure Q] :
    let P := analyticPanelGridLaw prior hC hm hη hab N
    let EX := pairRows (analyticPanelGridKernel prior (a := a) (b := b) hC hm hη N)
    let H := exactLaw S R pad EX (initialMarginal P) m
    let _ : IsProbabilityMeasure (gaussianVarianceTarget prior δ) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_fst.add (measurable_snd.const_smul (Real.sqrt δ))).aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure (Q.map (capOutput m δ)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_capOutput m δ).aemeasurable).mpr inferInstance
    squaredHellinger (gaussianVarianceTarget prior δ) (Q.map (capOutput m δ)) ≤
      2*squaredHellinger H Q + 4*H.real {h | (stateAt m h).1 ≠ terminal N} := by
  subst b
  exact analyticPanel_cap_transfer D pad hD T τ hT S R hrow prior hC hm hη hδ hab hN m Q

end SqrtDiffusion.NovemberGridPadding.SinglePath
