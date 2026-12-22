import SqrtDiffusion.CurrentMatching.ExactPosteriorPower

/-! The six unordered posterior pairs fail separation with probability at
most six times the deterministic reconstruction small-ball probability. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactPosteriorPair
variable {H U : Type*} [MeasurableSpace H] [MeasurableSpace U] [Nonempty U] [StandardBorelSpace U]

def fourPairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p => p.1 < p.2)

theorem card_fourPairs : fourPairs.card = 6 := by decide

def badFour (D : Set (U × U)) : Set (H × (Fin 4 → U)) :=
  ⋃ ij∈fourPairs, {p | (p.2 ij.1,p.2 ij.2) ∈ D}

omit [Nonempty U] [StandardBorelSpace U] in
theorem measurable_badFour (D : Set (U × U)) (hD : MeasurableSet D) : MeasurableSet (badFour (H:=H) D) := by
  apply MeasurableSet.iUnion
  intro ij
  apply MeasurableSet.iUnion
  intro _hij
  exact hD.preimage (((measurable_pi_apply ij.1).comp measurable_snd).prodMk
    ((measurable_pi_apply ij.2).comp measurable_snd))

theorem posterior_four_bad_bound (ρ : Measure H) [SFinite ρ]
    (κ : Kernel H U) [IsMarkovKernel κ] (D : Set (U × U)) (hD : MeasurableSet D) {η : ℝ≥0∞}
    (hbound : ∀ b : H → U, Measurable b → (ρ.compProd κ) {p | (p.2,b p.1) ∈ D} ≤ η) :
    (ρ.compProd (powerKernel κ 4)) (badFour (H:=H) D) ≤ 6*η := by
  have hpair : ∀ ij∈fourPairs, (ρ.compProd (powerKernel κ 4)) {p | (p.2 ij.1,p.2 ij.2) ∈ D} ≤ η := by
    intro ij hij
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
    let f := fun u : Fin 4 → U => (u ij.1,u ij.2)
    have hf : Measurable f := (measurable_pi_apply ij.1).prodMk (measurable_pi_apply ij.2)
    have hm : (ρ.compProd (powerKernel κ 4)).map (Prod.map id f) = ρ.compProd (κ ×ₖ κ) := by
      rw [← Measure.compProd_map hf,powerKernel_pair κ 4 ij.1 ij.2 (ne_of_lt hlt)]
    have hset : MeasurableSet {p : H × (U × U) | p.2 ∈ D} := hD.preimage measurable_snd
    have he : (ρ.compProd (powerKernel κ 4)) {p | (p.2 ij.1,p.2 ij.2) ∈ D} =
        (ρ.compProd (κ ×ₖ κ)) {p | p.2 ∈ D} := by
      rw [← hm,Measure.map_apply (measurable_id.prodMap hf) hset]
      rfl
    exact he ▸ posterior_pair_small_ball ρ κ D hD hbound
  unfold badFour
  apply (measure_biUnion_finset_le fourPairs _).trans
  apply (Finset.sum_le_sum hpair).trans_eq
  simp only [Finset.sum_const,card_fourPairs,nsmul_eq_mul,Nat.cast_ofNat]

end SqrtDiffusion.CurrentMatching.ExactPosteriorPair
