import DiffusionLower.Revision20261203.PreprocessingLabeledFreshHistory

/-! Average over the actual changing exposed sets without replacing
the true expected fresh count by a reference count. Measurable fibers
of the exposure set are sufficient to parameterize the shared run. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2600000

variable {I : Type*} [Fintype I] [DecidableEq I] {r m M : ℕ}

theorem measurable_finite_selected {S Y J : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace S] [AddCommMonoid Y] [MeasurableSpace Y] [MeasurableAdd₂ Y]
    (pick : S → J) (hPick : ∀ j,MeasurableSet {s | pick s=j})
    (f : J → S → Y) (hf : ∀ j, Measurable (f j)) :
    Measurable (fun s => f (pick s) s) := by
  classical
  have hEq :
      (fun s => f (pick s) s) = fun s => ∑ j : J, if pick s=j then f j s else 0 := by
    funext s
    rw [Finset.sum_eq_single (pick s)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [hEq]
  exact Finset.measurable_sum _ (fun j _ => (hf j).ite (hPick j) measurable_const)

theorem dense_actual_fresh_recognition_moving_history {S Ω : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω]
    (A : Algorithm Ω (Query (r+m)) (Euc (r+m)) (Euc (r+m)))
    (ν : Measure S) [IsProbabilityMeasure ν] (seed : S → Ω) (hSeed : Measurable seed)
    (X : S → I → Dense.Revised.Book m M) (hX : Measurable X)
    (seen : S → Finset I) (hSeen : ∀ J, MeasurableSet {s | seen s=J}) (c : I → Euc r)
    (hm : 0<m) (hM : 1≤M)
    {β K A₀ T b k : ℝ} (hb : 0<β) (hb' : β≤1/2) (hK : 1≤K) (hA₀ : 0<A₀)
    (hA : 4*Dense.Revised.meanLossConstant*((m:ℝ)/M)^2≤A₀)
    (hSize : 16*(24*(m:ℝ)/M)^2*(m:ℝ)^2≤A₀^2*β^2*(2:ℝ)^M)
    (hCard : (Fintype.card (Dense.WordIndex M):ℝ)≤Real.exp (k*m))
    (hMass : (1/2:ℝ≥0∞)≤Dense.Revised.bookLaw m M (denseBookRetentionEvent m M T β b))
    (ψ ζ : ℝ → ℝ) (hψ : Measurable ψ) (hζ : Measurable ζ) (hψ0 : ∀ w≤1/2, ψ w=0)
    {q : ℝ≥0∞} :
    let E := Dense.Revised.budget m A₀ β K
    let B := I → Dense.Revised.Book m M
    let τ := Measure.pi (fun _ : I =>
      retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b))
    let hid := fun p : S × B =>
      denseMaskedBorel Finset.univ c T β K E ψ ζ (keepExposed (seen p.1) (X p.1) p.2)
    (∫⁻ p : S × B, A.queryCount (hid p) (seed p.1) ∂ν.prod τ)≤q →
    (ν.prod τ) {p : S × B | A.result (hid p) (seed p.1)∈
      denseUnseenTest c p.2 (Finset.univ \ seen p.1)}≤
        6*ENNReal.ofReal (6/K)*q + ENNReal.ofReal (4*Real.exp (-(Cloud.Revised.falseHitRate-k)*m)) := by
  classical
  intro E B τ hid hq
  let μ := retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b)
  let _ := Dense.Revised.isProbabilityMeasure_bookLaw hm M
  let _ : IsProbabilityMeasure μ := retainedBookLaw_probability _ _ (ne_of_gt (lt_of_lt_of_le (by norm_num) hMass))
    (measure_ne_top _ _)
  let _ : IsProbabilityMeasure τ := Measure.pi.instIsProbabilityMeasure _
  let S₀ := (S × B) × Query (r+m)
  let O : B × Query (r+m) → Euc (r+m) := fun p => denseMaskedBorel Finset.univ c T β K E ψ ζ p.1 p.2
  have hO : Measurable O := denseMaskedBorel_joint hm hM _ c T hb.le hb' K E ψ ζ hψ hζ
  let f (J : Finset I) : S₀ → Euc (r+m) :=
    fun p => O (keepExposed J (X p.1.1) p.1.2,p.2)
  have hF (J : Finset I) : Measurable (f J) := by
    let G := fun p : S₀ => keepExposed J (X p.1.1) p.1.2
    have hG : Measurable G := by
      apply Measurable.of_eval
      intro i
      by_cases hi : i∈J
      · change Measurable (fun p : S₀ => if i∈J then X p.1.1 i else p.1.2 i)
        simp only [hi,ite_true]
        exact (measurable_pi_apply i).comp (hX.comp (measurable_fst.comp measurable_fst))
      · change Measurable (fun p : S₀ => if i∈J then X p.1.1 i else p.1.2 i)
        simp only [hi,ite_false]
        exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    let g := fun p : S₀ => (G p,p.2)
    have hg : Measurable g := hG.prodMk measurable_snd
    change Measurable (O ∘ g)
    exact hO.comp hg
  have hH : Measurable (fun p : (S × B) × Query (r+m) => hid p.1 p.2) := by
    let j := fun p : S₀ => seen p.1.1
    have hJ (J : Finset I) : MeasurableSet {p : S₀ | j p=J} :=
      (hSeen J).preimage (measurable_fst.comp measurable_fst)
    change Measurable (fun p : S₀ => f (j p) p)
    exact measurable_finite_selected j hJ f hF
  let pSeed : S × B → (S × B) × Ω := fun p => (p,seed p.1)
  have hS : Measurable pSeed := measurable_id.prodMk (hSeed.comp measurable_fst)
  let N : S × B → ℝ≥0∞ := fun p => A.queryCount (hid p) (seed p.1)
  let R : S × B → Euc (r+m) := fun p => A.result (hid p) (seed p.1)
  have hN : Measurable N := by
    let f : (S × B) × Ω → ℝ≥0∞ := fun p => A.queryCount (hid p.1) p.2
    have hf : Measurable f := measurable_family_query_count A hid hH
    change Measurable (f ∘ pSeed)
    exact hf.comp hS
  have hR : Measurable R := by
    let f : (S × B) × Ω → Euc (r+m) := fun p => A.result (hid p.1) p.2
    have hf : Measurable f := A.measurable_result hH
    change Measurable (f ∘ pSeed)
    exact hf.comp hS
  let Z := {p : S × B | R p∈denseUnseenTest c p.2 (Finset.univ \ seen p.1)}
  have hZ : MeasurableSet Z := by
    let D := fun J : Finset I => {y : B × Euc (r+m) | y.2∈denseUnseenTest c y.1 (Finset.univ \ J)}
    let g := fun p : S × B => (p.2,R p)
    have hg : Measurable g := measurable_snd.prodMk hR
    have hEq : Z = ⋃ J : Finset I, {p : S × B | seen p.1=J} ∩ g ⁻¹' D J := by
      ext p
      simp only [Z,D,g,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage]
      exact ⟨fun h => ⟨seen p.1,rfl,h⟩,fun ⟨J,h,h'⟩ => h.symm ▸ h'⟩
    rw [hEq]
    apply MeasurableSet.iUnion
    intro J
    have hD : MeasurableSet (D J) := denseUnseenTest_joint_measurable c _
    exact ((hSeen J).preimage measurable_fst).inter (hD.preimage hg)
  let C := 6*ENNReal.ofReal (6/K)
  let e := ENNReal.ofReal (4*Real.exp (-(Cloud.Revised.falseHitRate-k)*m))
  have hInner : Measurable (fun s => ∫⁻ y, N (s,y) ∂τ) := Measurable.lintegral_prod_right' hN
  change (ν.prod τ) Z≤C*q+e
  rw [Measure.prod_apply hZ]
  calc
    _ ≤ ∫⁻ s, C*(∫⁻ y, N (s,y) ∂τ)+e ∂ν := by
      apply lintegral_mono
      intro s
      change τ {y | R (s,y)∈denseUnseenTest c y (Finset.univ \ seen s)}≤_
      exact dense_actual_fresh_recognition_one_history A (seed s) (X s) (seen s) c
        hm hM hb hb' hK hA₀ hA hSize hCard hMass ψ ζ hψ hζ hψ0
    _ = C*(∫⁻ p : S × B, N p ∂ν.prod τ)+e := by
      rw [lintegral_add_right _ measurable_const,lintegral_const_mul _ hInner,
        ← lintegral_prod _ hN.aemeasurable,lintegral_const,measure_univ,mul_one]
    _ ≤ _ := add_le_add (mul_le_mul' (le_rfl : C≤C) hq) le_rfl

end
end DiffusionLower.Revision20261203
