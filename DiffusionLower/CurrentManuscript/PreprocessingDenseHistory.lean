import DiffusionLower.CurrentManuscript.PreprocessingDenseFresh
import DiffusionLower.Revision20261203.PreprocessingLabeledFreshHistory

/-! Literal dense retained books and actual exposure histories with the current factor 4v. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 2600000
variable {I : Type*} [Fintype I] [DecidableEq I] {r m M N : ℕ}

theorem current_dense_actual_fresh_recognition_one_history {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query (r+m)) (Euc (r+m)) (Euc (r+m))) (ω : Ω)
    (X : I → Dense.Revised.Book m M) (seen : Finset I) (c : I → Euc r)
    (hm : 0<m) (hM : 1≤M)
    {β K A₀ T b k : ℝ} (hb : 0<β) (hb' : β≤1/2) (hK : 1≤K) (hA₀ : 0<A₀)
    (hA : 4*Dense.Revised.meanLossConstant*((m:ℝ)/M)^2≤A₀)
    (hSize : 16*(24*(m:ℝ)/M)^2*(m:ℝ)^2≤A₀^2*β^2*(2:ℝ)^M)
    (hCard : (Fintype.card (Dense.WordIndex M):ℝ)≤Real.exp (k*m))
    (hMass : (1/2:ℝ≥0∞)≤Dense.Revised.bookLaw m M (denseBookRetentionEvent m M T β b))
    (ψ ζ : ℝ → ℝ) (hψ : Measurable ψ) (hζ : Measurable ζ) (hψ0 : ∀ w≤1/2, ψ w=0) :
    let E := Dense.Revised.budget m A₀ β K
    let τ := Measure.pi (fun _ : I =>
      retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b))
    let hid := fun y : I → Dense.Revised.Book m M =>
      denseMaskedBorel Finset.univ c T β K E ψ ζ (keepExposed seen X y)
    τ {y | A.result (hid y) ω∈denseUnseenTest c y (Finset.univ \ seen)}≤
      ENNReal.ofReal (4*min 1 (3/K))*
        (∫⁻ y, A.queryCount (hid y) ω ∂τ)+ENNReal.ofReal (4*Real.exp (-(Cloud.Revised.falseHitRate-k)*m)) := by
  intro E τ hid
  let B := I → Dense.Revised.Book m M
  let μ := retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b)
  let _ := Dense.Revised.isProbabilityMeasure_bookLaw hm M
  let _ : IsProbabilityMeasure μ := retainedBookLaw_probability _ _ (ne_of_gt (lt_of_lt_of_le (by norm_num) hMass))
    (measure_ne_top _ _)
  let _ : IsProbabilityMeasure τ := Measure.pi.instIsProbabilityMeasure _
  let υ : Measure Unit := Measure.dirac ()
  let g : B → B := fun y => keepExposed seen X y
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i∈seen
    · change Measurable (fun y : B => if i∈seen then X i else y i)
      simp only [hi,ite_true]
      exact measurable_const
    · change Measurable (fun y : B => if i∈seen then X i else y i)
      simp only [hi,ite_false]
      exact measurable_pi_apply i
  let O : B × Query (r+m) → Euc (r+m) := fun p => denseMaskedBorel Finset.univ c T β K E ψ ζ p.1 p.2
  have hO : Measurable O := denseMaskedBorel_joint hm hM _ c T hb.le hb' K E ψ ζ hψ hζ
  let G : B × Query (r+m) → B × Query (r+m) := Prod.map g id
  have hG : Measurable G := hg.prodMap measurable_id
  have hH : Measurable (fun p : B × Query (r+m) => hid p.1 p.2) := by
    change Measurable (O ∘ G)
    exact hO.comp hG
  let N : B → ℝ≥0∞ := fun y => A.queryCount (hid y) ω
  let g₀ : B → B × Ω := fun y => (y,ω)
  have hg₀ : Measurable g₀ := measurable_id.prodMk measurable_const
  have hN : Measurable N := by
    let f : B × Ω → ℝ≥0∞ := fun p => A.queryCount (hid p.1) p.2
    have hf : Measurable f := measurable_family_query_count A hid hH
    change Measurable (f ∘ g₀)
    exact hf.comp hg₀
  let R : B → Euc (r+m) := fun y => A.result (hid y) ω
  have hR : Measurable R := by
    let f : B × Ω → Euc (r+m) := fun p => A.result (hid p.1) p.2
    have hf : Measurable f := A.measurable_result hH
    change Measurable (f ∘ g₀)
    exact hf.comp hg₀
  let V : Set (B × Euc (r+m)) := {u | u.2∈denseUnseenTest c u.1 (Finset.univ \ seen)}
  have hV : MeasurableSet V := denseUnseenTest_joint_measurable c _
  let W : Set (Unit × B) := {p | R p.2∈denseUnseenTest c p.2 (Finset.univ \ seen)}
  have hW : MeasurableSet W := by
    let g : Unit × B → B × Euc (r+m) := fun p => (p.2,R p.2)
    have hg : Measurable g := measurable_snd.prodMk (hR.comp measurable_snd)
    change MeasurableSet (g ⁻¹' V)
    exact hV.preimage hg
  have hMap : υ.prod τ=τ.map (Prod.mk ()) := Measure.dirac_prod ()
  have hCost : (∫⁻ p : Unit × B, N p.2 ∂υ.prod τ)=(∫⁻ y, N y ∂τ) := by
    rw [hMap]
    have hf : Measurable (fun p : Unit × B => N p.2) := hN.comp measurable_snd
    exact lintegral_map hf measurable_prodMk_left
  have hOut : (υ.prod τ) W=τ {y | R y∈denseUnseenTest c y (Finset.univ \ seen)} := by
    rw [hMap,Measure.map_apply measurable_prodMk_left hW]
    rfl
  have hResult := current_dense_fresh_recognition_native A υ (fun _ => ω) measurable_const
    (fun _ => X) measurable_const seen c hm hM hb hb' hK hA₀ hA hSize hCard hMass ψ ζ hψ hζ hψ0
    (q:=∫⁻ y, N y ∂τ)
  change _≤_
  rw [← hOut]
  exact hResult (le_of_eq hCost)

end DiffusionLower.CurrentManuscript
