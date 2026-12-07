import SqrtDiffusion.November.ReverseRestartTest
import SqrtDiffusion.Diffusion.ReversePathMoments
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι

/-- Spacetime test increment minus accumulated drift on a literal continuous path. -/
def dynkinIncrement (φ g : ℝ × E → ℝ) (hab : a≤b) (i j : Icc a b) (z : VectorPath a b ι) : ℝ :=
  φ (j,z j)-φ (i,z i)-(∫ u in i.val..j.val, g (u,forcingExtension hab z u))

theorem measurable_dynkinIncrement (φ g : ℝ × E → ℝ) (hφ : Measurable φ) (hg : Measurable g)
    (hab : a≤b) (i j : Icc a b) : Measurable (dynkinIncrement φ g hab i j) := by
  have mg : Measurable (fun p : VectorPath a b ι × ℝ ↦ g (p.2,forcingExtension hab p.1 p.2)) :=
    hg.comp (measurable_snd.prodMk (continuous_eval.measurable.comp
      (measurable_fst.prodMk ((continuous_projIcc (h := hab)).measurable.comp measurable_snd))))
  have mev (t : Icc a b) : Measurable (fun z : VectorPath a b ι ↦ φ (t,z t)) :=
    hφ.comp (measurable_const.prodMk (ContinuousMap.measurable_eval t))
  unfold dynkinIncrement intervalIntegral
  exact ((mev j).sub (mev i)).sub (mg.stronglyMeasurable.integral_prod_right.measurable.sub
    mg.stronglyMeasurable.integral_prod_right.measurable)

theorem dynkinIncrement_restrict (φ g : ℝ × E → ℝ) (hab : a≤b) {c d : ℝ} (hac : a≤c)
    (hdb : d≤b) (hcd : c≤d) (i j : Icc c d) (z : VectorPath a b ι) :
    dynkinIncrement φ g hcd i j (forcingRestriction hac hdb z) =
      dynkinIncrement φ g hab ⟨i,hac.trans i.2.1,i.2.2.trans hdb⟩ ⟨j,hac.trans j.2.1,j.2.2.trans hdb⟩ z := by
  unfold dynkinIncrement
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  have h : u ∈ Icc c d := (uIcc_subset_Icc i.2 j.2) hu
  dsimp only
  rw [forcingExtension_of_mem hcd _ h,forcingExtension_of_mem hab _ ⟨hac.trans h.1,h.2.trans hdb⟩]
  rfl

theorem dynkinIncrement_add (φ g : ℝ × E → ℝ) (hg : Continuous g) (hab : a≤b) (i j k : Icc a b)
    (z : VectorPath a b ι) : dynkinIncrement φ g hab i j z + dynkinIncrement φ g hab j k z =
      dynkinIncrement φ g hab i k z := by
  have c : Continuous (fun u ↦ g (u,forcingExtension hab z u)) := hg.comp (continuous_id.prodMk (forcingExtension hab z).continuous)
  unfold dynkinIncrement
  rw [←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable i.val j.val) (c.intervalIntegrable j.val k.val)]
  ring

/-- The drift-compensated observable on the original labelled reverse path. -/
def reverseDynkinProcess (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b)
    (x : H → E) (φ g : ℝ × E → ℝ) (t : Icc a b) (ω : H × VectorPath a b ι) : ℝ :=
  dynkinIncrement φ g hab ⟨a,le_rfl,hab⟩ t (reverseHistoryPath π₀ hD hm hη hab x ω)

theorem reverseDynkinProcess_adapted (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b)
    (x : H → E) (hx : Measurable x) (φ g : ℝ × E → ℝ) (hφ : Measurable φ) (hg : Measurable g) :
    StronglyAdapted (brownianHistoryFiltration hab) (reverseDynkinProcess π₀ hD hm hη hab x φ g) := by
  intro t
  let i : Icc a t.val := ⟨a,le_rfl,t.2.1⟩
  let j : Icc a t.val := ⟨t.val,t.2.1,le_rfl⟩
  have m := (((measurable_dynkinIncrement φ g hφ hg t.2.1 i j).comp
    (measurable_reverseHistoryPath π₀ hD hm hη t.2.1 hx)).comp (measurable_prefixObservation_at hab t))
  apply Measurable.stronglyMeasurable
  convert m using 1
  funext ω
  have r := dynkinIncrement_restrict φ g hab le_rfl t.2.2 t.2.1 i j (reverseHistoryPath π₀ hD hm hη hab x ω)
  unfold reverseHistoryPath at r
  rw [reverseSolutionPath_past π₀ hD hm hη t.2.1 t.2.2] at r
  exact r.symm

/-- Conditional Dynkin from unconditional point-start identities after a restart at
every deterministic time, in the original filtration. -/
theorem reverseDynkinProcess_martingale_of_restarts (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b)
    (x : H → E) (hx : Measurable x) (μ : Measure H) [IsProbabilityMeasure μ]
    (φ g : ℝ × E → ℝ) (hφ : Measurable φ) (hg : Continuous g)
    (hi : ∀ t, Integrable (reverseDynkinProcess π₀ hD hm hη hab x φ g t) (μ.prod (vectorPathLaw hab ι)))
    (hz : ∀ (s : Icc a b) (t : Icc s.val b) (z : E),
      (∫ w, dynkinIncrement φ g s.2.2 ⟨s.val,le_rfl,s.2.2⟩ t
        (reverseSolutionPath π₀ hD hm hη s.2.2 (z,w)) ∂vectorPathLaw s.2.2 ι)=0) :
    Martingale (reverseDynkinProcess π₀ hD hm hη hab x φ g) (brownianHistoryFiltration hab)
      (μ.prod (vectorPathLaw hab ι)) := by
  let M := reverseDynkinProcess π₀ hD hm hη hab x φ g
  let P := μ.prod (vectorPathLaw hab ι)
  let ℱ := brownianHistoryFiltration (H := H) (ι := ι) hab
  have ma := reverseDynkinProcess_adapted π₀ hD hm hη hab x hx φ g hφ hg.measurable
  refine ⟨ma, fun s t hst ↦ ?_⟩
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hi t) (fun _ _ _ ↦ (hi s).integrableOn) _ (ma s).aestronglyMeasurable
  intro A hA _
  let i : Icc s.val b := ⟨s.val,le_rfl,s.2.2⟩
  let j : Icc s.val b := ⟨t.val,hst,t.2.2⟩
  let G := dynkinIncrement φ g s.2.2 i j
  let Y := fun p : H × VectorPath a b ι ↦ G (forcingRestriction s.2.1 le_rfl (reverseHistoryPath π₀ hD hm hη hab x p))
  have eq : Y = M t - M s := by
    funext p
    have r := dynkinIncrement_restrict φ g hab s.2.1 le_rfl s.2.2 i j (reverseHistoryPath π₀ hD hm hη hab x p)
    have h := dynkinIncrement_add φ g hg hab ⟨a,le_rfl,hab⟩ s t (reverseHistoryPath π₀ hD hm hη hab x p)
    change dynkinIncrement φ g s.2.2 i j _ = dynkinIncrement φ g hab _ t _ - dynkinIncrement φ g hab _ s _
    rw [r]
    linarith only [h]
  have iy : Integrable Y P := eq ▸ (hi t).sub (hi s)
  have zero := reverse_restart_setIntegral_zero π₀ hD hm hη hab μ x hx s G (measurable_dynkinIncrement φ g hφ hg.measurable _ i j)
    (hz s j) iy A hA
  change (∫ ω in A, Y ω ∂P)=0 at zero
  rw [eq] at zero
  change (∫ ω in A, M t ω - M s ω ∂P)=0 at zero
  rw [integral_sub (f := M t) (g := M s) (hi t).integrableOn (hi s).integrableOn] at zero
  exact (sub_eq_zero.mp zero).symm

end SqrtDiffusion.November
