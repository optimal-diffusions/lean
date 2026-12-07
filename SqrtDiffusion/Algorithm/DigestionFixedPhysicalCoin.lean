import SqrtDiffusion.Algorithm.DigestionOneCoinError
import SqrtDiffusion.Algorithm.DigestionOneCoinTVScalar
import SqrtDiffusion.Algorithm.V3GeneralPhysicalTargetLaw

/-! Fixed-address physical coin: no implicit structure unfolding at the
point of connecting the tilted law with the exact weak reverse path. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Simulation.PhysicalTime

namespace SqrtDiffusion.Algorithm.Digestion
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "Seed" => SqrtDiffusion.Simulation.OneCoin.Seed
local notation "seedLaw" => SqrtDiffusion.Simulation.OneCoin.seedLaw

set_option maxHeartbeats 400000 in
/-- Apply the single-block stochastic result at a fixed labelled state.
The time coordinate equals the original positive-damping clock exactly. -/
theorem physical_singleCoin_fixedTV (n : ℕ)
    (drift : ℝ → V → ScoreProgram (Fin d) V) (score : ℝ → V → V)
    (γ : ℝ → V) (hg : Measurable γ)
    (hf : Measurable (Function.uncurry (fun u y => (run score (drift u y)).1)))
    (η R h ell : ℝ) (hη : 0 < η) (hR : 0 ≤ R) (hh : 0 < h)
    (hbound : ∀ u y, ‖(run score (drift u y)).1‖ ≤ R)
    (hℓ : 2 ≤ ell) (hn : 2*ell ≤ (n:ℝ))
    (hbudget : R^2*h/η*((n:ℝ)+1) ≤ 1/128) :
    let g := fun (_ : Unit) => γ
    let dU := fun (_ : Unit) => drift
    let f := fun (_ : Unit) u y => (run score (drift u y)).1
    let hgm : Measurable (fun p : Unit × ℝ => g p.1 p.2) := hg.comp measurable_snd
    let hfm : Measurable (fun p : (Unit × ℝ) × V => f p.1.1 p.1.2 p.2) :=
      hf.comp (measurable_fst.snd.prodMk measurable_snd)
    let hfb (l : Unit) (u : ℝ) (y : V) (_ : u ∈ Icc 0 h) : ‖f l u y‖ ≤ R := hbound u y
    let T := redTilt hη hR hh.le hgm hfm hfb η (Measure.dirac ())
    let : IsProbabilityMeasure T :=
      isProbabilityMeasure_genTilt η _ R _ _ hR _ _ (Measure.dirac ())
    let P := T.map (fun v => physState (η := η) hη hh.le g v h)
    let hpm : Measurable (fun v => physState (η := η) hη hh.le g v h) := by
      simp only [← SqrtDiffusion.Simulation.PhysicalBlock.bdPhysState_eq_physState hη hh.le g η]
      exact SqrtDiffusion.Simulation.PhysicalBlock.measurable_bdPhysState _
        _ _ hgm η h
    let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).mpr inferInstance
    let read := fun v : Unit × Seed d n => (run score (executeOracle d n
      (dU v.1) η η h (g v.1) v.2)).1.2.1
    let S := ((Measure.dirac ()).prod (seedLaw d n)).map read
    let : IsProbabilityMeasure S := (Measure.isProbabilityMeasure_map_iff
      (measurable_oneCoinEndpoint n dU score η η h g hfm hgm).aemeasurable).mpr inferInstance
    totalVariationDistance P S ≤ (2:ℝ)^(-ell) := by
  intro g dU f hgm hfm hfb T hT P hpm hP read S hS
  have hn2R : (2:ℝ) ≤ n := by linarith only [hℓ,hn]
  have hn2 : 2 ≤ n := by exact_mod_cast hn2R
  have H := singleCoin_renyi_of_digest_budget n (by omega) dU score η η h R g
    hη hη.le hh hR hfm hgm hfb (Measure.dirac ()) hbudget
  dsimp only at H
  have hTarget := physicalTarget_endpoint_eq_redTilt_pos η η h R g f hη.le hη hh.le hR
    hgm hfm hfb (Measure.dirac ())
  rw [hTarget] at H
  exact (oneCoin_totalVariation_of_renyi P S hn2 H.1 H.2.1 H.2.2).trans (oneCoin_depth_absorbs hℓ hn)

end SqrtDiffusion.Algorithm.Digestion
