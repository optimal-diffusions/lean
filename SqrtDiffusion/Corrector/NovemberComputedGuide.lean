import SqrtDiffusion.Corrector.NovemberGuideMeanDerivative
import SqrtDiffusion.Corrector.NovemberWarpedGlue

/-! The source guide and forcing from actual causal cells. Their ordinary
integral equation is proved by the finite warped-cell partition; no
global derivative at a knot is required. -/

open Set MeasureTheory
noncomputable section
namespace SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {r : ℕ}

def computedGuideMean (m : NodalMesh r) (w : CellWeights m)
    (z cache : E) (oracle : ℕ → E → E) (N : ℕ) (η : ℝ) : ℝ → E :=
  guidingMeanFromDisplacement η z cache (fun t =>
    glue m.time (causalPoint m w z cache oracle) z N t - euler z cache t)

def computedGuideForce (m : NodalMesh r) (w : CellWeights m)
    (z cache : E) (oracle : ℕ → E → E) (N : ℕ) (η t : ℝ) : E :=
  forcing η t cache
    (glue m.time (causalVelocity m w z cache oracle) 0 N (lag η t) -
      Real.exp (lag η t) • cache)

omit [Fintype ι] in
private theorem glue_at_zero_of_clock (clock : ℕ → ℝ) (cell : ℕ → ℝ → E)
    (initial : E) (h0 : ∀ j, 0 ≤ clock j) (N : ℕ) :
    glue clock cell initial N 0 = initial := by
  induction N with
  | zero => rfl
  | succ i ih => simpa only [glue,h0 i,ite_true] using ih

set_option maxHeartbeats 2600000 in
theorem computedGuide_fundamental
    (m : NodalMesh r) (w : CellWeights m) (z cache : E) (oracle : ℕ → E → E)
    (hzero : m.time 0 = 0) (hstep : ∀ i, m.time i < m.time (i+1))
    (hweight : ∀ j, Continuous (w.weight j)) {N : ℕ} (hN : 0 < N)
    {η h t : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ht0 : 0 ≤ t) (hth : t ≤ h)
    (hhN : h ≤ m.time N) :
    let mean := computedGuideMean m w z cache oracle N η
    let guide := computedGuideForce m w z cache oracle N η
    IntervalIntegrable (fun u => guide u-η • mean u) volume 0 t ∧
      (∫ u in 0..t, guide u-η • mean u) = mean t-z := by
  let pos := causalPoint m w z cache oracle
  let vel := causalVelocity m w z cache oracle
  let D := fun u => glue m.time pos z N u-euler z cache u
  let M := computedGuideMean m w z cache oracle N η
  let V := fun u => computedGuideForce m w z cache oracle N η u-η • M u
  have hclock0 (j : ℕ) : 0 ≤ m.time j :=
    hzero ▸ (strictMono_nat_of_lt_succ hstep).monotone (Nat.zero_le j)
  have hM0 : M 0 = z := by
    have hD0 : D 0 = 0 := by
      simp [D,glue_at_zero_of_clock _ _ _ hclock0,euler]
    change guidingMeanFromDisplacement η z cache D 0 = z
    have hl : lag η 0 = 0 := by simp [lag]
    simp [guidingMeanFromDisplacement,gaussianReferenceMean,hl,hD0]
  by_cases ht : t = 0
  · subst t
    simp [M,hM0]
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
  by_cases hηone : η = 1
  · subst η
    have hDer (u : ℝ) : HasDerivAt M (V u) u := by
      change HasDerivAt (guidingMeanFromDisplacement 1 z cache D)
        (computedGuideForce m w z cache oracle N 1 u -
          (1:ℝ) • guidingMeanFromDisplacement 1 z cache D u) u
      simp only [computedGuideForce,forcing_one,one_smul]
      exact guideMean_hasDerivAt_one u z cache D
    have hM : Continuous M := continuous_iff_continuousAt.mpr fun u => (hDer u).continuousAt
    have hV : Continuous V := by
      change Continuous (fun u => computedGuideForce m w z cache oracle N 1 u - (1:ℝ) • M u)
      simp only [computedGuideForce,forcing_one,one_smul]
      have hs : Continuous (fun u : ℝ => 2*Real.exp u) := continuous_const.mul Real.continuous_exp
      exact (hs.smul continuous_const).sub hM
    refine ⟨hV.intervalIntegrable _ _,?_⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hDer u)
      (hV.intervalIntegrable _ _),hM0]
  · have hηlt : η < 1 := lt_of_le_of_ne hη1 hηone
    let c := 1-η
    have hc : 0 < c := sub_pos.mpr hηlt
    have hc1 : c ≤ 1 := by dsimp [c]; linarith
    let clk := fun i => m.time i/c
    let Dcell := fun i u => pos i u-euler z cache u
    let cell := fun i => guidingMeanFromDisplacement η z cache (Dcell i)
    let rate := fun i u => forcing η u cache
      (vel i (lag η u)-Real.exp (lag η u) • cache)-η • cell i u
    let knots := fun i => gaussianReferenceMean η (clk i) z cache
      (position m z cache oracle i-euler z cache (m.time i))
    have hclk0 : clk 0 = 0 := by simp [clk,hzero]
    have hclk (i : ℕ) : clk i < clk (i+1) := div_lt_div_of_pos_right (hstep i) hc
    have hlag (i : ℕ) : lag η (clk i) = m.time i := by
      change c*(m.time i/c) = _
      field_simp [hc.ne']
    have hki : z = knots 0 := by
      simp [knots,clk,hzero,euler,gaussianReferenceMean]
    have hleft (i : ℕ) : cell i (clk i) = knots i := by
      unfold cell guidingMeanFromDisplacement Dcell knots
      unfold pos
      rw [hlag,causalPoint_left _ _ _ _ _ _ hzero]
    have hright (i : ℕ) : cell i (clk (i+1)) = knots (i+1) := by
      unfold cell guidingMeanFromDisplacement Dcell knots
      unfold pos
      rw [hlag,causalPoint_right _ _ _ _ _ _ (ne_of_gt (hstep i))]
    have hd (i : ℕ) (u : ℝ) : HasDerivAt (cell i) (rate i u) u :=
      guideMean_cell_hasDerivAt m w z cache oracle i η u (ne_of_gt (hstep i))
    have hcont (i : ℕ) : Continuous (rate i) := by
      have hM : Continuous (cell i) := continuous_iff_continuousAt.mpr fun u => (hd i u).continuousAt
      have hV : Continuous (vel i) :=
        continuous_causalVelocity m w z cache oracle i hweight
      have hLag : Continuous (lag η) := continuous_const.mul continuous_id
      have hV' : Continuous (fun u => vel i (lag η u)-Real.exp (lag η u) • cache) :=
        (hV.comp hLag).sub ((Real.continuous_exp.comp hLag).smul continuous_const)
      have hC1 : Continuous (fun u : ℝ => (1+η)*Real.exp u) :=
        continuous_const.mul Real.continuous_exp
      have hC2 : Continuous (fun u : ℝ => (1-η)*(scale η u)⁻¹) := by
        unfold scale
        simp_rw [← Real.exp_neg]
        fun_prop
      unfold rate forcing
      exact ((hC1.smul continuous_const).add (hC2.smul hV')).sub (hM.const_smul η)
    have htClk : t ≤ clk N := by
      apply (le_div_iff₀ hc).mpr
      exact ((mul_le_mul_of_nonneg_left hc1 ht0).trans_eq (mul_one t)).trans (hth.trans hhN)
    have hg := glued_prefix_fundamental clk cell rate z knots hclk0 hki hclk hleft hright
      hcont hd N t ht0 htClk
    have hmGlue (u : ℝ) (hu : 0 < u) : glue clk cell z N u = M u := by
      let ff := fun u p => gaussianReferenceMean η u z cache (p-euler z cache (lag η u))
      calc
        _ = glue clk cell (ff u z) N u :=
          glue_init_irrelevant clk cell z (ff u z) hN (hclk0 ▸ hu)
        _ = ff u (glue clk (fun i u => pos i (c*u)) z N u) :=
          glue_map_at clk (fun i u => pos i (c*u)) z ff N u
        _ = M u := by
          rw [glue_warp_positive m.time pos z hc N u]
          rfl
    have hVGlue (u : ℝ) (hu : 0 < u) : glue clk rate 0 N u = V u := by
      let FF := fun u (p : E×E) =>
        forcing η u cache (p.2-Real.exp (lag η u) • cache) -
          η • gaussianReferenceMean η u z cache (p.1-euler z cache (lag η u))
      calc
        _ = glue clk rate (FF u (z,0)) N u :=
          glue_init_irrelevant clk rate 0 (FF u (z,0)) hN (hclk0 ▸ hu)
        _ = FF u (glue clk (fun i u => (pos i (c*u),vel i (c*u))) (z,0) N u) :=
          glue_map_at clk (fun i u => (pos i (c*u),vel i (c*u))) (z,0) FF N u
        _ = V u := by
          rw [glue_pair_at,glue_warp_positive m.time pos z hc N u,
            glue_warp_positive m.time vel 0 hc N u]
          rfl
    have hEq : EqOn (glue clk rate 0 N) V (uIoc 0 t) := by
      intro u hu
      rw [uIoc_of_le ht0] at hu
      exact hVGlue u hu.1
    refine ⟨(intervalIntegrable_congr hEq).1 hg.1, ?_⟩
    rw [← intervalIntegral.integral_congr_ae (.of_forall hEq),hg.2,hmGlue t htpos]

end SqrtDiffusion.Corrector.November
