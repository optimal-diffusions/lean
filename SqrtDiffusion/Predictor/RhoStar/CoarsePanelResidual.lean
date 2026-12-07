import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseFiniteContraction
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoRowSecant
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexCorrection
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Algorithm.Execution.CoarsePanelResidual

set_option linter.unusedSectionVars false

/-! # Record-free final panel residual of the exact-score candidate at the wide ellipse

The record-free analogue of `Execution.coarseTrajectory_final_panel_residual` (`CoarsePanelResidual`)
for the wide ellipse parameter `ρ = rhoJ cρ J ≥ 26/25` of the `RhoStar` chain.  The hypothesis
`hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m` (certificates formed with the auxiliary points of
the first `m` rows at parameter `ρ`) replaces the execution record `ExactCoarseTrajectoryGoodPrefix`.
Manuscript: `lem:wide-residual` (`eq:wide-picard-residual`, `eq:real-interpolation-error`):
`‖∂_u 𝒰f - f‖ ≲ J ρ^{1-J} ‖f‖_ρ` on the interpolation panels, plus Picard contraction `4^{-K}`.

* `rhoPanelInterpolationError`: the Lobatto interpolation error `(1+2(J-1)) 2M/((ρ-1)ρ^{J-1})` at `ρ`.
* `coarseTrajectory_final_panel_residual_rho`: `‖d_J - m_u(Z^{[J]}(u))‖ ≤ rhoPanelInterpolationError M + 4^{-J} M`.
* `coarseTrajectory_final_panel_residual_wide`: for `cρ = J/25` (`ρ_* = 26/25`) the bound
  `105 J M/(26/25)^J`, `M = coarseTrajectoryFieldBound`, exactly the bound of the record-based
  `coarseTrajectory_final_panel_residual`.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution Posterior Predictor Parameters
variable (cρ : ℝ)
variable {ι : Type*} [Fintype ι] {J : ℕ} [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ) (x : EuclideanSpace ℝ ι)

/-- The actual complex field restricts to the canonical real centered field everywhere on its panel. -/
theorem coarseHullField_real_canonical (Cstar : ℝ) (hh : 0<h) (h3 : 3*h≤Real.log 2)
    (hC : 32≤Cstar) (k : ℕ) (q : Fin J) {u : ℝ} (hu : u∈directCoarsePanel J s h q) :
    coarseHullField cρ prior J s h Cstar x (coarsePriorCoefficient prior hJ s h x k) q (u:ℂ)=
      realEuclideanComplexification (canonicalCoarseField prior hJ s h k u x) := by
  have he := ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s hh q))
    (rhoJ_ge_one cρ J) hu
  have hw := hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q he
  rw [coarseHullField_real cρ prior J s h x _ q Cstar (by omega) hh (by linarith) u hw]
  congr 1
  unfold canonicalCoarseField channelMeanOffset directCenteredField
  rw [←canonicalCoarsePicard_eq_prior_hull prior hJ s h x hh k q hu]

/-- The Lobatto interpolation error at the ellipse parameter `ρ = rhoJ cρ J`, degree `J-1`. -/
def rhoPanelInterpolationError (cρ : ℝ) (J : ℕ) (M : ℝ) : ℝ :=
  (1+2*((J-1:ℕ):ℝ))*(2*M/((rhoJ cρ J-1)*(rhoJ cρ J)^(J-1)))

variable (Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι) (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

theorem coarseTrajectory_panel_interpolation_error_rho (hm : m≤J) (k : ℕ) (hk : k≤m)
    (q : Fin J) {u : ℝ} (hu : u∈directCoarsePanel J s h q) :
    ‖lobattoInterpolate hJ (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ)
      (directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
        (fun t => canonicalCoarsePicard prior hJ s h k t z) q) u-
      canonicalCoarseField prior hJ s h k u z‖≤
      rhoPanelInterpolationError cρ J (coarseTrajectoryFieldBound J b L) := by
  obtain ⟨N,rfl⟩ : ∃ N,J=N+1 := ⟨J-1,by omega⟩
  let f := coarseHullField cρ prior (N+1) s h Cstar z
    (coarsePriorCoefficient prior hJ s h z k) q
  have hf := coarseTrajectory_prefix_analytic cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps
    hepsL hm k hk q
  have hb := norm_lobattoInterpolate_error_le_of_analytic (by omega : 0<N)
    (sub_pos.mp (directCoarsePanel_width_pos (N+1) s p.step_pos q)) hu
    (rhoJ_gt_one cρ (N+1)) hf
  have hn : (fun j => f (lobattoNode (N+1) hJ (directCoarseEndpoint (N+1) s h q.castSucc)
      (directCoarseEndpoint (N+1) s h q.succ) j : ℂ))=
      fun j => realEuclideanComplexification
        (directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
          (fun t => canonicalCoarsePicard prior hJ s h k t z) q j) := by
    funext j
    exact coarseHullField_node_eq_samples cρ prior hJ s h z Cstar p.step_pos h3 hC k q j
  change ‖f (u:ℂ)-_‖≤_ at hb
  rw [hn] at hb
  have hmap := map_lobattoInterpolate hJ (directCoarseEndpoint (N+1) s h q.castSucc)
    (directCoarseEndpoint (N+1) s h q.succ)
    (directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
      (fun t => canonicalCoarsePicard prior hJ s h k t z) q) u
    realEuclideanComplexification.toLinearMap
  change realEuclideanComplexification _ = _ at hmap
  simp only [LinearIsometry.coe_toLinearMap] at hmap
  rw [←hmap] at hb
  dsimp only [f] at hb
  rw [coarseHullField_real_canonical cρ prior hJ s h z Cstar p.step_pos h3 hC k q hu,
    ←map_sub,LinearIsometry.norm_map,norm_sub_rev] at hb
  simpa only [rhoPanelInterpolationError,Nat.add_sub_cancel] using hb

theorem coarseTrajectory_consecutive_field_bound_rho (hm : m≤J) (k : ℕ) (hk : k+1≤m)
    (q : Fin J) {u : ℝ} (hu : u∈directCoarsePanel J s h q) :
    ‖canonicalCoarseField prior hJ s h (k+1) u z-
      canonicalCoarseField prior hJ s h k u z‖≤
      (1/4:ℝ)^(k+1)*coarseTrajectoryFieldBound J b L := by
  have he := ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos q))
    (rhoJ_ge_one cρ J) hu
  let rows : Bool → ℕ := fun side => if side then k+1 else k
  have hs := coarseTwoRow_field_secant cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm rows (by intro side; cases side <;> simp [rows] <;> omega) q (u:ℂ) he
  have hc := coarseTrajectory_prefix_contraction cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k (by omega) q (u:ℂ) he
  simp only [rows,ite_true,Bool.false_eq_true,ite_false] at hs
  rw [coarseHullField_real_canonical cρ prior hJ s h z Cstar p.step_pos h3 hC (k+1) q hu,
    coarseHullField_real_canonical cρ prior hJ s h z Cstar p.step_pos h3 hC k q hu,
    ←map_sub,LinearIsometry.norm_map] at hs
  have hpay : 7584*L*coarseContractionFirstBound (J := J) h b L≤
      (1/4:ℝ)*coarseTrajectoryFieldBound J b L := by
    have hb := mul_le_mul_of_nonneg_right p.twoRowContraction_margin
      (by unfold coarseTrajectoryFieldBound; positivity : 0≤coarseTrajectoryFieldBound J b L)
    unfold coarseContractionFirstBound
    nlinarith
  calc _ ≤7584*L*((1/4:ℝ)^k*coarseContractionFirstBound (J := J) h b L) :=
          hs.trans (mul_le_mul_of_nonneg_left hc (by have := p.tolerance_pos; positivity))
       _ = (1/4:ℝ)^k*(7584*L*coarseContractionFirstBound (J := J) h b L) := by ring
       _ ≤ (1/4:ℝ)^k*((1/4:ℝ)*coarseTrajectoryFieldBound J b L) :=
          mul_le_mul_of_nonneg_left hpay (by positivity)
       _ = _ := by rw [pow_succ]; ring

theorem coarseTrajectory_panel_residual_rho (hm : m≤J) (K : ℕ) (hK : 1≤K) (hKm : K≤m)
    (q : Fin J) {u : ℝ} (hu : u∈directCoarsePanel J s h q) :
    ‖coarseCanonicalPanelDerivative prior hJ s h z K q u-
      Channel.posteriorMean prior u (canonicalCoarsePicard prior hJ s h K u z)‖≤
      rhoPanelInterpolationError cρ J (coarseTrajectoryFieldBound J b L)+
        (1/4:ℝ)^K*coarseTrajectoryFieldBound J b L := by
  have hi := coarseTrajectory_panel_interpolation_error_rho cρ prior hJ s h Cstar eps L b d1 z m hg p
    h3 hC heps hepsL hm (K-1) (by omega) q hu
  have hg' := coarseTrajectory_consecutive_field_bound_rho cρ prior hJ s h Cstar eps L b d1 z m hg p
    h3 hC heps hepsL hm (K-1) (by omega) q hu
  rw [Nat.sub_add_cancel hK] at hg'
  rw [norm_sub_rev] at hg'
  have he : coarseCanonicalPanelDerivative prior hJ s h z K q u-
      Channel.posteriorMean prior u (canonicalCoarsePicard prior hJ s h K u z)=
      (coarseCanonicalPanelDerivative prior hJ s h z K q u-
        Real.exp (u-s) • Channel.posteriorMean prior s z-
        canonicalCoarseField prior hJ s h (K-1) u z)+
      (canonicalCoarseField prior hJ s h (K-1) u z-
        canonicalCoarseField prior hJ s h K u z) := by
    unfold canonicalCoarseField channelMeanOffset
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (by simpa [coarseCanonicalPanelDerivative] using hi) hg')

/-- The final candidate is row `J`, with interpolated data from row `J-1`, at ellipse parameter `ρ`. -/
theorem coarseTrajectory_final_panel_residual_rho (hmJ : m=J)
    (q : Fin J) {u : ℝ} (hu : u∈directCoarsePanel J s h q) :
    ‖coarseCanonicalPanelDerivative prior hJ s h z J q u-
      Channel.posteriorMean prior u (canonicalCoarsePicard prior hJ s h J u z)‖≤
      rhoPanelInterpolationError cρ J (coarseTrajectoryFieldBound J b L)+
        (1/4:ℝ)^J*coarseTrajectoryFieldBound J b L := by
  subst m
  exact coarseTrajectory_panel_residual_rho cρ prior hJ s h Cstar eps L b d1 z J hg p h3 hC heps hepsL
    (le_refl J) J (by omega) (le_refl J) q hu

omit hg p h3 hC heps hepsL in
/-- At `cρ = J/25` the interpolation error is the `ρ_* = 26/25` one of the record-based chain. -/
theorem rhoPanelInterpolationError_wide (hcw : cρ = (J:ℝ)/25) (M : ℝ) :
    rhoPanelInterpolationError cρ J M = coarsePanelInterpolationError (J := J) M := by
  have hw : rhoJ cρ J = 26/25 := by
    rw [hcw]; exact rhoJ_wide (RhoStarOK.J_pos (cρ := cρ))
  unfold rhoPanelInterpolationError coarsePanelInterpolationError
  rw [hw]

/-- **The wide final panel residual.**  For the fixed ellipse `ρ_* = 26/25` (`cρ = J/25`) the
literal panel derivative of the final candidate `Z^{[J]}` has residual at most
`105 J M/(26/25)^J`, `M = coarseTrajectoryFieldBound`, from the record-free certificates `RhoGood`
at the auxiliary points of all `J` rows. -/
theorem coarseTrajectory_final_panel_residual_wide (hcw : cρ = (J:ℝ)/25) (hmJ : m=J)
    (q : Fin J) {u : ℝ} (hu : u∈directCoarsePanel J s h q) :
    ‖coarseCanonicalPanelDerivative prior hJ s h z J q u-
      Channel.posteriorMean prior u (canonicalCoarsePicard prior hJ s h J u z)‖≤
      105*(J:ℝ)*coarseTrajectoryFieldBound J b L/(26/25:ℝ)^J := by
  refine (coarseTrajectory_final_panel_residual_rho cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC
    heps hepsL hmJ q hu).trans ?_
  rw [rhoPanelInterpolationError_wide cρ hcw]
  exact coarsePanel_residualBudget_le hJ (by unfold coarseTrajectoryFieldBound; positivity)

end SqrtDiffusion.RhoStar
