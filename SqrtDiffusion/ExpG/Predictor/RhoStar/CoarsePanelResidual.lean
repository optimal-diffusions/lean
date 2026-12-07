import SqrtDiffusion.Predictor.RhoStar.CoarsePanelResidual
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseFiniteContraction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoRowSecant
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexCorrection
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # The wide final panel residual from the exponent-generic certificates `RhoGood ϑ`

Exponent-generic copy of `RhoStar.coarseTrajectory_final_panel_residual_wide` (`Predictor/RhoStar/CoarsePanelResidual`):
the hypothesis is the record-free `RhoStar.ExpG.RhoGood ϑ cρ` (own-centered exponential moments with a free exponent
`ϑ ∈ [ϑ_lo, 1/32]`) and `ExpG.CoarseTrajectoryScale ϑ`; the conclusion is the same `105 J M/(26/25)^J`. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SqrtDiffusion.RhoStar.ExpG
open SqrtDiffusion.RhoStar
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.Algorithm.Execution Posterior Predictor Parameters
variable {ϑ : ℝ}
variable (cρ : ℝ)
variable {ι : Type*} [Fintype ι] {J : ℕ} [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ) (x : EuclideanSpace ℝ ι)
variable (Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι) (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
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
  rw [RhoStar.coarseHullField_real_canonical cρ prior hJ s h z Cstar p.step_pos h3 hC k q hu,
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
  rw [RhoStar.coarseHullField_real_canonical cρ prior hJ s h z Cstar p.step_pos h3 hC (k+1) q hu,
    RhoStar.coarseHullField_real_canonical cρ prior hJ s h z Cstar p.step_pos h3 hC k q hu,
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

end SqrtDiffusion.RhoStar.ExpG
