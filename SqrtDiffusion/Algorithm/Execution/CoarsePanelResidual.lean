import SqrtDiffusion.Algorithm.Execution.CoarseFiniteContraction
import SqrtDiffusion.Algorithm.Execution.CoarseStoredDerivative
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.AnalyticInterpolationError

/-! # Actual closed-panel derivatives and finite-prefix residual

Row K uses samples of row K-1. Only the original good prefix through m is
used, with 1 <= K <= m <= J. Startup and source numerical absorption are
separate theorems; no derivative is used without its genuine witness.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SqrtDiffusion.Predictor

theorem map_lobattoInterpolate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {J : ℕ} (hJ : 2≤J)
    (a b : ℝ) (v : Fin J → E) (u : ℝ) (l : E →ₗ[ℝ] F) :
    l (lobattoInterpolate hJ a b v u)=lobattoInterpolate hJ a b (fun j => l (v j)) u := by
  simp only [lobattoInterpolate,vectorInterpolate,map_sum,map_smul]

end SqrtDiffusion.Predictor
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ) (x : EuclideanSpace ℝ ι)

/-- Literal derivative value of the K-th actual row on the indicated panel. -/
def coarseCanonicalPanelDerivative (K : ℕ) (q : Fin J) (u : ℝ) : EuclideanSpace ℝ ι :=
  Real.exp (u-s) • Channel.posteriorMean prior s x +
    lobattoInterpolate hJ (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ)
      (directCoarseSamples hJ s h (Channel.posteriorMean prior s x) (Channel.posteriorMean prior)
        (fun t => canonicalCoarsePicard prior hJ s h (K-1) t x) q) u

theorem hasDerivWithinAt_canonicalCoarsePicard_panel (hh : 0<h) (K : ℕ) (hK : 1≤K)
    (q : Fin J) {u : ℝ} (hu : u∈directCoarsePanel J s h q) :
    HasDerivWithinAt (fun t => canonicalCoarsePicard prior hJ s h K t x)
      (coarseCanonicalPanelDerivative prior hJ s h x K q u) (directCoarsePanel J s h q) u := by
  cases K with
  | zero => omega
  | succ k =>
    simpa only [canonicalCoarsePicard,directCoarsePicard,coarseCanonicalPanelDerivative,
      Nat.add_sub_cancel] using hasDerivWithinAt_directCoarseUpdate hJ s hh x
        (Channel.posteriorMean prior s x) (Channel.posteriorMean prior)
        (fun t => canonicalCoarsePicard prior hJ s h k t x) q hu

theorem hasDerivAt_canonicalCoarsePicard_panel (hh : 0<h) (K : ℕ) (hK : 1≤K)
    (q : Fin J) {u : ℝ} (hu : u∈directCoarsePanelInterior J s h q) :
    HasDerivAt (fun t => canonicalCoarsePicard prior hJ s h K t x)
      (coarseCanonicalPanelDerivative prior hJ s h x K q u) u := by
  cases K with
  | zero => omega
  | succ k =>
    simpa only [canonicalCoarsePicard,directCoarsePicard,coarseCanonicalPanelDerivative,
      Nat.add_sub_cancel] using hasDerivAt_directCoarseUpdate hJ s hh x
        (Channel.posteriorMean prior s x) (Channel.posteriorMean prior)
        (fun t => canonicalCoarsePicard prior hJ s h k t x) q hu

theorem coarseCanonicalPanelDerivative_leftEndpoint (hh : 0<h) (K : ℕ) (q : Fin J) :
    coarseCanonicalPanelDerivative prior hJ s h x K q (directCoarseEndpoint J s h q.castSucc)=
      Channel.posteriorMean prior (directCoarseEndpoint J s h q.castSucc)
        (canonicalCoarsePicard prior hJ s h (K-1) (directCoarseEndpoint J s h q.castSucc) x) := by
  have hn := lobattoInterpolate_at_node hJ (sub_pos.mp (directCoarsePanel_width_pos J s hh q))
    (directCoarseSamples hJ s h (Channel.posteriorMean prior s x) (Channel.posteriorMean prior)
      (fun t => canonicalCoarsePicard prior hJ s h (K-1) t x) q) ⟨0,by omega⟩
  rw [lobattoNode_first] at hn
  unfold coarseCanonicalPanelDerivative
  rw [hn]
  simp only [directCoarseSamples,lobattoNode_first,directCenteredField]
  abel

theorem coarseCanonicalPanelDerivative_rightEndpoint (hh : 0<h) (K : ℕ) (q : Fin J) :
    coarseCanonicalPanelDerivative prior hJ s h x K q (directCoarseEndpoint J s h q.succ)=
      Channel.posteriorMean prior (directCoarseEndpoint J s h q.succ)
        (canonicalCoarsePicard prior hJ s h (K-1) (directCoarseEndpoint J s h q.succ) x) := by
  have hn := lobattoInterpolate_at_node hJ (sub_pos.mp (directCoarsePanel_width_pos J s hh q))
    (directCoarseSamples hJ s h (Channel.posteriorMean prior s x) (Channel.posteriorMean prior)
      (fun t => canonicalCoarsePicard prior hJ s h (K-1) t x) q) ⟨J-1,by omega⟩
  rw [lobattoNode_last] at hn
  unfold coarseCanonicalPanelDerivative
  rw [hn]
  simp only [directCoarseSamples,lobattoNode_last,directCenteredField]
  abel

/-- The panel derivative is the actual right derivative at its left endpoint. -/
theorem hasDerivWithinAt_canonicalCoarsePicard_right (hh : 0<h) (K : ℕ) (hK : 1≤K) (q : Fin J) :
    let t := directCoarseEndpoint J s h q.castSucc
    HasDerivWithinAt (fun u => canonicalCoarsePicard prior hJ s h K u x)
      (coarseCanonicalPanelDerivative prior hJ s h x K q t) (Ici t) t := by
  dsimp only
  rw [coarseCanonicalPanelDerivative_leftEndpoint prior hJ s h x hh]
  cases K with
  | zero => omega
  | succ k =>
    simpa only [canonicalCoarsePicard,directCoarsePicard,Nat.add_sub_cancel] using
      hasDerivWithinAt_directCoarseUpdate_right hJ s hh x (Channel.posteriorMean prior s x)
        (Channel.posteriorMean prior) (fun u => canonicalCoarsePicard prior hJ s h k u x) q

/-- The panel derivative is the actual left derivative at its right endpoint. -/
theorem hasDerivWithinAt_canonicalCoarsePicard_left (hh : 0<h) (K : ℕ) (hK : 1≤K) (q : Fin J) :
    let t := directCoarseEndpoint J s h q.succ
    HasDerivWithinAt (fun u => canonicalCoarsePicard prior hJ s h K u x)
      (coarseCanonicalPanelDerivative prior hJ s h x K q t) (Iic t) t := by
  dsimp only
  rw [coarseCanonicalPanelDerivative_rightEndpoint prior hJ s h x hh]
  cases K with
  | zero => omega
  | succ k =>
    simpa only [canonicalCoarsePicard,directCoarsePicard,Nat.add_sub_cancel] using
      hasDerivWithinAt_directCoarseUpdate_left hJ s hh x (Channel.posteriorMean prior s x)
        (Channel.posteriorMean prior) (fun u => canonicalCoarsePicard prior hJ s h k u x) q

/-- The actual complex field restricts to the canonical real centered field everywhere on its panel. -/
theorem coarseHullField_real_canonical (Cstar : ℝ) (hh : 0<h) (h3 : 3*h≤Real.log 2)
    (hC : 32≤Cstar) (k : ℕ) (q : Fin J) {u : ℝ} (hu : u∈directCoarsePanel J s h q) :
    coarseHullField prior J s h Cstar x (coarsePriorCoefficient prior hJ s h x k) q (u:ℂ)=
      realEuclideanComplexification (canonicalCoarseField prior hJ s h k u x) := by
  have he := ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s hh q))
    (by norm_num : (1:ℝ)≤26/25) hu
  have hw := hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q he
  rw [coarseHullField_real prior J s h x _ q Cstar (by omega) hh (by linarith) u hw]
  congr 1
  unfold canonicalCoarseField channelMeanOffset directCenteredField
  rw [←canonicalCoarsePicard_eq_prior_hull prior hJ s h x hh k q hu]

/-- The interpolation term has exactly the original degree J-1. -/
def coarsePanelInterpolationError (M : ℝ) : ℝ :=
  (1+2*((J-1:ℕ):ℝ))*(2*M/(((26/25:ℝ)-1)*(26/25:ℝ)^(J-1)))

/-- Final-row arithmetic retains degree J-1 and the geometric tail of row J. -/
theorem coarsePanel_residualBudget_le (hcount : 2≤J) {M : ℝ} (hM : 0≤M) :
    coarsePanelInterpolationError (J := J) M+(1/4:ℝ)^J*M≤
      105*(J:ℝ)*M/(26/25:ℝ)^J := by
  obtain ⟨N,rfl⟩ : ∃ N,J=N+1 := ⟨J-1,by omega⟩
  have hpow : 0<(26/25:ℝ)^N := by positivity
  have he : coarsePanelInterpolationError (J := N+1) M*(26/25:ℝ)^(N+1)=
      (104*((N+1:ℕ):ℝ)-52)*M := by
    unfold coarsePanelInterpolationError
    rw [Nat.add_sub_cancel,pow_succ]
    push_cast
    field_simp
    ring
  have ht : (1/4:ℝ)^(N+1)*(26/25:ℝ)^(N+1)≤1 := by
    rw [←mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  apply (le_div_iff₀ (by positivity : 0<(26/25:ℝ)^(N+1))).2
  rw [add_mul,he]
  have hh := mul_le_mul_of_nonneg_right ht hM
  have hJreal : (1:ℝ)≤((N+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1≤N+1)
  nlinarith

variable (Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

theorem coarseTrajectory_panel_interpolation_error (hm : m≤J) (k : ℕ) (hk : k≤m)
    (q : Fin J) {u : ℝ} (hu : u∈directCoarsePanel J s h q) :
    ‖lobattoInterpolate hJ (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ)
      (directCoarseSamples hJ s h (Channel.posteriorMean prior s (z w)) (Channel.posteriorMean prior)
        (fun t => canonicalCoarsePicard prior hJ s h k t (z w)) q) u-
      canonicalCoarseField prior hJ s h k u (z w)‖≤
      coarsePanelInterpolationError (J := J) (coarseTrajectoryFieldBound J b L) := by
  obtain ⟨N,rfl⟩ : ∃ N,J=N+1 := ⟨J-1,by omega⟩
  let f := coarseHullField prior (N+1) s h Cstar (z w)
    (coarsePriorCoefficient prior hJ s h (z w) k) q
  have hf := coarseTrajectory_prefix_analytic prior hJ s h Cstar eps L b d1 z g0 g1 gs
    w m hg p h3 hC heps hepsL hm k hk q
  have hb := norm_lobattoInterpolate_error_le_of_analytic (by omega : 0<N)
    (sub_pos.mp (directCoarsePanel_width_pos (N+1) s p.step_pos q)) hu
    (by norm_num : (1:ℝ)<26/25) hf
  have hn : (fun j => f (lobattoNode (N+1) hJ (directCoarseEndpoint (N+1) s h q.castSucc)
      (directCoarseEndpoint (N+1) s h q.succ) j : ℂ))=
      fun j => realEuclideanComplexification
        (directCoarseSamples hJ s h (Channel.posteriorMean prior s (z w)) (Channel.posteriorMean prior)
          (fun t => canonicalCoarsePicard prior hJ s h k t (z w)) q j) := by
    funext j
    exact coarseHullField_node_eq_samples prior hJ s h (z w) Cstar p.step_pos h3 hC k q j
  change ‖f (u:ℂ)-_‖≤_ at hb
  rw [hn] at hb
  have hmap := map_lobattoInterpolate hJ (directCoarseEndpoint (N+1) s h q.castSucc)
    (directCoarseEndpoint (N+1) s h q.succ)
    (directCoarseSamples hJ s h (Channel.posteriorMean prior s (z w)) (Channel.posteriorMean prior)
      (fun t => canonicalCoarsePicard prior hJ s h k t (z w)) q) u
    realEuclideanComplexification.toLinearMap
  change realEuclideanComplexification _ = _ at hmap
  simp only [LinearIsometry.coe_toLinearMap] at hmap
  rw [←hmap] at hb
  dsimp only [f] at hb
  rw [coarseHullField_real_canonical prior hJ s h (z w) Cstar p.step_pos h3 hC k q hu,
    ←map_sub,LinearIsometry.norm_map,norm_sub_rev] at hb
  simpa only [coarsePanelInterpolationError,Nat.add_sub_cancel] using hb

theorem coarseTrajectory_panel_centered_derivative (hm : m≤J) (K : ℕ) (hK : 1≤K) (hKm : K≤m)
    (q : Fin J) {u : ℝ} (hu : u∈directCoarsePanel J s h q) :
    ‖coarseCanonicalPanelDerivative prior hJ s h (z w) K q u-
      Real.exp (u-s) • Channel.posteriorMean prior s (z w)‖≤
      lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L := by
  obtain ⟨N,rfl⟩ : ∃ N,J=N+1 := ⟨J-1,by omega⟩
  let v := directCoarseSamples hJ s h (Channel.posteriorMean prior s (z w)) (Channel.posteriorMean prior)
    (fun t => canonicalCoarsePicard prior hJ s h (K-1) t (z w)) q
  have hv : ‖v‖≤coarseTrajectoryFieldBound (N+1) b L := by
    apply (pi_norm_le_iff_of_nonneg (by unfold coarseTrajectoryFieldBound; positivity)).2
    intro j
    exact coarseTrajectory_prefix_samples_bound prior hJ s h Cstar eps L b d1 z g0 g1 gs
      w m hg p h3 hC heps hepsL hm (K-1) (by omega) q j
  have hb := (norm_lobattoInterpolate_le_log (by omega : 0<N)
    (sub_pos.mp (directCoarsePanel_width_pos (N+1) s p.step_pos q)) hu v).trans
      (mul_le_mul_of_nonneg_left hv (by simpa [lebesgueLog] using lebesgueLog_nonneg N))
  simpa only [coarseCanonicalPanelDerivative,add_sub_cancel_left,Nat.add_sub_cancel,lebesgueLog] using hb

theorem coarseTrajectory_consecutive_field_bound (hm : m≤J) (k : ℕ) (hk : k+1≤m)
    (q : Fin J) {u : ℝ} (hu : u∈directCoarsePanel J s h q) :
    ‖canonicalCoarseField prior hJ s h (k+1) u (z w)-
      canonicalCoarseField prior hJ s h k u (z w)‖≤
      (1/4:ℝ)^(k+1)*coarseTrajectoryFieldBound J b L := by
  have he := ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos q))
    (by norm_num : (1:ℝ)≤26/25) hu
  let rows : Bool → ℕ := fun side => if side then k+1 else k
  have hs := coarseTwoRow_field_secant prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm rows (by intro side; cases side <;> simp [rows] <;> omega) q (u:ℂ) he
  have hc := coarseTrajectory_prefix_contraction prior hJ s h Cstar eps L b d1 z g0 g1 gs
    w m hg p h3 hC heps hepsL hm k (by omega) q (u:ℂ) he
  simp only [rows,ite_true,Bool.false_eq_true,ite_false] at hs
  rw [coarseHullField_real_canonical prior hJ s h (z w) Cstar p.step_pos h3 hC (k+1) q hu,
    coarseHullField_real_canonical prior hJ s h (z w) Cstar p.step_pos h3 hC k q hu,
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

theorem coarseTrajectory_panel_residual (hm : m≤J) (K : ℕ) (hK : 1≤K) (hKm : K≤m)
    (q : Fin J) {u : ℝ} (hu : u∈directCoarsePanel J s h q) :
    ‖coarseCanonicalPanelDerivative prior hJ s h (z w) K q u-
      Channel.posteriorMean prior u (canonicalCoarsePicard prior hJ s h K u (z w))‖≤
      coarsePanelInterpolationError (J := J) (coarseTrajectoryFieldBound J b L)+
        (1/4:ℝ)^K*coarseTrajectoryFieldBound J b L := by
  have hi := coarseTrajectory_panel_interpolation_error prior hJ s h Cstar eps L b d1 z g0 g1 gs
    w m hg p h3 hC heps hepsL hm (K-1) (by omega) q hu
  have hg' := coarseTrajectory_consecutive_field_bound prior hJ s h Cstar eps L b d1 z g0 g1 gs
    w m hg p h3 hC heps hepsL hm (K-1) (by omega) q hu
  rw [Nat.sub_add_cancel hK] at hg'
  rw [norm_sub_rev] at hg'
  have he : coarseCanonicalPanelDerivative prior hJ s h (z w) K q u-
      Channel.posteriorMean prior u (canonicalCoarsePicard prior hJ s h K u (z w))=
      (coarseCanonicalPanelDerivative prior hJ s h (z w) K q u-
        Real.exp (u-s) • Channel.posteriorMean prior s (z w)-
        canonicalCoarseField prior hJ s h (K-1) u (z w))+
      (canonicalCoarseField prior hJ s h (K-1) u (z w)-
        canonicalCoarseField prior hJ s h K u (z w)) := by
    unfold canonicalCoarseField channelMeanOffset
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (by simpa [coarseCanonicalPanelDerivative] using hi) hg')

/-- The actual final candidate is row J, with interpolated data from row J-1. -/
theorem coarseTrajectory_final_panel_residual (hmJ : m=J)
    (q : Fin J) {u : ℝ} (hu : u∈directCoarsePanel J s h q) :
    ‖coarseCanonicalPanelDerivative prior hJ s h (z w) J q u-
      Channel.posteriorMean prior u (canonicalCoarsePicard prior hJ s h J u (z w))‖≤
      105*(J:ℝ)*coarseTrajectoryFieldBound J b L/(26/25:ℝ)^J := by
  subst m
  exact (coarseTrajectory_panel_residual prior hJ s h Cstar eps L b d1 z g0 g1 gs
    w J hg p h3 hC heps hepsL (le_refl J) J (by omega) (le_refl J) q hu).trans
      (coarsePanel_residualBudget_le hJ (by unfold coarseTrajectoryFieldBound; positivity))

end SqrtDiffusion.Algorithm.Execution
