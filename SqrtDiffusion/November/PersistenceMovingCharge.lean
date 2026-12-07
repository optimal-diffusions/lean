import SqrtDiffusion.November.PersistenceMovingLikelihood
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 1100000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def startScoreCharge (π₀ : Measure E) [IsProbabilityMeasure π₀] (s a c p : ℝ)
    (b : E→E) (db : E→E→L[ℝ]E) (z : E) : ℝ≥0∞ :=
  ∫⁻ x,ENNReal.ofReal (exp (p*(startCornerSigned π₀ s a c z x+
    transportDivergenceTerm s (b z) (operatorTrace (db z)) z x))) ∂posterior π₀ s z

theorem measurable_startScoreCharge (π₀ : Measure E) [IsProbabilityMeasure π₀] (s a c p : ℝ)
    (b : E→E) (db : E→E→L[ℝ]E) (mb : Measurable b) (md : Measurable db) :
    Measurable (startScoreCharge π₀ s a c p b db) := by
  have mw := measurable_startCorner π₀ s a c
  have mf : Measurable (fun v : E×E => ENNReal.ofReal (exp (p*(startCornerSigned π₀ s a c v.1 v.2+
      transportDivergenceTerm s (b v.1) (operatorTrace (db v.1)) v.1 v.2)))) := by
    dsimp only [transportDivergenceTerm];fun_prop (disch := assumption)
  exact mf.lintegral_kernel_prod_right' (κ:=posterior π₀ s)

theorem persistence_displaced_charge (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    {s K p a c L B₀ B₁ ε M : ℝ} (hp : 0≤p) (ha : 0≤a) (hL : 0≤L) (h₁ : 0≤B₁)
    (he : ε<1) (S : Set E) (hS : MeasurableSet S) (good : S⊆startP1 π₀ s K)
    (low : ∀ z∈S,sqrt (covarianceEnergy π₀ s z)≤L)
    (b : E→E) (db : E→E→L[ℝ]E) (mb : Measurable b) (mdb : Measurable db)
    (dif : ∀ z∈S,HasFDerivWithinAt b (db z) S z)
    (amp : ∀ z∈S,‖b z‖≤B₀) (grad : ∀ z∈S,transportHS (db z)≤B₁^2) :
    let k := 4*p
    let w := k*|c|+k^2*a^2
    (∀ z∈S,∀ z'∈S,k*‖b z'-b z‖≤ε*‖(z'-z)+(k*a) • (posteriorMean π₀ s z'-posteriorMean π₀ s z)‖) →
    k*(a*L+B₁)≤1/2 → w≤1/32 → k*|c| * (32*K)+k^2*B₀^2+4*k^2*(a^2*L^2+B₁^2)+32*w*K≤M →
    (∫⁻ z in S,(∫⁻ x,ENNReal.ofReal (exp (p*(startCornerSigned π₀ s a c z x+
        ⟪posteriorFluctuation π₀ s z x,b z⟫_ℝ))) ∂posterior π₀ s z) ∂outputLaw π₀ s)≤
      2*(1+ENNReal.ofReal (exp M)) := by
  intro k w two small prec cal
  let μ := outputLaw π₀ s
  let P := startScoreCharge π₀ s a c (2*p) b db
  let N := startScoreCharge π₀ s a c (2*p) (-b) (-db)
  have k0 : 0≤k := by dsimp [k];positivity
  have plus := persistence_moving_score_transport π₀ hπ k0 ha hL h₁ he S hS good low b db mb mdb dif amp grad two small prec
  have hg z (hz : z∈S) : transportHS ((-db) z)≤B₁^2 := by
    have eq : -(db z)=(-1:ℝ) • db z := by
      ext1 y
      change -(db z y)=(-1:ℝ) • db z y
      module
    change transportHS (-(db z))≤B₁^2
    rw [eq,transportHS_smul];simpa using grad z hz
  have minus := persistence_moving_score_transport π₀ hπ k0 ha hL h₁ he S hS good low (-b) (-db) mb.neg mdb.neg
    (fun z hz => (dif z hz).neg) (fun z hz => by simpa using amp z hz) hg
    (fun z hz z' hz' => by
      change k*‖-(b z')- -(b z)‖≤_
      rw [show -(b z')- -(b z)= -(b z'-b z) by abel,norm_neg]
      exact two z hz z' hz') small prec
  have kp (y : ℝ) : k*y/2=2*p*y := by dsimp [k];ring
  have plus' : (∫⁻ z in S,P z ∂μ)≤1+ENNReal.ofReal (exp M) := by
    apply le_trans _ (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr cal)))
    simpa only [P,startScoreCharge,transportDivergenceTerm,kp] using plus
  have minus' : (∫⁻ z in S,N z ∂μ)≤1+ENNReal.ofReal (exp M) := by
    apply le_trans _ (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr cal)))
    simpa only [N,startScoreCharge,transportDivergenceTerm,kp] using minus
  have dom z := transport_conditional_signed_pair π₀ s a c hp z (b z) (operatorTrace (db z))
  have negV (z x : E) : startCornerSigned π₀ s a c z x+
      transportDivergenceTerm s ((-b) z) (operatorTrace ((-db) z)) z x=
      startCornerSigned π₀ s a c z x-transportDivergenceTerm s (b z) (operatorTrace (db z)) z x := by
    simp [transportDivergenceTerm];ring
  have bound z : (∫⁻ x,ENNReal.ofReal (exp (p*(startCornerSigned π₀ s a c z x+
      ⟪posteriorFluctuation π₀ s z x,b z⟫_ℝ))) ∂posterior π₀ s z)≤P z+N z := by
    simpa only [P,N,startScoreCharge,negV] using dom z
  apply (lintegral_mono (μ:=μ.restrict S) bound).trans
  rw [lintegral_add_left (measurable_startScoreCharge π₀ s a c (2*p) b db mb mdb),two_mul (1+ENNReal.ofReal (exp M))]
  exact add_le_add plus' minus'
end SqrtDiffusion.November
