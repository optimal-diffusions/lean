import SqrtDiffusion.November.PersistenceZeroExitMass
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 1200000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Gaussian transport for a moving, signed spatial displacement, including
Jacobian, remainder, and the physical posterior. The two-start condition
is imposed only on retained starts and in the expanded-start metric. -/
theorem persistence_moving_score_transport (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) {s K k a c L B₀ B₁ ε : ℝ} (hk : 0≤k) (ha : 0≤a) (hL : 0≤L)
    (h₁ : 0≤B₁) (he : ε<1) (S : Set E) (hS : MeasurableSet S)
    (good : S⊆startP1 π₀ s K) (low : ∀ z∈S,sqrt (covarianceEnergy π₀ s z)≤L)
    (b : E→E) (db : E→E→L[ℝ]E) (mb : Measurable b) (mdb : Measurable db)
    (dif : ∀ z∈S,HasFDerivWithinAt b (db z) S z)
    (amp : ∀ z∈S,‖b z‖≤B₀) (grad : ∀ z∈S,transportHS (db z)≤B₁^2)
    (two : ∀ z∈S,∀ z'∈S,k*‖b z'-b z‖≤ε*‖(z'-z)+(k*a) • (posteriorMean π₀ s z'-posteriorMean π₀ s z)‖)
    (small : k*(a*L+B₁)≤1/2) (prec : k*|c|+k^2*a^2≤1/32) :
    let G := fun z (x:E) => z-exp s • x
    let V := fun z x => ⟪G z x,b z⟫_ℝ-operatorTrace (db z)
    let w := k*|c|+k^2*a^2
    let B := k*|c| * (32*K)+k^2*B₀^2+4*k^2*(a^2*L^2+B₁^2)
    (∫⁻ z in S,(∫⁻ x,ENNReal.ofReal (exp (k*(startCornerSigned π₀ s a c z x+V z x)/2))
      ∂posterior π₀ s z) ∂outputLaw π₀ s)≤1+ENNReal.ofReal (exp (B+32*w*K)) := by
  classical
  intro G V w B
  let U := posteriorFluctuation π₀ s
  let C := posteriorCovariance π₀ s
  let v := fun p : E×E => a • U p.1 p.2+b p.1
  let D := fun p : E×E => (-a) • C p.1+db p.1
  let q := fun p : E×E => c*(‖U p.1 p.2‖^2-operatorTrace (C p.1))
  have mU : Measurable (fun p : E×E => U p.1 p.2) := by
    convert (measurable_posteriorFluctuation π₀).comp (show Measurable (fun p : E×E => ((s,p.1),p.2)) by fun_prop) using 1
    rfl
  have mC : Measurable (fun p : E×E => C p.1) := by
    convert (measurable_posteriorCovariance π₀).comp (show Measurable (fun p : E×E => (s,p.1)) by fun_prop) using 1
    rfl
  have cs z (hz : z∈S) : covarianceEnergy π₀ s z≤L^2 := by
    simpa only [sq_sqrt (covarianceEnergy_nonneg π₀ s z)] using pow_le_pow_left₀ (sqrt_nonneg _) (low z hz) 2
  have sm z (hz : z∈S) x : ‖(-k) • D (z,x)‖≤1/2 := by
    have cn := transport_opNorm_le (C z) hL ((transportHS_covariance π₀ s z).trans_le (cs z hz))
    have bn := transport_opNorm_le _ h₁ (grad z hz)
    have mn := norm_add_le ((-a) • C z) (db z)
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ha] at mn
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hk]
    apply (mul_le_mul_of_nonneg_left (mn.trans (add_le_add (mul_le_mul_of_nonneg_left cn ha) bn)) hk).trans small
  have der x g (hg : exp s • x+g∈S) : HasFDerivWithinAt (fun y => v (exp s • x+y,x))
      (D (exp s • x+g,x)) {y | exp s • x+y∈S} g := by
    let Y := exp s • x
    let R := {y | Y+y∈S}
    have tr := (hasFDerivAt_id (𝕜:=ℝ) g).const_add Y
    have dm := (hasFDerivAt_posteriorMean π₀ hπ s (Y+g)).comp g tr
    have bb := (dif (Y+g) hg).comp g (tr.hasFDerivWithinAt (s:=R)) (fun _ h => h)
    convert (((dm.const_sub Y).const_smul a).hasFDerivWithinAt (s:=R)).add bb using 1
    · rfl
    · ext1 y
      change (-a) • C (Y+g) y+db (Y+g) y = a • (-(C (Y+g) y))+db (Y+g) y
      module
  have inj x : InjOn (fun g => g-k • v (exp s • x+g,x)) {g | exp s • x+g∈S} := by
    let Y := exp s • x
    have base := persistence_signed_injOn π₀ hπ s Y (u:=k*a) (ε:=ε) (mul_nonneg hk ha) he S
      (fun z => k • b z) (fun z hz z' hz' => by
        rw [←smul_sub,norm_smul,Real.norm_of_nonneg hk];exact two z hz z' hz')
    intro g hg g' hg' eq
    apply add_left_cancel (a:=Y)
    apply base hg hg'
    simp only [v,U,posteriorFluctuation,smul_add,smul_smul] at eq
    simpa [Y,sub_sub] using eq
  have quad z (hz : z∈S) x : k*q (z,x)+k^2*‖v (z,x)‖^2/2+2*transportHS ((-k) • D (z,x))≤
      B+w*‖U z x‖^2 := by
    have c0 := trace_posteriorCovariance_nonneg π₀ s z
    have cb := transport_start_trace π₀ (good hz)
    have pQ : c*(‖U z x‖^2-operatorTrace (C z))≤|c| * (‖U z x‖^2+32*K) := by
      nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg ‖U z x‖),
        mul_le_mul_of_nonneg_right (neg_le_abs c) c0,mul_le_mul_of_nonneg_left cb (abs_nonneg c)]
    have vn := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a • U z x) (b z)) 2
    rw [norm_smul,Real.norm_of_nonneg ha] at vn
    have ve : ‖v (z,x)‖^2≤2*(a^2*‖U z x‖^2+B₀^2) := by
      dsimp only [v]
      nlinarith only [vn,sq_nonneg (a*‖U z x‖-‖b z‖),pow_le_pow_left₀ (norm_nonneg _) (amp z hz) 2]
    have hsD := transportHS_add_le ((-a) • C z) (db z)
    rw [transportHS_smul,neg_sq,transportHS_covariance] at hsD
    have ed : transportHS (D (z,x))≤2*(a^2*L^2+B₁^2) := by
      apply hsD.trans
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (cs z hz) (sq_nonneg a)) (grad z hz)) (by norm_num)
    rw [transportHS_smul,neg_sq]
    dsimp only [B,w,q]
    nlinarith only [mul_le_mul_of_nonneg_left pQ hk,mul_le_mul_of_nonneg_left ve (sq_nonneg k),
      mul_le_mul_of_nonneg_left ed (sq_nonneg k)]
  have mw : 0≤w := by dsimp only [w];positivity
  have mD : Measurable D := by
    apply Measurable.add _ (mdb.comp measurable_fst)
    exact mC.const_smul (-a)
  have mt : Measurable (fun p : E×E => operatorTrace (C p.1)) := (operatorTrace (ι:=ι)).continuous.measurable.comp mC
  have mq : Measurable q := ((mU.norm.pow_const 2).sub mt).const_mul c
  have main := transport_signed_moment π₀ S hS good ⟨mw,prec⟩ v D q
    (by dsimp only [v];fun_prop (disch := assumption)) mD mq sm der inj quad
  have id z x : ⟪z-exp s • x,v (z,x)⟫_ℝ-operatorTrace (D (z,x))+q (z,x)=startCornerSigned π₀ s a c z x+V z x := by
    dsimp only [v,D,q,startCornerSigned,V,U,C,G]
    rw [inner_add_right,real_inner_smul_right,map_add,map_smul,smul_eq_mul];ring
  simpa only [id] using main
end SqrtDiffusion.November
