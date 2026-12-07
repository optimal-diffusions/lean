import SqrtDiffusion.November.PersistenceGuideCalibration
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
theorem persistence_guide_reverse_high (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s η p ch L Cclip Cn Cd cA Cf K₀ D2 B d1 T A : ℝ} (hD : 0≤D)
    (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (hc : ch∈Ioc 0 (1/128:ℝ)) (hL : 1≤L) (he : η∈Ioc 0 1)
    (hK₀ : 1≤K₀) (hB : 0≤B) (coarse : η*d1≤L) (upper : D2≤B*d1)
    (tune : 72*ch*B≤1) (offset : (Cd*(cA*sqrt L))^2≤D2)
    (hN : 0≤Cn) (hV : 0≤Cd*cA) (hC : 0<Cclip) (hA : 0≤A)
    (clip : 16*(162*Cn*sqrt ch+6*(Cd*cA))≤Cclip) (energy : 3*ch*Cclip^2≤2)
    (z : E) (p1 : z∈startP1 π₀ s K₀) (hT : 0<T) :
    let γ : ℝ := 1/4096
    let sh := ch/(4*p)
    let h := 4*sh/L
    let K := 4*K₀+128*(h*(Cd*(cA*sqrt L)))^2
    8*K≤γ*D2 → 8*exp 3*(exp 1*Cf^2+16/γ^2)≤(A/16)^2 →
    PersistenceNumeratorBound π₀ (4*p) γ K D2 Cf Cn L →
    ∀ lag : T≤h,
    let hh := hT.trans_le lag
    let st : s≤s+h := by linarith
    PersistenceRealGuide π₀ hD hm s h η (Cd*(cA*sqrt L)) (Cf*L) hh.le z →
    (reversePathKernel π₀ hD hm he.1.le st z).real
      {w | A*L/16<sqrt (covarianceEnergy π₀ (s+T) (w ⟨s+T,by linarith,by linarith⟩))}≤6*(exp 1+1)*exp (-p) := by
  intro γ sh h K lower cal sharp lag hh st guide
  have pg : 0<γ := by norm_num [γ]
  have pk : 1≤K := by dsimp only [K];nlinarith only [hK₀,sq_nonneg (h*(Cd*(cA*sqrt L)))]
  have pp := zero_lt_one.trans_le hp
  have pl := zero_lt_one.trans_le hL
  have mesh : h*p*L=ch := by dsimp [h,sh];field_simp
  have short : h≤1/128 := by
    apply le_trans _ hc.2
    rw [←mesh]
    exact (le_mul_of_one_le_right hh.le hp).trans (le_mul_of_one_le_right (mul_nonneg hh.le pp.le) hL)
  have hc1 : ch∈Ioc 0 1 := ⟨hc.1,by linarith [hc.2]⟩
  have flow v (hv : v∈Icc 0 ((1-η)*h)) := persistence_real_centered_exp π₀ hD hm hh short (zero_le_one.trans hK₀) z p1
    (show v∈Icc 0 h from ⟨hv.1,hv.2.trans (mul_le_of_le_one_left hh.le (sub_le_self _ he.1.le))⟩)
    (persistence_real_displacement π₀ hD hm hh z ⟨hv.1,hv.2.trans (mul_le_of_le_one_left hh.le (sub_le_self _ he.1.le))⟩
      (fun t ht => (guide t ⟨ht.1,ht.2.trans hv.2⟩).1))
  have mom := persistence_guide_calibrated_residual (s:=s) π₀ hD hm hp hc1 hL he pg pk hB coarse upper lower tune offset hN hV clip sharp z hh guide flow
  apply persistence_scheduled_reverse_high π₀ hD hm hp hc.1 hL he.1 he.2 hC energy hT z pg hA cal lag _ mom
  let v := (1-η)*T
  let b := exp (η*T)
  let a := b^2-1
  let x := startFlow π₀ hD hm s h hh.le z v
  let c := exp v • posteriorMean π₀ s z
  have hv := persistence_guide_lag (show η∈Icc 0 1 from ⟨he.1.le,he.2⟩) ⟨hT.le,lag⟩
  have hr : T∈Ioc 0 h := ⟨hT,lag⟩
  obtain ⟨_,ha,prec,_,_⟩ := persistence_residual_mesh he hp hc1 hL hr
  obtain ⟨cut,_,_⟩ := persistence_mesh_radius he hp hc1 hL hB coarse upper lower pk pg tune hr
  have dt : 0≤D2 := by by_contra! hn;linarith only [lower,pk,mul_neg_of_pos_of_neg pg hn]
  have hi : a≤1 := by
    have t := (mul_le_of_le_one_left hT.le he.2).trans (lag.trans short)
    change a≤18*η*T at prec
    nlinarith only [prec,t]
  have hguide := guide v (persistence_guide_lag ⟨he.1.le,he.2⟩ ⟨hr.1.le,hr.2⟩)
  have hlo := hguide.1
  obtain ⟨ie,em⟩ := flow v hv
  have ec := sq_sqrt (covarianceEnergy_nonneg π₀ (s+v) x)
  refine ⟨s+v,a,b,D2,K,x,c,ha,exp_pos _,by dsimp [a];ring,by dsimp only [a] at hi;linarith,
    pk,lower,?_,?_,?_,rfl,ie,em,?_⟩
  · change 4*p*a*D2≤1 at cut
    nlinarith only [cut,mul_nonneg (mul_nonneg pp.le ha) dt]
  · rw [norm_sub_rev]
    exact (pow_le_pow_left₀ (norm_nonneg _) hlo 2).trans offset
  · dsimp [v,b];rw [log_exp];ring
  · rw [←ec]
    exact pow_le_pow_left₀ (sqrt_nonneg _) hguide.2 2
end SqrtDiffusion.November
