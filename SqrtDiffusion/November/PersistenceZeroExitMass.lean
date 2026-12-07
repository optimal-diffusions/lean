import SqrtDiffusion.November.PersistenceCornerEnvelope

open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Entire-domain exit mass at the first (zero-displacement) Picard
iteration. Four signed corner charges suffice, independently of net size. -/
theorem persistence_zero_exit_mass_scaled (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    {s K p L H γ τ₀ b : ℝ} (hK : 1≤K) (hp : 1≤p) (hL : 0≤L) (hH : H≤1/16)
    (hg : γ∈Icc 0 (1/8192:ℝ)) (hτ : τ₀∈Icc 0 H)
    (dim : (p*H)^2*K≤1/16384) (cov : p*H*L≤1/128) (origin : 6144*γ*p*τ₀*K≤1) (hb : 1≤b)
    (S : Set E) (hS : MeasurableSet S) (good : S⊆startP1 π₀ s K)
    (low : ∀ z∈S,sqrt (covarianceEnergy π₀ s z)≤L) :
    (outputLaw π₀ s).real {z∈S | ∃ t∈startPicardDomain H γ τ₀,b<startPicardPotential π₀ s p z t 0}
      ≤(5+4*exp 1)/exp b := by
  classical
  let μ := outputLaw π₀ s
  let I := startCornerIntegral π₀ s H p
  let F := fun z => 1+∑ i,I i z
  have mF : Measurable F := measurable_const.add (Finset.measurable_sum _ fun i _ => measurable_startCornerIntegral π₀ s H p i)
  have H0 := hτ.1.trans hτ.2
  have p0 := zero_le_one.trans hp
  have K0 := zero_le_one.trans hK
  have gamma : γ∈Icc 0 (1/100:ℝ) := ⟨hg.1,by linarith [hg.2]⟩
  have ch (i : Bool×Bool) : (∫⁻ z in S,I i z ∂μ)≤1+ENNReal.ofReal (exp 1) := by
    have ha : startCornerA H i∈Icc 0 (8*H) := by dsimp [startCornerA];split <;> constructor <;> linarith
    have hc : |startCornerC H i|≤16*H^2 := by dsimp [startCornerC];split <;> simp [abs_of_nonneg (show 0≤16*H^2 by positivity)]
    obtain ⟨a0,sm,pr,r⟩ := persistence_far_calibration H0 hK hL hp ha hc dim cov
    apply le_trans _ (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr r)))
    have charge := persistence_frozen_score_transport π₀ hπ (by linarith : 0≤2*p) a0 hL S hS good low sm pr
    simpa only [I,μ,startCornerIntegral,startCornerSigned,show ∀ y : ℝ,2*p*y/2=p*y by intro y;ring] using charge
  have mass : (∫⁻ z in S,F z ∂μ)≤ENNReal.ofReal (5+4*exp 1) := by
    dsimp only [F]
    rw [lintegral_add_left measurable_const,lintegral_finsetSum _ (fun i _ => measurable_startCornerIntegral π₀ s H p i)]
    have one : (∫⁻ _ in S,(1:ℝ≥0∞) ∂μ)≤1 := by
      simpa using (setLIntegral_le_lintegral S (fun _ : E => (1:ℝ≥0∞)) (μ:=μ))
    refine (add_le_add one (Finset.sum_le_sum (fun i _ => ch i))).trans_eq ?_
    rw [ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_mul (by norm_num)]
    norm_num [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  let A := {z∈S | ∃ t∈startPicardDomain H γ τ₀,b<startPicardPotential π₀ s p z t 0}
  let B := {z | ENNReal.ofReal (exp b)≤F z}
  have incl : A⊆B∩S := by
    rintro z ⟨hz,t,ht,ex⟩
    refine ⟨?_,hz⟩
    have ht2 := (persistence_cone_bounds hH gamma hτ ht).1
    by_cases long : 12*γ*τ₀<‖t‖
    · exact (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ex.le)).trans
        (persistence_zero_far_majorant π₀ s p p0 z hH gamma hτ ht long)
    have st : 64*(8*p*‖t‖*K)≤1 := by
      nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_gt long) (mul_nonneg p0 K0),origin]
    have pr : 8*p*‖t‖≤1/32 := by
      have ww : 0≤8*p*‖t‖ := by positivity
      linarith only [le_mul_of_one_le_right ww hK,st]
    have hshort := persistence_short_potential π₀ K0 p0 (good hz) t 0 (V:=0)
      (by linarith only [ht2,hH]) (by simp) pr
    have lim : (8*p*‖t‖)*(64*K+(0:ℝ)^2)≤1 := by nlinarith only [st]
    exact False.elim ((not_lt_of_ge ((exp_le_exp.mp hshort).trans (lim.trans hb))) ex)
  have mb : MeasurableSet B := measurableSet_le measurable_const mF
  have mk := meas_ge_le_lintegral_div (μ:=μ.restrict S) mF.aemeasurable
    (ENNReal.ofReal_pos.mpr (exp_pos b)).ne' ENNReal.ofReal_ne_top
  have en : μ A≤ENNReal.ofReal (5+4*exp 1)/ENNReal.ofReal (exp b) := by
    calc
      _ ≤ μ (B∩S) := measure_mono incl
      _ = μ.restrict S B := (Measure.restrict_apply mb).symm
      _ ≤ _ := mk.trans (ENNReal.div_le_div_right mass _)
  have fin : ENNReal.ofReal (5+4*exp 1)/ENNReal.ofReal (exp b)≠⊤ := by
    exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr (exp_pos b)).ne'
  simpa only [Measure.real,ENNReal.toReal_div,ENNReal.toReal_ofReal (by positivity : 0≤5+4*exp 1),
    ENNReal.toReal_ofReal (exp_pos b).le] using ENNReal.toReal_mono fin en
theorem persistence_zero_exit_mass (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    {s K p L H γ τ₀ b : ℝ} (hK : 1≤K) (hp : 1≤p) (hL : 0≤L) (hH : H≤1/16)
    (hg : γ∈Icc 0 (1/8192:ℝ)) (hτ : τ₀∈Icc 0 H)
    (dim : (p*H)^2*K≤1/16384) (cov : p*H*L≤1/128) (origin : p*τ₀*K≤1) (hb : 1≤b)
    (S : Set E) (hS : MeasurableSet S) (good : S⊆startP1 π₀ s K)
    (low : ∀ z∈S,sqrt (covarianceEnergy π₀ s z)≤L) :
    (outputLaw π₀ s).real {z∈S | ∃ t∈startPicardDomain H γ τ₀,b<startPicardPotential π₀ s p z t 0}
      ≤(5+4*exp 1)/exp b := by
  apply persistence_zero_exit_mass_scaled π₀ hπ hK hp hL hH hg hτ dim cov _ hb S hS good low
  nlinarith only [mul_le_mul_of_nonneg_left origin hg.1,hg.2]
end SqrtDiffusion.November
