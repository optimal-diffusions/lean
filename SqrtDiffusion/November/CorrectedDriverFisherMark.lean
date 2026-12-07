import SqrtDiffusion.November.CorrectedDriverFisherObservation
import SqrtDiffusion.November.PhysicalSteinCovector
import SqrtDiffusion.November.ScaledCovariance

set_option warningAsError true
set_option maxHeartbeats 1300000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology NNReal unitInterval InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b D η : ℝ}
local notation "E" => EuclideanSpace ℝ ι
abbrev FisherSample (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι
namespace FisherSample

def weight (rate q : ℝ) (p : FisherSample ι) := exp (min (rate*p.2.1) (2*q))
def slope (rate q : ℝ) (p : FisherSample ι) := if rate*p.2.1<2*q then rate*exp (rate*p.2.1) else 0

variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
def energy (t rate q : ℝ) (p : FisherSample ι) := weight rate q p*covarianceEnergy π₀ t p.1
def fisher (t rate q : ℝ) (p : FisherSample ι) := weight rate q p*posteriorFisherInformation π₀ t p.1
def cost (t η rate q : ℝ) (p : FisherSample ι) :=
  (if rate*p.2.1<2*q then rate^2*weight rate q p else 0)*((1-η)^2*⟪p.2.2,posteriorCovariance π₀ t p.1 p.2.2⟫_ℝ)
def cross (t η rate q : ℝ) (p : FisherSample ι) :=
  (1-η)^2*slope rate q p*⟪p.2.2,posteriorSteinVector π₀ t p.1⟫_ℝ

theorem marks_measurable (hπ : MemLp id 2 π₀) (t η rate q : ℝ) :
    Measurable (energy π₀ t rate q) ∧ Measurable (fisher π₀ t rate q) ∧
      Measurable (cost π₀ t η rate q) ∧ Measurable (cross π₀ t η rate q) := by
  have mS : Measurable (fun p : FisherSample ι => rate*p.2.1) := measurable_const.mul measurable_snd.fst
  have mw : Measurable (weight (ι:=ι) rate q) := (mS.min measurable_const).exp
  have ms : Measurable (slope (ι:=ι) rate q) := (measurable_const.mul mS.exp).ite (measurableSet_lt mS measurable_const) measurable_const
  have mg : Measurable (fun p : FisherSample ι => (t,p.1)) := measurable_const.prodMk measurable_fst
  have mv : Measurable (fun p : FisherSample ι => posteriorCovariance π₀ t p.1 p.2.2) := by
    have ce : Continuous (fun p : (E→L[ℝ]E) × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
    change Measurable ((fun a : (E→L[ℝ]E) × E => a.1 a.2) ∘ fun p : FisherSample ι => (posteriorCovariance π₀ t p.1,p.2.2))
    exact ce.measurable.comp (((continuous_posteriorCovariance_joint π₀ hπ).measurable.comp mg).prodMk measurable_snd.snd)
  have mF := (occupation_continuous_F π₀ hπ).measurable.comp mg
  have me : Measurable (fun p : FisherSample ι => covarianceEnergy π₀ t p.1) := by
    convert mF.pow_const 2 using 1
    funext p;exact (sq_sqrt (covarianceEnergy_nonneg ..)).symm
  have mj : Measurable (fun p : FisherSample ι => posteriorFisherInformation π₀ t p.1) := by
    change Measurable ((fun p : ℝ×E => posteriorFisherInformation π₀ p.1 p.2) ∘ fun p : FisherSample ι => (t,p.1))
    exact (measurable_posteriorFisherInformation π₀).comp mg
  have mz : Measurable (fun p : FisherSample ι => posteriorSteinVector π₀ t p.1) := by
    change Measurable ((fun p : ℝ×E => posteriorSteinVector π₀ p.1 p.2) ∘ fun p : FisherSample ι => (t,p.1))
    exact (measurable_posteriorSteinVector π₀).comp mg
  exact ⟨mw.mul me,mw.mul mj,
    ((mw.const_mul (rate^2)).ite (measurableSet_lt mS measurable_const) (measurable_const (a:=(0:ℝ)))).mul
      ((measurable_snd.snd.inner mv).const_mul ((1-η)^2)),
    (ms.const_mul ((1-η)^2)).mul (measurable_snd.snd.inner mz)⟩

theorem cross_bound (hπ : MemLp id 2 π₀) (t η rate q : ℝ) (p : FisherSample ι) :
    ‖cross π₀ t η rate q p‖≤(1-η)^2*fisher π₀ t rate q p+cost π₀ t η rate q p/4 := by
  let W := weight rate q p
  let S := slope rate q p
  let X := ⟪p.2.2,posteriorCovariance π₀ t p.1 p.2.2⟫_ℝ
  let J := posteriorFisherInformation π₀ t p.1
  have xp : 0≤X := by
    change 0≤⟪p.2.2,posteriorCovariance π₀ t p.1 p.2.2⟫_ℝ
    rw [real_inner_comm];exact posteriorCovariance_nonneg ..
  have jp : 0≤J := integral_nonneg fun _ => sq_nonneg _
  have hp := posterior_stein_directional_sq π₀ hπ t p.1 p.2.2
  rw [real_inner_comm p.2.2 (posteriorCovariance π₀ t p.1 p.2.2)] at hp
  have out := scaled_stein_cross_abs (η:=η) (φ:=W) (slope:=S) (hφ:=exp_pos _) xp jp hp
  have eq : S^2/W=(if rate*p.2.1<2*q then rate^2*W else 0) := by
    dsimp only [S,W,slope,weight]
    split
    next h => rw [min_eq_left h.le];field_simp
    next => simp
  rw [eq] at out
  change |(1-η)^2*S*⟪p.2.2,posteriorSteinVector π₀ t p.1⟫_ℝ|≤(1-η)^2*(W*J)+_/4
  exact out.trans_eq (by dsimp only [cost,W,X];ring)

end FisherSample
end SqrtDiffusion.November.CorrectedDriver
