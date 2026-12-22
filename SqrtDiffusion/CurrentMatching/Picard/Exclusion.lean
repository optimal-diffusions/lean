import SqrtDiffusion.CurrentMatching.Picard.Transport
import SqrtDiffusion.Predictor.NovemberComplexNet

/-! Literal finite retained-set exclusion on the same source exponent.
The zero test and every preceding restriction are included in the bound. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior Real
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def Parameters.netMesh (P : Parameters) : ℝ := 1/(potentialModulusConstant*P.p*P.D)
def Parameters.netSide (P : Parameters) : ℕ := Nat.ceil (4*P.Hmax/P.netMesh)+1

theorem source_net_size (P : Parameters) (hD : P.p*P.h*sqrt P.D≤transportReserve) :
    ((P.netSide*P.netSide:ℕ):ℝ)≤9*P.D := by
  have hp : 0<P.p:=by linarith [P.exponent]
  have hd : 0<P.D:=by linarith [P.dimension]
  have hRoot : 1≤sqrt P.D:=one_le_sqrt.2 P.dimension
  have hH:=P.Hmax_bounds
  have hH0:=hH.1
  have hTrace : P.p*P.Hmax*sqrt P.D≤2*transportReserve := by
    have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH.2 hp.le) (sqrt_nonneg P.D)
    nlinarith
  have hWidth : 4*P.Hmax/P.netMesh≤sqrt P.D := by
    have H:=mul_le_mul_of_nonneg_right hTrace (sqrt_nonneg P.D)
    rw [mul_assoc (P.p*P.Hmax),mul_self_sqrt hd.le] at H
    unfold Parameters.netMesh potentialModulusConstant transportReserve at *
    have hId : 4*P.Hmax/(1/(4000000*P.p*P.D))=16000000*(P.p*P.Hmax*P.D) := by field_simp; ring
    rw [hId]
    nlinarith
  have hSide : (P.netSide:ℝ)≤3*sqrt P.D := by
    have H:=(Nat.ceil_lt_add_one (show 0≤4*P.Hmax/P.netMesh by unfold Parameters.netMesh potentialModulusConstant; positivity)).le
    unfold Parameters.netSide
    push_cast
    nlinarith
  have H:=pow_le_pow_left₀ (Nat.cast_nonneg P.netSide) hSide 2
  rw [mul_pow,sq_sqrt hd.le] at H
  norm_num only [Nat.cast_mul,pow_two] at H ⊢
  nlinarith only [H]

set_option maxHeartbeats 1000000 in
theorem retained_exclusion (P : Parameters) (s : ℝ) (hprior : MemLp id 2 prior)
    (hAmp : P.cA≤1/128) (hL : P.p*P.h*P.L≤transportReserve)
    (hD : P.p*P.h*sqrt P.D≤transportReserve) (hτ : P.τ≤1/(P.p*P.D)) (N : ℕ) :
    (SqrtDiffusion.Channel.outputLaw prior s) (initialSet prior s P.D 128 P.L\retainedSet prior P s N)≤
      (N:ℝ≥0∞)*ENNReal.ofReal (9*P.D)*
        (ENNReal.ofReal transportConstant/ENNReal.ofReal (exp (P.κ-3))) := by
  have hp : 0<P.p:=by linarith [P.exponent]
  have hd : 0<P.D:=by linarith [P.dimension]
  have hM : 0<potentialModulusConstant*P.p*P.D:=by unfold potentialModulusConstant; positivity
  have H:=measure_picardRetainedStart_exception_of_modulus prior (initialSet prior s P.D 128 P.L)
    s P.h P.γ P.τ P.p P.κ N P.Hmax_bounds.1
    (ε:=P.netMesh) (M:=potentialModulusConstant*P.p*P.D)
    (by unfold Parameters.netMesh; positivity) hM.le
    (by unfold Parameters.netMesh; exact (mul_one_div_cancel hM.ne').le)
    ⟨0,interior_subset (timeDomain_geometry P.step_pos.le P.taper_pos P.origin_pos).2.2⟩
    (fun _t ht => norm_le_of_mem_centeredPicardTimeDomain P.taper_pos.le ht)
    (fun k _hk z hz t ht u hu => by
      have H:=retainedSet_previous prior P s k hz
      exact prefix_potential_modulus prior P s H.1 k H.2 ht hu)
    (ENNReal.ofReal transportConstant)
    (fun k _hk _t ht => lintegral_exp_potential prior P s hprior hAmp hL hD hτ k ht)
  apply H.trans
  gcongr
  have Hsize:=source_net_size P hD
  exact_mod_cast (ENNReal.ofReal_le_ofReal Hsize)

end SqrtDiffusion.CurrentMatching.Picard
