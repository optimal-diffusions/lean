import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartFamily

/-! # Individual old-row vertices retain their sharper original KL budget -/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (n : ℕ) (hn : n≤m)
include hg p h3 hC heps hepsL hm hn

theorem coarseHullVertex_kl (a : Option (HullIndex J)) :
    klDiv (Channel.posterior prior s (z w))
      (coarseHullVertexLaw prior hJ s h Cstar (z w) n a) ≤ ENNReal.ofReal (4/b) := by
  cases a with
  | none => simp [coarseHullVertexLaw,coarseHullVertex]
  | some a =>
    cases n with
    | zero =>
      have hp := coarseTrajectoryGoodPrefix_prefix prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 heps hepsL
      have hk := (klDiv_le_jeffreysDiv (Channel.posterior prior s (z w))
        (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h (z w)))).trans hp.2.2.2
      have hb : 2/b≤4/b := div_le_div_of_nonneg_right (by norm_num) p.b_pos.le
      simpa only [coarseHullVertexLaw,coarseHullVertex,coarsePriorCoefficient,hullAuxPoint_zero] using
        hk.trans (ENNReal.ofReal_le_ofReal hb)
    | succ n =>
      let k : Fin J := ⟨n,by omega⟩
      have he : hullAuxPoint prior J s h Cstar (26/25) (z w)
          (coarsePriorCoefficient prior hJ s h (z w) (n+1)) a =
          coarsePotentialPoint hJ prior s h Cstar (z w) (k,a) := by
        rw [coarsePotentialPoint_source,←coarsePicardCoefficient_eq_potential prior hJ s h (z w) k]
        rfl
      have hk := (coarseTrajectory_prefix_slot_certificates prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k (by dsimp [k]; omega) a).2.2.2
      simpa only [coarseHullVertexLaw,coarseHullVertex,he] using hk

theorem coarseHullVertex_hellinger (a : Option (HullIndex J)) :
    squaredHellinger (Channel.posterior prior s (z w))
      (coarseHullVertexLaw prior hJ s h Cstar (z w) n a) ≤ 4/b := by
  have hk := coarseHullVertex_kl prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn a
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
  have hb := squaredHellinger_le_finite_klDiv
    (posterior_absolutelyContinuous_posterior prior _ _ _ _) hf
  exact hb.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hk).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (by norm_num) p.b_pos.le)))

theorem coarseHullVertex_signal_covariance (a : Option (HullIndex J)) :
    Real.sqrt (frobeniusSq (realCenteredSecondMoment
      (coarseHullVertexLaw prior hJ s h Cstar (z w) n a)
      (fun y => Real.exp s • y)))≤12*L := by
  have hf := (coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn).toTestedHyp
  cases a with
  | none => exact hf.cov_signal_start
  | some a => exact hf.cov_signal_tested (Finset.mem_univ a)

omit hg p h3 hC heps hepsL hm hn in
theorem coarseHullVertex_signal_memLp (a : Option (HullIndex J)) :
    MemLp (fun y => Real.exp s • y) 2 (coarseHullVertexLaw prior hJ s h Cstar (z w) n a) :=
  memLp_signal_posterior prior s _ _

end SqrtDiffusion.Algorithm.Execution
