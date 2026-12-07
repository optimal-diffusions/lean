import SqrtDiffusion.Predictor.RhoJ.ScheduleInstance

/-!
# Generic constants for the certificate hypotheses of the exact-score comparison at `ρ_J`

`RhoJ.RhoGood` (record-free hypotheses of `prop:approximate-exact-counterpart`) hard-wires the constants
`1/32`, `16 d1`, `12 L`, `3 L`, `2/b`.  The manuscript allows the certificate constants to be enlarged by fixed
factors (`prop:approximate-exact-counterpart`, last sentence; `lem:propagation` (c): "constants enlarged by fixed
factors"), and the certificates obtained by transfer from the computed tests carry the constants produced by
`lem:shift` (see `DirApproxDomShift.lean`), not the hard-wired ones.

This file introduces, **beside** `RhoGood` and without changing it,

* `RhoGoodConsts`: the eight constants of the certificates;
* `RhoGoodG … κ`: the same record with the constants `κ` as a parameter, with the same fields as `RhoGood`;
* `RhoGoodConsts.hard`: the constants of `RhoGood`;
* `rhoGood_iff_goodG`: `RhoGood` is exactly `RhoGoodG` at the hard-wired constants;
* `RhoGoodG.of_le`: monotonicity in the constants (`κ ≤ κ'` means `κ` is at least as good);
* `RhoGoodG.toRhoGood`: `RhoGoodG` at constants at least as good as the hard-wired ones gives `RhoGood`;
* `rhoJ_comparison_domination_of_goodG`, `…_schedule_of_goodG`: the nominal-law domination of
  `Predictor/RhoJ/ExactComparison.lean` / `ScheduleInstance.lean` with the generic record as the hypothesis.

Nothing here weakens a hypothesis: the generic record at hard-wired constants *is* `RhoGood`, and a
generic record is accepted by the consumers only through `toRhoGood`, i.e. only at constants that are at
least as good as the ones they use.  (A consumer at genuinely worse constants would have to be re-run with
a different `L`/`d1`, which `CoarseTrajectoryScale` does not allow since it fixes `h L = 1/b⁴`.)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory InformationTheory Set
open scoped ENNReal
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution Posterior Parameters Predictor

variable {ι : Type*} [Fintype ι] {J : ℕ}

/-- The constants of the certificates: exponent `θ` and level `K` of the exponential moment bound,
covariance bound `Lc` (starting and Euler look-ahead point), mean-offset bound `Me` (squared, at the Euler
look-ahead point), Jeffreys bound `jc`, and the bounds `Aa`, `Ab`, `Am` of the second moment matrix, the
base covariance and the squared mean offset at an auxiliary point. -/
structure RhoGoodConsts where
  θ : ℝ
  K : ℝ
  Lc : ℝ
  Me : ℝ
  jc : ℝ
  Aa : ℝ
  Ab : ℝ
  Am : ℝ

/-- The hard-wired constants of `RhoGood`. -/
def RhoGoodConsts.hard (L b d1 : ℝ) : RhoGoodConsts where
  θ := 1 / 32
  K := 16 * d1
  Lc := 12 * L
  Me := 3 * L
  jc := 2 / b
  Aa := 3 * L
  Ab := 3 * L
  Am := 3 * L

/-- `κ ≤ κ'`: the constants `κ` are at least as good as `κ'` (larger exponent, smaller bounds). -/
structure RhoGoodConsts.LE (κ κ' : RhoGoodConsts) : Prop where
  θ : κ'.θ ≤ κ.θ
  K : κ.K ≤ κ'.K
  Lc : κ.Lc ≤ κ'.Lc
  Me : κ.Me ≤ κ'.Me
  jc : κ.jc ≤ κ'.jc
  Aa : κ.Aa ≤ κ'.Aa
  Ab : κ.Ab ≤ κ'.Ab
  Am : κ.Am ≤ κ'.Am

theorem RhoGoodConsts.LE.refl (κ : RhoGoodConsts) : κ.LE κ :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem RhoGoodConsts.LE.trans {κ κ' κ'' : RhoGoodConsts} (h : κ.LE κ') (h' : κ'.LE κ'') :
    κ.LE κ'' :=
  ⟨h'.θ.trans h.θ, h.K.trans h'.K, h.Lc.trans h'.Lc, h.Me.trans h'.Me, h.jc.trans h'.jc,
    h.Aa.trans h'.Aa, h.Ab.trans h'.Ab, h.Am.trans h'.Am⟩

/-- The covariance and mean certificates of the second moment test at the query point `x`, with generic
bounds (`AuxMomentCert` has `3 L` in all three places). -/
def AuxMomentCertG (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s v Aa Ab Am : ℝ) (z x : EuclideanSpace ℝ ι) : Prop :=
  Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s v z x)) ≤ Aa ∧
  Real.sqrt (frobeniusSq (Tests.testedBaseCovariance prior s v x)) ≤ Ab ∧
  ‖Tests.testedMeanOffset prior s v z x‖ ^ 2 ≤ Am

theorem AuxMomentCert_iff_G (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s v L : ℝ) (z x : EuclideanSpace ℝ ι) :
    AuxMomentCert prior s v L z x ↔ AuxMomentCertG prior s v (3 * L) (3 * L) (3 * L) z x :=
  Iff.rfl

/-- **`RhoGood` with the constants as a parameter.** Same fields as `RhoGood`. -/
structure RhoGoodG (cρ : ℝ) [RhoJOK J cρ] (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (hJ : 2 ≤ J) (s h Cstar : ℝ) (κ : RhoGoodConsts)
    (z : EuclideanSpace ℝ ι) (m : ℕ) : Prop where
  exp_start : PosteriorExpMoment prior s z κ.θ κ.K
  exp_euler : PosteriorExpMoment prior (s + 3 * h) (coarseTrajectoryEuler prior s h z) κ.θ κ.K
  cov_start : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ κ.Lc
  cov_euler : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
    (coarseTrajectoryEuler prior s h z))) ≤ κ.Lc
  mean_euler : ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z
    (coarseTrajectoryEuler prior s h z)‖ ^ 2 ≤ κ.Me
  kl_euler : klDiv (Channel.posterior prior s z)
    (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal κ.jc
  aux : ∀ k : Fin J, k.val < m → ∀ a : HullIndex J,
    AuxMomentCertG prior s (Real.exp (3 * h)) κ.Aa κ.Ab κ.Am z
      (coarsePotentialPoint cρ hJ prior s h Cstar z (k, a)) ∧
    PosteriorExpMoment prior (s + 3 * h) (coarsePotentialPoint cρ hJ prior s h Cstar z (k, a)) κ.θ κ.K

section

variable {cρ : ℝ} [RhoJOK J cρ] {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
  {hJ : 2 ≤ J} {s h Cstar : ℝ} {z : EuclideanSpace ℝ ι} {m : ℕ}

/-- `RhoGood` is `RhoGoodG` at the hard-wired constants (the parameter `eps` of `RhoGood` is a dummy). -/
theorem RhoGood.toG {eps L b d1 : ℝ}
    (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m) :
    RhoGoodG cρ prior hJ s h Cstar (RhoGoodConsts.hard L b d1) z m where
  exp_start := hg.exp_start
  exp_euler := hg.exp_euler
  cov_start := hg.cov_start
  cov_euler := hg.cov_euler
  mean_euler := hg.mean_euler
  kl_euler := by simpa [RhoGoodConsts.hard] using hg.kl_euler
  aux := fun k hk a => hg.aux k hk a

/-- Monotonicity in the constants. -/
theorem RhoGoodG.of_le {κ κ' : RhoGoodConsts} (hg : RhoGoodG cρ prior hJ s h Cstar κ z m)
    (hle : κ.LE κ') : RhoGoodG cρ prior hJ s h Cstar κ' z m where
  exp_start := (hg.exp_start.mono hle.θ).mono_budget hle.K
  exp_euler := (hg.exp_euler.mono hle.θ).mono_budget hle.K
  cov_start := hg.cov_start.trans hle.Lc
  cov_euler := hg.cov_euler.trans hle.Lc
  mean_euler := hg.mean_euler.trans hle.Me
  kl_euler := hg.kl_euler.trans (ENNReal.ofReal_le_ofReal hle.jc)
  aux := fun k hk a =>
    ⟨⟨(hg.aux k hk a).1.1.trans hle.Aa, (hg.aux k hk a).1.2.1.trans hle.Ab,
        (hg.aux k hk a).1.2.2.trans hle.Am⟩,
      ((hg.aux k hk a).2.mono hle.θ).mono_budget hle.K⟩

theorem RhoGoodG.mono_rows {κ : RhoGoodConsts} (hg : RhoGoodG cρ prior hJ s h Cstar κ z m) {n : ℕ}
    (hn : n ≤ m) : RhoGoodG cρ prior hJ s h Cstar κ z n :=
  { hg with aux := fun k hk a => hg.aux k (hk.trans_le hn) a }

/-- **The generic record at constants at least as good as the hard-wired ones is a `RhoGood`.** -/
theorem RhoGoodG.toRhoGood {eps L b d1 : ℝ} {κ : RhoGoodConsts}
    (hg : RhoGoodG cρ prior hJ s h Cstar κ z m) (hle : κ.LE (RhoGoodConsts.hard L b d1)) :
    RhoGood cρ prior hJ s h Cstar eps L b d1 z m := by
  have h1 := hg.of_le hle
  refine ⟨h1.exp_start, h1.exp_euler, h1.cov_start, h1.cov_euler, h1.mean_euler, ?_,
    fun k hk a => h1.aux k hk a⟩
  simpa [RhoGoodConsts.hard] using h1.kl_euler

theorem rhoGood_iff_goodG {eps L b d1 : ℝ} :
    Nonempty (RhoGood cρ prior hJ s h Cstar eps L b d1 z m) ↔
      RhoGoodG cρ prior hJ s h Cstar (RhoGoodConsts.hard L b d1) z m :=
  ⟨fun ⟨hg⟩ => hg.toG, fun hg => ⟨hg.toRhoGood (RhoGoodConsts.LE.refl _)⟩⟩

end

/-! ### The consumers with the generic record as hypothesis -/

section Consumers

variable [DecidableEq ι]
variable (cρ : ℝ) [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
variable (hJ : 2 ≤ J) (s h Cstar eps L b d1 : ℝ)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3 * h ≤ Real.log 2) (hC : 32 ≤ Cstar) (heps : 0 < eps) (hepsL : eps ≤ L)
variable (m : ℕ) (hm : m ≤ J)
variable (S : Set (EuclideanSpace ℝ ι)) (hS : MeasurableSet S)
variable (κ : RhoGoodConsts) (hκ : κ.LE (RhoGoodConsts.hard L b d1))
variable (hSg : ∀ x ∈ S, RhoGoodG cρ prior hJ s h Cstar κ x m)
variable (μ : Measure (EuclideanSpace ℝ ι)) (hμ : μ ≤ Channel.outputLaw prior s)

include hprior p h3 hC heps hepsL hm hS hκ hSg hμ in
/-- **`rhoJ_comparison_domination` with the generic record**: the certificates may be given at any
constants at least as good as the hard-wired ones. -/
theorem rhoJ_comparison_domination_of_goodG :
    (μ.restrict S).map (eulerMap prior s (3 * h)) ≤
      ENNReal.ofReal (Real.exp 1) • Channel.outputLaw prior (s + 3 * h) ∧
    (∀ k : Fin J, k.val ≤ m → ∀ a : HullIndex J, ∀ θ ∈ Icc (0 : ℝ) 1,
      (μ.restrict S).map (coarseAuxiliarySegment cρ prior hJ s h Cstar (k, a) θ) ≤
        ENNReal.ofReal (Real.exp (3 / 2)) • Channel.outputLaw prior (s + 3 * h)) ∧
    (∀ k : Fin J, k.val ≤ m → ∀ u ∈ Icc s (s + h),
      (μ.restrict S).map (canonicalCoarsePicard prior hJ s h (k.val + 1) u) ≤
        ENNReal.ofReal (Real.exp (lebesgueLog (J - 1) * (13 * interpolationRemainderConstant 2 *
          coarseTrajectoryQ J b / h) * (u - s) + 1)) • Channel.outputLaw prior u) :=
  rhoJ_comparison_domination cρ prior hprior hJ s h Cstar eps L b d1 p h3 hC heps hepsL m hm S hS
    (fun x hx => (hSg x hx).toRhoGood hκ) μ hμ

end Consumers

section Schedule

variable [DecidableEq ι] {c : Constants} {data : ProblemData}
variable (D : SchedBridgeData c data) (Cstar : ℝ)
variable (cρ : ℝ) [RhoJOK D.common.J cρ]
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
variable (s h : ℝ)
variable (hD : D.Admissible) (hcal : CoarseTrajectoryCalibration c Cstar) (hC : 32 ≤ Cstar)
variable (hlo : D.hF ≤ h) (hhi : h ≤ D.hC)
variable (m : ℕ) (hm : m ≤ D.common.J)
variable (S : Set (EuclideanSpace ℝ (Fin data.d))) (hS : MeasurableSet S)
variable (κ : RhoGoodConsts)
  (hκ : κ.LE (RhoGoodConsts.hard (D.tolerance h) D.common.L2 D.common.d1))
variable (hSg : ∀ x ∈ S, RhoGoodG cρ prior D.common.two_le_J s h Cstar κ x m)
variable (μ : Measure (EuclideanSpace ℝ (Fin data.d))) (hμ : μ ≤ Channel.outputLaw prior s)

include hprior hD hcal hC hlo hhi hm hS hκ hSg hμ in
/-- **`rhoJ_comparison_domination_schedule` with the generic record.** -/
theorem rhoJ_comparison_domination_schedule_of_goodG :
    (μ.restrict S).map (eulerMap prior s (3 * h)) ≤
      ENNReal.ofReal (Real.exp 1) • Channel.outputLaw prior (s + 3 * h) ∧
    (∀ k : Fin D.common.J, k.val ≤ m → ∀ a : HullIndex D.common.J, ∀ θ ∈ Icc (0 : ℝ) 1,
      (μ.restrict S).map (coarseAuxiliarySegment cρ prior D.common.two_le_J s h Cstar (k, a) θ) ≤
        ENNReal.ofReal (Real.exp (3 / 2)) • Channel.outputLaw prior (s + 3 * h)) ∧
    (∀ k : Fin D.common.J, k.val ≤ m → ∀ u ∈ Icc s (s + h),
      (μ.restrict S).map (canonicalCoarsePicard prior D.common.two_le_J s h (k.val + 1) u) ≤
        ENNReal.ofReal (Real.exp (1 + 624 * interpolationRemainderConstant 2 * (c.C0 + 1) ^ 4)) •
          Channel.outputLaw prior u) :=
  rhoJ_comparison_domination_schedule D Cstar cρ prior hprior s h hD hcal hC hlo hhi m hm S hS
    (fun x hx => (hSg x hx).toRhoGood hκ) μ hμ

end Schedule

end SqrtDiffusion.RhoJ
