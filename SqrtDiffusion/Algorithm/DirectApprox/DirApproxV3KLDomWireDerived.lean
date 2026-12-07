import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireDisp
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireRet

/-!
# Wiring the domination of the query law into the v3 KL assembly: the exact-score maps and the displacements derived

`docs/implementation/T5-v3-dom-wire.md`.

* `dirKLExactMap`: the exact-score nominal map of every evaluation (the starting probes: `id`; the Euler points: `eulerMap`; the auxiliary points:
  `coarsePotentialPoint`; the Picard nodes: `canonicalCoarsePicard … k`; the validation nodes: `canonicalCoarsePicard … K_Pic`);
* `dirKL_hdomW_of_comparison_derived`: `dirKL_hdomW_of_comparison` with the displacements `hdisp` and the closeness `hx` of every later slot **derived** from the
  retention (`dirKL_{node,val,aux}_dist_retained`: the induction output for the rounds before the slot, the point forms of the nodes, and `dirKL_displacement`,
  `dirDom_coarse_aux_displacement`).  The inputs that remain are the exact-score comparison `hnom`, the certified set `hqS` and the scalar margins.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor
open SqrtDiffusion.Algorithm.RetainedAssembly
open SqrtDiffusion.RhoJ.ExpG (DirKLChain DirKLDispHyp)
universe u

section Derived

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι
local notation "E" => EuclideanSpace ℝ ι

/-- **The exact-score nominal map of every evaluation** (see the module documentation). -/
def dirKLExactMap (cρ : ℝ) [RhoJ.RhoJOK P.J cρ] (hKJ : P.K ≤ P.J) : DirApproxV3KLEval P → E → E
  | ⟨.cache, _⟩ => id
  | ⟨.startCov, _⟩ => id
  | ⟨.eulerCov l, _⟩ => Posterior.eulerMap prior s (Real.log (dirApproxV3KLScale P h l.succ))
  | ⟨.node kk i j, _⟩ => canonicalCoarsePicard prior hJ s h kk.val (coarseNode hJ s h i j)
  | ⟨.auxCov kk pt, _⟩ => fun z =>
      RhoJ.coarsePotentialPoint cρ hJ prior s h P.Cstar z (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt)
  | ⟨.validation i j, _⟩ => canonicalCoarsePicard prior hJ s h P.K (dirApproxValNode hNv s h i j)

/-- The displacement constants `d_late` of the later slots: the nodal iterates and validation iterates `(56/3) h ε_n`, the auxiliary points
`(6 + 10 C_* e^{c_ρ} J²) h ε_n`. -/
def dirKLDlate (N : ℕ) (cρ εn : ℝ) : DirApproxV3KLEval P → ℝ
  | ⟨.auxCov _ _, _⟩ => (6 + 10 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn
  | _ => 56 / 3 * h * εn

/-- The closeness constants `δ_x` of the exact points to `z + (e^τ - 1) m_s(z)`. -/
def dirKLXlate (N : ℕ) (b cρ εn Ec : ℝ) : DirApproxV3KLEval P → ℝ
  | ⟨.auxCov kk pt, i⟩ => dirKLDlate P h N cρ εn ⟨.auxCov kk pt, i⟩ +
      2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b P.L Ec εn +
      (Real.exp (3 * h) - 1) * Ec
  | _ => 56 / 3 * h * εn + 4 * dirWireDataBound N b P.L Ec εn * h + (Real.exp (3 * h) - 1) * Ec

omit [IsProbabilityMeasure prior] in
/-- A node evaluation exists only at an unshared node. -/
theorem dirKL_node_unshared (kk : Fin P.K) (i j : Fin P.J) (idx : Fin (dirApproxV3KLEvalCount P (.node kk i j))) :
    ¬ (i.val ≠ 0 ∧ j.val = 0) := by
  intro hc
  have := idx.2
  simp [dirApproxV3KLEvalCount, hc] at this

end Derived

section DerivedMain

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
  (kl : DirKLKLParams) (d1 : ℝ)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι
local notation "E" => EuclideanSpace ℝ ι

/-- The exact-score maps are measurable. -/
theorem measurable_dirKLExactMap (hp : MemLp id 2 prior) (cρ : ℝ) [RhoJ.RhoJOK P.J cρ] (hKJ : P.K ≤ P.J)
    (e : DirApproxV3KLEval P) : Measurable (dirKLExactMap prior P hJ hNv s h cρ hKJ e) := by
  obtain ⟨σ, i⟩ := e
  cases σ with
  | cache => exact measurable_id
  | startCov => exact measurable_id
  | eulerCov l => exact Posterior.measurable_eulerMap prior hp s _
  | node kk i' j => exact measurable_canonicalCoarsePicard prior hJ s h hp kk.val _
  | auxCov kk pt =>
    have e : RhoJ.coarseAuxiliarySegment cρ prior hJ s h P.Cstar (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt) 1 =
        fun x => RhoJ.coarsePotentialPoint cρ hJ prior s h P.Cstar x (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt) := by
      funext x; exact RhoJ.coarseAuxiliarySegment_one cρ prior _ s h P.Cstar _ x
    show Measurable (fun x => RhoJ.coarsePotentialPoint cρ hJ prior s h P.Cstar x
      (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt))
    rw [← e]
    exact RhoJ.measurable_coarseAuxiliarySegment cρ prior hp hJ s h P.Cstar _ 1
  | validation i' j => exact measurable_canonicalCoarsePicard prior hJ s h hp P.K _

end DerivedMain

section DerivedThm

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
  (kl : DirKLKLParams) (d1 : ℝ)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι
local notation "E" => EuclideanSpace ℝ ι

/-- **`hdomW` for every evaluation, with the displacements derived.**  As `dirKL_hdomW_of_comparison` for the exact-score maps `dirKLExactMap`, but the displacement
`hdisp` and the closeness `hx` of every later slot (auxiliary points, Picard nodes, validation nodes) are *derived* from the retention
(`dirKL_node_dist_retained`, `dirKL_val_dist_retained`, `dirKL_aux_dist_retained`) under the chain `DirKLChain` and the scalar hypotheses `DirKLDispHyp`.
The inputs that remain are the exact-score comparison `hnom`, the certified set `hqS`, the retention clause `hRetAll` and the scalar margins. -/
theorem dirKL_hdomW_of_comparison_derived (hscore : Measurable (Function.uncurry score)) (μ : Measure E)
    [IsFiniteMeasure μ] (hmu : μ ≤ Channel.outputLaw prior s) {ϑ : ℝ} {N : ℕ} (hN : 0 < N) {b cρ εn R' : ℝ}
    (C : DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl) (Dh : DirKLDispHyp (N := N) ϑ b d1 h P kn Ec εn R')
    (Num : DirKLGoodNum h d1 Ec k kn kv) [RhoJ.RhoJOK P.J cρ] (hKJ : P.K ≤ P.J) (hh6 : h ≤ 1 / 6)
    (hp : MemLp id 2 prior) (hcfpos : 0 < k.cf) (hcspos : 0 < k.cs) (ha : 0 < P.a) (hEc0 : 0 ≤ Ec) (hKs0 : 0 ≤ k.Ks)
    (RetAll : Set Ω) (L c Cd : ℝ) (hL : 0 < L) (hc : 0 < c) (hCd1 : 1 ≤ Cd)
    (S : DirApproxV3KLEval P → Set E) (hS : ∀ e, MeasurableSet (S e))
    (C0 : DirApproxV3KLEval P → ℝ) (hC0 : ∀ e, 0 ≤ C0 e)
    (hnom : ∀ e : DirApproxV3KLEval P, e.1 ≠ .cache →
      (μ.restrict (S e)).map (dirKLExactMap prior P hJ hNv s h cρ hKJ e) ≤
        ENNReal.ofReal (C0 e) • Channel.outputLaw prior (dirApproxV3KLSlotTime P hJ hNv s h e.1))
    (hqS : ∀ e : DirApproxV3KLEval P, e.1 ≠ .cache →
      ∀ q ∈ dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e, q.1 ∈ S e)
    (hδnode : 56 / 3 * h * εn + 4 * dirWireDataBound N b P.L Ec εn * h + (Real.exp (3 * h) - 1) * Ec ≤ 1)
    (hδaux : (6 + 10 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn +
      2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b P.L Ec εn +
        (Real.exp (3 * h) - 1) * Ec ≤ 1)
    (hRetAll : ∀ q ∈ RetAll, ∀ e : DirApproxV3KLEval P, e.1 ≠ .cache →
      DirKLRetOwn prior P hJ hNv s h score (dirKLExactMap prior P hJ hNv s h cρ hKJ e) L c e q)
    (hmargin : ∀ e : DirApproxV3KLEval P, e.1 ≠ .cache →
      ((dirKLRetConsts P h k Ec d1 (dirKLDlate P h N cρ εn) e).1 / Real.sqrt P.a +
        Real.sqrt P.a * (dirKLRetConsts P h k Ec d1 (dirKLDlate P h N cρ εn) e).2.1) ^ 2 ≤ c / L)
    (hCdom : ∀ e : DirApproxV3KLEval P, e.1 ≠ .cache →
      C0 e * Real.exp (1 + c / (2 * L) + (dirKLRetConsts P h k Ec d1 (dirKLDlate P h N cρ εn) e).2.2 / 2) ≤ Cd) :
    ∀ e : DirApproxV3KLEval P,
      Oracle.restrictedQueryLaw (μ.prod (dirApproxV3KLSeedLaw P ι))
        (dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e)
        (dirKLAsmEvalQuery P hJ hNv s h score e) ≤
      ENNReal.ofReal Cd • Channel.outputLaw prior
        (dirApproxV3KLEvalTime P.a (dirApproxV3KLSlotTime P hJ hNv s h) e) := by
  refine dirKL_hdomW_of_comparison prior P hJ hNv s h score k kn kv Ec kl d1 hscore μ hmu Num C.p.step_pos hcfpos hcspos ha
    hEc0 hKs0 RetAll L c Cd hL hc hCd1 (dirKLExactMap prior P hJ hNv s h cρ hKJ)
    (measurable_dirKLExactMap prior P hJ hNv s h hp cρ hKJ) ?_ (fun l i => rfl) S hS C0 hC0 hnom hqS
    (dirKLDlate P h N cρ εn) (dirKLXlate P h N b cρ εn Ec) ?_ ?_ ?_ hRetAll hmargin hCdom
  · intro e he
    obtain ⟨σ, i⟩ := e
    change σ = .startCov at he
    subst he
    rfl
  · intro e hlate q hq
    obtain ⟨σ, i⟩ := e
    obtain ⟨⟨⟨hret, -⟩, -⟩, -⟩ := hq
    cases σ with
    | cache => exact absurd hlate id
    | startCov => exact absurd hlate id
    | eulerCov l => exact absurd hlate id
    | node kk i' j =>
      exact (dirKL_node_dist_retained prior hN C Dh kk i' j (dirKL_node_unshared P kk i' j i) hret).1
    | auxCov kk pt => exact (dirKL_aux_dist_retained prior hN C Dh hKJ hh6 kk pt hret).1
    | validation i' j => exact (dirKL_val_dist_retained prior hN C Dh i' j hret).1
  · intro e hlate q hq
    obtain ⟨σ, i⟩ := e
    obtain ⟨⟨⟨hret, -⟩, -⟩, -⟩ := hq
    cases σ with
    | cache => exact absurd hlate id
    | startCov => exact absurd hlate id
    | eulerCov l => exact absurd hlate id
    | node kk i' j =>
      exact (dirKL_node_dist_retained prior hN C Dh kk i' j (dirKL_node_unshared P kk i' j i) hret).2
    | auxCov kk pt =>
      have hexp : Real.exp (dirApproxV3KLSlotTime P hJ hNv s h (.auxCov kk pt) - s) = Real.exp (3 * h) := by
        congr 1
        show s + 3 * h - s = 3 * h
        ring
      have key := (dirKL_aux_dist_retained prior hN C Dh hKJ hh6 kk pt hret).2
      show ‖RhoJ.coarsePotentialPoint cρ hJ prior s h P.Cstar q.1 (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt) -
        (q.1 + (Real.exp (dirApproxV3KLSlotTime P hJ hNv s h (.auxCov kk pt) - s) - 1) •
          Channel.posteriorMean prior s q.1)‖ ≤ _
      rw [hexp]
      exact key
    | validation i' j => exact (dirKL_val_dist_retained prior hN C Dh i' j hret).2
  · intro e hlate
    obtain ⟨σ, i⟩ := e
    cases σ with
    | cache => exact absurd hlate id
    | startCov => exact absurd hlate id
    | eulerCov l => exact absurd hlate id
    | node kk i' j => exact hδnode
    | auxCov kk pt => exact hδaux
    | validation i' j => exact hδnode

end DerivedThm

section Families

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)

local notation "E" => EuclideanSpace ℝ ι

/-- The domination constants of the classes (the starting probes: `1`). -/
def dirKLC0 (CE CA CN CV : ℝ) : DirApproxV3KLEval P → ℝ
  | ⟨.cache, _⟩ => 1
  | ⟨.startCov, _⟩ => 1
  | ⟨.eulerCov _, _⟩ => CE
  | ⟨.auxCov _ _, _⟩ => CA
  | ⟨.node _ _ _, _⟩ => CN
  | ⟨.validation _ _, _⟩ => CV

/-- The certified set of the evaluation `e`: `univ` for the starting probes (`T = id`, dominated by `μ ≤ q_s` without any certificate), `S₀` otherwise. -/
def dirKLSset (S0 : Set E) : DirApproxV3KLEval P → Set E
  | ⟨.startCov, _⟩ => univ
  | _ => S0

theorem measurableSet_dirKLSset {S0 : Set E} (hS0 : MeasurableSet S0) (e : DirApproxV3KLEval P) :
    MeasurableSet (dirKLSset P S0 e) := by
  obtain ⟨σ, i⟩ := e
  cases σ <;> first | exact MeasurableSet.univ | exact hS0

/-- **The exact-score comparison input, by classes.**  The restricted law of the exact-score nominal maps is dominated by `C q_u` on a set `S₀` of starting points:
for the Euler maps at every `τ ∈ [0, 3h]` (`dirApproxR0_eulerMap_domination`), the auxiliary points, the candidate values at the Picard nodes and at the
validation nodes (`ExpG.rhoJ_comparison_domination(_schedule)`).  The starting probes (`T = id`) need no hypothesis: `μ ≤ q_s`. -/
theorem dirKL_hnom_of_families (hh : 0 ≤ h) (μ : Measure E) (hmu : μ ≤ Channel.outputLaw prior s) (S0 : Set E)
    (CE CA CN CV : ℝ) (cρ : ℝ) [RhoJ.RhoJOK P.J cρ] (hKJ : P.K ≤ P.J)
    (hE : ∀ τ ∈ Icc (0 : ℝ) (3 * h),
      (μ.restrict S0).map (Posterior.eulerMap prior s τ) ≤ ENNReal.ofReal CE • Channel.outputLaw prior (s + τ))
    (hA : ∀ (kk : Fin P.K) (pt : Posterior.HullIndex P.J),
      (μ.restrict S0).map (fun z => RhoJ.coarsePotentialPoint cρ hJ prior s h P.Cstar z
        (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt)) ≤ ENNReal.ofReal CA • Channel.outputLaw prior (s + 3 * h))
    (hN : ∀ (kk : Fin P.K) (i j : Fin P.J),
      (μ.restrict S0).map (canonicalCoarsePicard prior hJ s h kk.val (coarseNode hJ s h i j)) ≤
        ENNReal.ofReal CN • Channel.outputLaw prior (coarseNode hJ s h i j))
    (hV : ∀ (i : Fin P.J) (j : Fin (P.Nval + 1)),
      (μ.restrict S0).map (canonicalCoarsePicard prior hJ s h P.K (dirApproxValNode hNv s h i j)) ≤
        ENNReal.ofReal CV • Channel.outputLaw prior (dirApproxValNode hNv s h i j)) :
    ∀ e : DirApproxV3KLEval P, e.1 ≠ .cache →
      (μ.restrict (dirKLSset P S0 e)).map (dirKLExactMap prior P hJ hNv s h cρ hKJ e) ≤
        ENNReal.ofReal (dirKLC0 P CE CA CN CV e) • Channel.outputLaw prior (dirApproxV3KLSlotTime P hJ hNv s h e.1) := by
  intro e he
  obtain ⟨σ, i⟩ := e
  cases σ with
  | cache => exact absurd rfl he
  | startCov =>
    show (μ.restrict univ).map id ≤ ENNReal.ofReal 1 • Channel.outputLaw prior s
    rw [Measure.map_id, ENNReal.ofReal_one, one_smul, Measure.restrict_univ]
    exact hmu
  | eulerCov l =>
    obtain ⟨hl0, hlh, -, -⟩ := dirKLGood_euler_time_bounds P hh l.succ
    exact hE _ ⟨hl0, hlh⟩
  | auxCov kk pt => exact hA kk pt
  | node kk i' j => exact hN kk i' j
  | validation i' j => exact hV i' j

end Families

section StartCert

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
  {kl : DirKLKLParams} {d1 : ℝ}

/-- **The starting certificates of a retained history after the starting slot**: the exponential moment bound `(1/32, 16 d₁)` (the starting event) and the covariance
bound `|C_s(z)|_F ≤ 3 κ_mom L` (the conclusion of the starting test, accepted without a false decision).  These are the hypotheses `R0Start` of the Euler comparison
`dirKL_hE_of_R0Start` (with `3 κ_mom L ≤ 12 L_h`), so a set `S₀` containing `{z | starting event ∧ covariance bound}` carries every retained history after the starting slot. -/
theorem dirKL_retained_start_cert (Num : DirKLGoodNum h d1 Ec k kn kv) {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    {σ : DirApproxV3KLSlot P} (hσ : (.startCov : DirApproxV3KLSlot P) < σ)
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl σ) :
    PosteriorExpMoment prior s q.1 (1 / 32) (16 * d1) ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ 3 * (P.κmom * P.L) :=
  ⟨dirKLGood_retained_start prior hret hσ Num,
    dirKLGood_conclusion_slot prior (σ := .startCov) (by nofun) (by nofun)
      (dirKLGood_retained_before prior hret hσ).2 (dirKLGood_retained_decision prior hret hσ)⟩

end StartCert

section EulerFamily

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **The Euler family of `dirKL_hnom_of_families`, derived**: on a measurable set `S₀` of starting points carrying the starting certificates `R0Start`
(exponential moment `(1/32, 16 d₁)` and `|C_s|_F ≤ 12 L`), `(μ.restrict S₀).map (eulerMap prior s τ) ≤ e q_{s+τ}` for every `τ ∈ [0, 3h]`
(`dirApproxR0_eulerMap_domination`; no certificate at the look-ahead point, no auxiliary point and no Jeffreys premise). -/
theorem dirKL_hE_of_R0Start {ϑ : ℝ} {N : ℕ} {b d1 h L Cstar s : ℝ}
    (p : SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale ϑ (N + 1) b d1 h L Cstar) (h3 : 3 * h ≤ Real.log 2)
    (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞) (S0 : Set (EuclideanSpace ℝ ι)) (hS : MeasurableSet S0)
    (hS0 : ∀ x ∈ S0, R0Start prior s L d1 x) (μ : Measure (EuclideanSpace ℝ ι))
    (hμ : μ ≤ Channel.outputLaw prior s) :
    ∀ τ ∈ Icc (0 : ℝ) (3 * h),
      (μ.restrict S0).map (Posterior.eulerMap prior s τ) ≤
        ENNReal.ofReal (Real.exp 1) • Channel.outputLaw prior (s + τ) := fun τ hτ =>
  dirApproxR0_eulerMap_domination prior s h Cstar L b d1 p.toCoarseTrajectoryScale h3 hprior S0 hS hS0 μ hμ τ hτ

end EulerFamily

section CertSet

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
  {kl : DirKLKLParams} {d1 : ℝ}

/-- **The certified set carries the retained histories** (the hypothesis `hqS` of `dirKL_probGood_compl_le_wired_derived`): if `S₀` contains every starting point with
the starting event `(1/32, 16 d₁)` and the covariance bound `|C_s(z)|_F ≤ 3 κ_mom L` (the set of `R0Start`, and the set on which the exact-score certificates `RhoGood` hold by
`lastCoarse_rhoGood_exp`), then every history retained at a later slot starts in `S₀`. -/
theorem dirKL_hqS_of_startSet (Num : DirKLGoodNum h d1 Ec k kn kv) (S0 : Set (EuclideanSpace ℝ ι))
    (hS0 : ∀ z : EuclideanSpace ℝ ι, PosteriorExpMoment prior s z (1 / 32) (16 * d1) →
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (P.κmom * P.L) → z ∈ S0)
    (RetAll : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)) (e : DirApproxV3KLEval P)
    (he : e.1 ≠ .cache) (hes : e.1 ≠ .startCov) :
    ∀ q ∈ dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e, q.1 ∈ S0 := by
  intro q hq
  obtain ⟨⟨⟨hret, -⟩, -⟩, -⟩ := hq
  obtain ⟨σ, i⟩ := e
  have hlt : (.startCov : DirApproxV3KLSlot P) < σ := by
    cases σ with
    | cache => exact absurd rfl he
    | startCov => exact absurd rfl hes
    | eulerCov l => exact dirKLGood_start_lt_euler l
    | node kk i' j => exact dirKLGood_start_lt_node kk i' j
    | auxCov kk pt => exact dirKLGood_start_lt_aux kk pt
    | validation i' j => exact dirKLGood_start_lt_validation i' j
  obtain ⟨h1, h2⟩ := dirKL_retained_start_cert prior Num hlt hret
  exact hS0 q.1 h1 h2

end CertSet

end SqrtDiffusion.Algorithm.DirectApprox
