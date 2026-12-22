import SqrtDiffusion.CurrentMatching.KernelCompiler
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Composition.Prod

/-! Disintegration of a reused private seed by the next action, before the
deterministic oracle reply is appended to the public history. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.SeedDisintegration
open KernelCompiler SqrtDiffusion.Algorithm.Execution
variable {Ω Q R O : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]

theorem measurable_dropLast {X : Type*} [MeasurableSpace X] :
    Measurable (List.dropLast : List X → List X) := by
  apply measurable_from_finiteList
  intro n
  cases n with
  | zero => simp only [List.ofFn_zero,List.dropLast_nil]; exact measurable_const
  | succ n =>
    have he (v : Fin (n+1) → X) : (List.ofFn v).dropLast = List.ofFn (Fin.init v) := by
      rw [List.ofFn_succ_last]
      simp only [List.dropLast_append_cons,List.dropLast_singleton,List.append_nil]
      rfl
    simp only [he]
    exact (measurable_finiteList_ofFn n).comp (Measurable.of_eval fun i => measurable_pi_apply i.castSucc)

def lastQuery (q₀ : Q) (r₀ : R) (h : History Q R) : Q :=
  (h[h.length-1]?.getD (q₀,r₀)).1

theorem measurable_lastQuery (q₀ : Q) (r₀ : R) : Measurable (lastQuery q₀ r₀) := by
  have hi : Measurable (fun h : History Q R => h.length-1) :=
    (measurable_of_countable (f:=fun n : ℕ => n-1)).comp measurable_finiteList_length
  exact measurable_nat_cases (fun h : History Q R => h.length-1) hi
    (fun n h => (h[n]?.getD (q₀,r₀)).1)
    (fun n => measurable_fst.comp (measurable_finiteList_getD n (q₀,r₀)))

omit [MeasurableSpace Q] [MeasurableSpace R] in
theorem dropLast_snoc (h : History Q R) (q : Q) (r : R) :
    (h++[(q,r)]).dropLast = h := by simp

omit [MeasurableSpace Q] [MeasurableSpace R] in
theorem lastQuery_snoc (q₀ : Q) (r₀ : R) (h : History Q R) (q : Q) (r : R) :
    lastQuery q₀ r₀ (h++[(q,r)]) = q := by
  simp [lastQuery]

/-- Joint action and retained seed at a public history. The seed is not
redrawn: it is distributed according to the history-dependent seed kernel. -/
def actionSeedJoint (B : History Q R × Ω → O ⊕ Q) (_hB : Measurable B)
    (σ : Kernel (History Q R) Ω) : Kernel (History Q R) ((O ⊕ Q) × Ω) :=
  ((Kernel.id : Kernel (History Q R) (History Q R)).prod σ).map (fun p => (B p,p.2))

instance actionSeedJoint_markov (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (σ : Kernel (History Q R) Ω) [IsMarkovKernel σ] : IsMarkovKernel (actionSeedJoint B hB σ) :=
  Kernel.IsMarkovKernel.map _ (hB.prodMk measurable_snd)

theorem actionSeedJoint_apply (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (σ : Kernel (History Q R) Ω) [IsSFiniteKernel σ] (h : History Q R) :
    actionSeedJoint B hB σ h = (σ h).map (fun w => (B (h,w),w)) := by
  rw [actionSeedJoint,Kernel.map_apply _ (hB.prodMk measurable_snd),Kernel.prod_apply,
    Kernel.id_apply,Measure.dirac_prod,Measure.map_map (hB.prodMk measurable_snd) measurable_prodMk_left]
  rfl

variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace (O ⊕ Q)]

/-- Conditioning is on the requested action at the old history. The newly
appended reply is not used as a dummy conditioning coordinate. -/
def nextSeedKernel (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (σ : Kernel (History Q R) Ω) [IsMarkovKernel σ] (q₀ : Q) (r₀ : R) : Kernel (History Q R) Ω :=
  (actionSeedJoint B hB σ).condKernel.comap
    (fun h => (h.dropLast,Sum.inr (lastQuery q₀ r₀ h)))
    (measurable_dropLast.prodMk (measurable_inr.comp (measurable_lastQuery q₀ r₀)))

instance nextSeedKernel_markov (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (σ : Kernel (History Q R) Ω) [IsMarkovKernel σ] (q₀ : Q) (r₀ : R) :
    IsMarkovKernel (nextSeedKernel B hB σ q₀ r₀) := by
  unfold nextSeedKernel
  infer_instance

theorem nextSeedKernel_snoc (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (σ : Kernel (History Q R) Ω) [IsMarkovKernel σ] (q₀ : Q) (r₀ : R)
    (h : History Q R) (q : Q) (r : R) :
    nextSeedKernel B hB σ q₀ r₀ (h++[(q,r)]) = (actionSeedJoint B hB σ).condKernel (h,.inr q) := by
  simp [nextSeedKernel,Kernel.comap_apply,lastQuery_snoc]

/-- The full disintegration identity holds separately at every old history;
no uniform choice of a null set across oracle fields is used. -/
theorem action_seed_disintegration (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (σ : Kernel (History Q R) Ω) [IsMarkovKernel σ] (h : History Q R)
    (g : (O ⊕ Q) × Ω → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ a, ∫⁻ w, g (a,w) ∂(actionSeedJoint B hB σ).condKernel (h,a)
      ∂(actionSeedJoint B hB σ).fst h) = ∫⁻ w, g (B (h,w),w) ∂σ h := by
  rw [ProbabilityTheory.lintegral_condKernel hg h,actionSeedJoint_apply]
  exact lintegral_map hg (hB.prodMk measurable_snd |>.comp measurable_prodMk_left)

/-- Conditional seed distributions at each depth, selected without fixing
an oracle field. Values away from that depth remain legal kernel values. -/
def seedKernels (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) :
    ℕ → {σ : Kernel (History Q R) Ω // IsMarkovKernel σ}
  | 0 => ⟨Kernel.const _ μ,inferInstance⟩
  | n+1 =>
      let σ := seedKernels B hB μ q₀ r₀ n
      let _ : IsMarkovKernel σ.val := σ.property
      ⟨nextSeedKernel B hB σ.val q₀ r₀,inferInstance⟩

def policyAt (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) (n : ℕ) :
    Kernel (History Q R) (O ⊕ Q) :=
  let σ := seedKernels B hB μ q₀ r₀ n
  (actionSeedJoint B hB σ.val).fst

instance policyAt_markov (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) (n : ℕ) :
    IsMarkovKernel (policyAt B hB μ q₀ r₀ n) := by
  let : IsMarkovKernel (seedKernels B hB μ q₀ r₀ n).val := (seedKernels B hB μ q₀ r₀ n).property
  unfold policyAt
  infer_instance

/-- The single public policy uses the actual length of its finite history. -/
def policy (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) :
    Kernel (History Q R) (O ⊕ Q) where
  toFun h := policyAt B hB μ q₀ r₀ h.length h
  measurable' := measurable_nat_cases List.length measurable_finiteList_length
    (fun n h => policyAt B hB μ q₀ r₀ n h) (fun n => (policyAt B hB μ q₀ r₀ n).measurable)

instance policy_markov (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) :
    IsMarkovKernel (policy B hB μ q₀ r₀) where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure (policyAt B hB μ q₀ r₀ h.length h)
    infer_instance

end SqrtDiffusion.CurrentMatching.SeedDisintegration
