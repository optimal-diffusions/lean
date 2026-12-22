import DiffusionLower.Revision20261203.PreprocessingWrappedNativeSeedAverage
import DiffusionLower.CurrentManuscript.WrappedTargetTwoNative
import DiffusionLower.CurrentManuscript.SharpConditionalTV
import DiffusionLower.CurrentManuscript.PreprocessingTargetMass
import DiffusionLower.Revision20261203.PreprocessingWrappedConditionalTVLedger
import DiffusionLower.Revision20261203.PreprocessingExposureBudget
import DiffusionLower.Revision20261203.PreprocessingConditionalFreshAverage

/-! The physical target and exact saved-state wrapped sampler, with adaptive payment
converted to original averaged conditional total variation. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal BigOperators
namespace DiffusionLower.CurrentManuscript
open Revision20261203
noncomputable section
set_option maxHeartbeats 3300000
variable {r m k N : ℕ} {I Ω Λ S : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
variable [∀ i : I, Nonempty {j : I // j≠i}]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

omit [Nonempty I] [∀ i : I, Nonempty {j : I // j≠i}] in
private theorem wrapped_conditional_swap_exposed_cells {X D Q R : Type*}
    [MeasurableSpace X] [MeasurableSpace D] [MeasurableSpace Q] [MeasurableSpace R]
    (A : Algorithm (D × Ω) Q R S)
    (data : (I → X) × ((Fin N → I) × Ω) → D) (hD : Measurable data)
    (oracle : (I → X) → Q → R)
    (hOracle : Measurable (fun p : (I → X) × Q => oracle p.1 p.2))
    (pick : Q → Option I) (hPick : ∀ i, MeasurableSet {q | pick q=some i}) (J : Finset I) :
    MeasurableSet {p : (I → X) × ((Fin N → I) × Ω) |
      exposedThroughOffline A p.2.1 p.2.2 (data p) (oracle p.1) pick=J} := by
  let W := (Fin N → I) × Ω
  let X' := I → X
  let d : W × X' → D := data ∘ Prod.swap
  let j : W → Fin N → I := Prod.fst
  have hj (u : Fin N) : Measurable (fun w => j w u) :=
    (measurable_pi_apply u).comp measurable_fst
  let E : Set (W × X') := {p | exposedThroughOffline A (j p.1) p.1.2 (d p) (oracle p.2) pick=J}
  have hE : MeasurableSet E := joint_exposed_history_cells A d (hD.comp measurable_swap)
    j hj Prod.snd measurable_snd oracle hOracle pick hPick J
  change MeasurableSet ((Prod.swap : X' × W → W × X') ⁻¹' E)
  exact hE.preimage measurable_swap

omit [Nonempty I] [∀ i : I, Nonempty {j : I // j≠i}] [DecidableEq I]
  [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem wrapped_ae_coordinate_project {B Z W : Type*}
    [MeasurableSpace B] [MeasurableSpace Z] [MeasurableSpace W]
    (ν : I → Measure B) [∀ i,IsProbabilityMeasure (ν i)]
    (ω : Measure W) [IsProbabilityMeasure ω] (μ : Measure Z)
    (f : B → Z) (hf : Measurable f) (hProject : ∀ i, (ν i).map f=μ)
    (S : Z → Prop) (hGood : ∀ᵐ z ∂μ,S z) :
    ∀ᵐ p : (I → B) × W ∂((Measure.pi ν).prod ω),∀ i,S (f (p.1 i)) := by
  rw [ae_all_iff]
  intro i
  have h1 : ∀ᵐ z ∂(ν i).map f,S z := by rw [hProject i]; exact hGood
  have h2 : ∀ᵐ b ∂ν i,S (f b) := ae_of_ae_map hf.aemeasurable h1
  have h3 : ∀ᵐ b : I → B ∂Measure.pi ν,S (f (b i)) :=
    (measurePreserving_eval ν i).quasiMeasurePreserving.ae h2
  let f₀ : (I → B) × W → (I → B) := Prod.fst
  have h₀ : MeasurePreserving f₀ ((Measure.pi ν).prod ω) (Measure.pi ν) :=
    measurePreserving_fst
  exact h₀.quasiMeasurePreserving.ae h3

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem current_wrapped_own_target_mass_real
    (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v a lo α : ℝ} (hl : 0<ell) (hv : 0<v) (ha : 0<a)
    (hSep : ∀ i j,i≠j→a≤‖c i-c j‖^2) (hlo : 1≤lo) (hα : 0≤α)
    (hαMass : ENNReal.ofReal α ≤ (1/2)*
      ((1-ENNReal.ofReal ((Fintype.card I:ℝ)*exp (-a/96)))-
        (Fintype.card I:ℝ≥0∞)*ENNReal.ofReal (exp (-(lo-1)^2/2)))*
      ENNReal.ofReal (1-(2/exp 1)^((m:ℝ)/2)))
    (books : I → WrappedPrivateBook m n) (hp : ∀ i,lo≤(books i).2.1) (seen : Finset I) :
    let T := smoothed (wrappedPrivateTruePrior c n ell v books) 2
    let E : Set (Euc (r+m)) := {x | wrappedPrivateUnseenTest c n ell (2*sqrt m) seen books x}
    α*(1-(seen.card:ℝ)/Fintype.card I)≤T.real E := by
  intro T E
  let L := (Fintype.card I:ℝ≥0∞)
  let J := Finset.univ \ seen
  have hNative := current_wrapped_private_target_mass_two c n hn hl hv ha hSep hlo books hp seen
  have hBound : (L⁻¹*(J.card:ℝ≥0∞))*ENNReal.ofReal α≤T E :=
    (mul_le_mul' le_rfl hαMass).trans hNative
  have hL : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty I›
  have hPort : 0≤1-(seen.card:ℝ)/Fintype.card I :=
    sub_nonneg.2 ((div_le_one hL).2 (by exact_mod_cast Finset.card_le_univ seen))
  have heq : L⁻¹*(J.card:ℝ≥0∞)=ENNReal.ofReal (1-(seen.card:ℝ)/Fintype.card I) := by
    have hCard : (J.card:ℝ)=(Fintype.card I:ℝ)-seen.card := by
      unfold J
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
        Nat.cast_sub (Finset.card_le_univ seen)]
    have hId : (J.card:ℝ)/(Fintype.card I:ℝ)=1-(seen.card:ℝ)/Fintype.card I := by
      rw [hCard,sub_div,div_self hL.ne']
    rw [← hId,ENNReal.ofReal_div_of_pos hL,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
    change L⁻¹*(J.card:ℝ≥0∞)=(J.card:ℝ≥0∞)/L
    rw [div_eq_mul_inv, mul_comm]
  rw [heq,← ENNReal.ofReal_mul hPort] at hBound
  let P := wrappedPrivateTruePrior c n ell v books
  let _ : IsProbabilityMeasure P := wrapped_private_true_prior_probability c n hn hl hv books
  let _ : IsProbabilityMeasure T := by change IsProbabilityMeasure (smoothed P 2); exact isProbabilityMeasure_smoothed P 2
  have hReal := ENNReal.toReal_mono (measure_ne_top T E) hBound
  rw [ENNReal.toReal_ofReal (mul_nonneg hPort hα)] at hReal
  change α*(1-(seen.card:ℝ)/Fintype.card I) ≤ (T E).toReal
  simpa only [mul_comm] using hReal

private theorem abstract_test_sections {H Y : Type*} [MeasurableSpace H]
    [MeasurableSpace Y] (f : H → Set Y)
    (hf : MeasurableSet {z : H × Y | z.2 ∈ f z.1}) (h : H) :
    MeasurableSet (f h) := by
  let g : Y → H × Y := fun y => (h,y)
  have hg : Measurable g := measurable_const.prodMk measurable_id
  change MeasurableSet (g ⁻¹' {z : H × Y | z.2 ∈ f z.1})
  exact hf.preimage hg

private theorem abstract_mapped_section_mass {H Y B : Type*}
    [MeasurableSpace H] [MeasurableSpace Y] [MeasurableSpace B]
    (f : H × B → Y) (hf : Measurable f)
    (E : H → Set Y) (hE : MeasurableSet {p : H × Y | p.2 ∈ E p.1})
    (μ : Measure B) [SFinite μ] :
    Measurable (fun h => (μ.map (fun b => f (h,b))) (E h)) := by
  let V : Set (H × B) := {p | f p∈E p.1}
  let g : H × B → H × Y := fun q => (q.1,f q)
  have hg : Measurable g := measurable_fst.prodMk hf
  have hV : MeasurableSet V := hE.preimage hg
  have hEq (h : H) : (μ.map (fun b => f (h,b))) (E h)=μ (Prod.mk h ⁻¹' V) := by
    let Q : B → H × B := Prod.mk h
    have hQ : Measurable Q := measurable_prodMk_left
    change (μ.map (f ∘ Q)) (E h)=_
    exact Measure.map_apply (hf.comp hQ) (abstract_test_sections E hE h)
  rw [funext hEq]
  exact measurable_measure_prodMk_left hV

theorem current_wrapped_native_conditional_tv_lower
    (A : Algorithm ((Fin N → Euc (r+m)) × Ω) (WrappedPhysicalQuery r m) (Euc (r+m)) S)
    (F : Algorithm (((Fin N → Euc (r+m)) × S) × Λ) (WrappedPhysicalQuery r m) (Euc (r+m)) (Euc (r+m)))
    (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v T eps a lo : ℝ} (hl : 0<ell) (hv : 0<v) (hT : 0<T)
    (μ : Measure (WrappedPrivateBook m n)) [IsProbabilityMeasure μ]
    (ν : I → Measure (WrappedActualBundle r m N n)) [∀ i, IsProbabilityMeasure (ν i)]
    (hProject : ∀ i, (ν i).map Prod.fst=μ)
    (selectors : Measure (Fin N → I)) [IsProbabilityMeasure selectors]
    (pre : Measure Ω) [IsProbabilityMeasure pre] (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    {rate blind α τ η γ : ℝ}
    (hα : 0≤α) (hρ : 0<rate) (hblind : 0≤blind) (hγ : 0≤γ)
    (hGap : γ≤α*(1-η)-τ-blind)
    (ha : 0<a) (hSep : ∀ i j,i≠j→a≤‖c i-c j‖^2) (hlo : 1≤lo)
    (hLo : ∀ᵐ b ∂μ, lo≤b.2.1)
    (hαMass : ENNReal.ofReal α ≤ (1/2)*
      ((1-ENNReal.ofReal ((Fintype.card I:ℝ)*exp (-a/96)))-
        (Fintype.card I:ℝ≥0∞)*ENNReal.ofReal (exp (-(lo-1)^2/2)))*
      ENNReal.ofReal (1-(2/exp 1)^((m:ℝ)/2)))
    (hBudget : 2*(N:ℝ)≤η*(Fintype.card I:ℝ))
    (hV : ∀ q i, wrappedActualPick c q=some i → 1/2<q.1.1 → q.1.1<2*T →
      μ {p | wrappedPrivateCorrectionVisible c i n ell v q.1.1 eps q.2 p}≤ENNReal.ofReal rate)
    (hB : ∀ x, μ {p | wrappedPrivatePeriodicHit n ell (2*sqrt m) p x}≤ENNReal.ofReal blind) :
    let P := Measure.pi ν
    let σ := selectors.prod pre
    let X := I → WrappedActualBundle r m N n
    let H := X × ((Fin N → I) × Ω)
    let data : H → (Fin N → Euc (r+m)) := fun p => wrappedSelectProspectiveRows p.2.1 p.1
    let oracle : X → WrappedPhysicalQuery r m → Euc (r+m) := fun b =>
      wrappedPrivateBookOracle c n ell v T eps Finset.univ (Prod.fst ∘ b)
    let _seen : H → Finset I := fun p =>
      exposedThroughOffline A p.2.1 p.2.2 (data p) (oracle p.1) (wrappedActualPick c)
    let seed : H → ((Fin N → Euc (r+m)) × S) := fun p =>
      (data p,A.result (oracle p.1) (data p,p.2.2))
    let out : H × Λ → Euc (r+m) := fun p => F.result (oracle p.1.1) (seed p.1,p.2)
    let count : H × Λ → ℝ≥0∞ := fun p => F.queryCount (oracle p.1.1) (seed p.1,p.2)
    let Q : H → Measure (Euc (r+m)) := fun p => fresh.map (fun l => out (p,l))
    let target : H → Measure (Euc (r+m)) := fun p =>
      smoothed (wrappedPrivateTruePrior c n ell v (Prod.fst ∘ p.1)) 2
    let TV : H → ℝ := fun p => @wrappedConditionalTV (Euc (r+m)) _ (target p) (Q p)
    let νhist := P.prod σ
    (∀ o s, A.queryCount o s=(N:ℝ≥0∞)) →
    Integrable TV νhist → (∫ p, TV p ∂νhist)≤τ →
    ENNReal.ofReal (γ/(6*rate)) ≤ ∫⁻ p, count p ∂(νhist.prod fresh) := by
  intro P σ X H data oracle seen seed out count Q target TV νhist hExact hTV hAcc
  let _ : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  let _ : IsProbabilityMeasure σ := inferInstanceAs (IsProbabilityMeasure (selectors.prod pre))
  let _ : IsProbabilityMeasure νhist := inferInstanceAs (IsProbabilityMeasure (P.prod σ))
  have htarget (p : H) : IsProbabilityMeasure (target p) := by
    let M := wrappedPrivateTruePrior c n ell v (Prod.fst ∘ p.1)
    let _ : IsProbabilityMeasure M := wrapped_private_true_prior_probability c n hn hl hv _
    change IsProbabilityMeasure (smoothed M 2)
    exact isProbabilityMeasure_smoothed _ 2
  let R : ℝ := 2*sqrt m
  let test : H → Set (Euc (r+m)) := fun p =>
    {x | wrappedPrivateUnseenTest c n ell R (seen p) (Prod.fst ∘ p.1) x}
  have hD : Measurable data := by
    apply Measurable.of_eval
    intro j
    have hCoord (i : I) : Measurable (fun p : H => (p.1 i).2 j) :=
      (measurable_pi_apply j).comp (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
    have hSel : Measurable (fun p : H => p.2.1 j) :=
      (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    intro E hE
    have eq : (fun p : H => data p j) ⁻¹' E =
        ⋃ i : I, {p : H | p.2.1 j=i} ∩ (fun p : H => (p.1 i).2 j) ⁻¹' E := by
      ext p
      simp only [data,wrappedSelectProspectiveRows,mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
      exact ⟨fun h => ⟨p.2.1 j,rfl,h⟩,fun ⟨i,hi,h⟩ => hi.symm ▸ h⟩
    rw [eq]
    exact MeasurableSet.iUnion (fun i => ((measurableSet_singleton i).preimage hSel).inter (hE.preimage (hCoord i)))
  have hBook : Measurable (fun p : X => Prod.fst ∘ p) :=
    Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
  let G : X × WrappedPhysicalQuery r m → (I → WrappedPrivateBook m n) × WrappedPhysicalQuery r m :=
    fun p => (Prod.fst ∘ p.1,p.2)
  have hG : Measurable G := (hBook.comp measurable_fst).prodMk measurable_snd
  have hOracle : Measurable (fun p : X × WrappedPhysicalQuery r m => oracle p.1 p.2) := by
    change Measurable ((fun p : (I → WrappedPrivateBook m n) × WrappedPhysicalQuery r m =>
      wrappedPrivateBookOracle c n ell v T eps Finset.univ p.1 p.2) ∘ G)
    exact (wrappedPrivateBookOracle_borel c n hn hl hv T eps Finset.univ).comp hG
  let preInput : H → X × ((Fin N → Euc (r+m)) × Ω) :=
    fun p => (p.1,(data p,p.2.2))
  have hI : Measurable preInput :=
    measurable_fst.prodMk (hD.prodMk (measurable_snd.comp measurable_snd))
  let o₀ : X × ((Fin N → Euc (r+m)) × Ω) → S := fun p => A.result (oracle p.1) p.2
  have ho₀ : Measurable o₀ := A.measurable_result hOracle
  have hSeed : Measurable seed := by
    change Measurable (fun p : H => (data p,(o₀ ∘ preInput) p))
    exact hD.prodMk (ho₀.comp hI)
  let freshInput : H × Λ → X × (((Fin N → Euc (r+m)) × S) × Λ) :=
    fun p => (p.1.1,(seed p.1,p.2))
  have hFreshInput : Measurable freshInput :=
    (measurable_fst.comp measurable_fst).prodMk ((hSeed.comp measurable_fst).prodMk measurable_snd)
  let o₁ : X × (((Fin N → Euc (r+m)) × S) × Λ) → Euc (r+m) :=
    fun p => F.result (oracle p.1) p.2
  have ho₁ : Measurable o₁ := F.measurable_result hOracle
  have hOut : Measurable out := by
    change Measurable (o₁ ∘ freshInput)
    exact ho₁.comp hFreshInput
  have hQ (p : H) : IsProbabilityMeasure (Q p) := by
    let f : Λ → H × Λ := fun l => (p,l)
    have hf : Measurable f := measurable_prodMk_left
    change IsProbabilityMeasure (fresh.map (out ∘ f))
    exact (Measure.isProbabilityMeasure_map_iff (hOut.comp hf).aemeasurable).2 inferInstance
  have hHist (J : Finset I) : MeasurableSet {p : H | seen p=J} := by
    exact wrapped_conditional_swap_exposed_cells A data hD oracle hOracle
      (wrappedActualPick c) (wrapped_actual_pick_measurable_fiber c) J
  let V : H × Euc (r+m) → (I → WrappedPrivateBook m n) × Euc (r+m) :=
    fun p => (Prod.fst ∘ p.1.1,p.2)
  have hM : Measurable V := (hBook.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have hTest : MeasurableSet {p : H × Euc (r+m) | p.2∈test p.1} := by
    let U := fun J : Finset I => {q : (I → WrappedPrivateBook m n) × Euc (r+m) |
      wrappedPrivateUnseenTest c n ell R J q.1 q.2}
    have H : {p : H × Euc (r+m) | p.2∈test p.1} =
        ⋃ J : Finset I, ((Prod.fst : H × Euc (r+m) → H) ⁻¹' {p : H | seen p=J}) ∩ V ⁻¹' U J := by
      ext p
      simp only [test,mem_ofPred_eq,mem_iUnion,mem_preimage,mem_inter_iff,U,V]
      exact ⟨fun h => ⟨seen p.1,rfl,h⟩,fun ⟨J,h,h'⟩ => h.symm ▸ h'⟩
    rw [H]
    exact MeasurableSet.iUnion (fun J =>
      ((hHist J).preimage measurable_fst).inter ((wrapped_private_unseen_test_joint_borel c n ell R J).preimage hM))
  have hMem (p : H) : MeasurableSet (test p) :=
    abstract_test_sections test hTest p
  have hOutMass : Measurable (fun p : H => Q p (test p)) :=
    abstract_mapped_section_mass out hOut test hTest fresh
  let portion : H → ℝ := fun p => ((seen p).card:ℝ)/Fintype.card I
  have hPart : Integrable portion νhist := exposure_fraction_integrable νhist seen hHist
  have hSeen : (∫ p, portion p ∂νhist)≤η := by
    have hCard : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty I›
    have hPoint (p : H) : portion p≤η := by
      have hc := current_offline_exposed_count A p.2.1 p.2.2 (data p) (oracle p.1)
        (wrappedActualPick c) (hExact _ _)
      have hcR : ((seen p).card:ℝ)≤2*(N:ℝ) := by exact_mod_cast hc
      apply (div_le_iff₀ hCard).mpr
      exact hcR.trans hBudget
    calc
      _ ≤ ∫ _ : H, η ∂νhist := integral_mono hPart (integrable_const η) hPoint
      _ = η := by rw [integral_const,probReal_univ,one_smul]
  have hEvery : ∀ᵐ p ∂νhist, ∀ i, lo≤(Prod.fst (p.1 i)).2.1 :=
    wrapped_ae_coordinate_project ν σ μ Prod.fst measurable_fst hProject _ hLo
  have hTar : ∀ᵐ p ∂νhist, α*(1-portion p)≤(target p).real (test p) := by
    filter_upwards [hEvery] with p hp
    exact current_wrapped_own_target_mass_real c n hn hl hv ha hSep hlo hα hαMass
      (Prod.fst ∘ p.1) hp (seen p)
  have hCharge : (∫⁻ p, Q p (test p) ∂νhist)≤
      6*ENNReal.ofReal rate*(∫⁻ p, count p ∂(νhist.prod fresh))+ENNReal.ofReal blind :=
    wrapped_native_adaptive_conditional_recognition_average A F c n hn hl hv hT μ ν
      hProject selectors pre fresh hV hB
  exact conditional_recognition_single_tv νhist target Q htarget hQ test hMem hOutMass portion
    hPart hSeen hα hρ hblind hγ hGap hTar hTV hAcc hCharge

end
end DiffusionLower.CurrentManuscript
