import SqrtDiffusion.Algorithm.NovemberGridAnalyticPanelInput

/-! # Score accounting on the actual November recorded intervals

`siteRun` may skip fine-grid points.  In particular the conditional law of the next
*endpoint* alone is not the tower for the time-integrated score in `eq:exact-score-sum`.
Work on the same continuous Markov panel from which the recorded grid is sampled.
The good event is measurable in the pre-transition record; no independence of the
gate from the selected length, the state, or the already observed path is needed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal Function
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u v
variable {N J : ℕ} {E A Ξ : Type u} [mE : MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace Ξ]
variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Tr : ℝ → Kernel (ℝ × E) E} {l r : ℝ}

/-- The time integral of the conditional error at all real times between two
sites (not a Riemann sum over grid times). -/
def rowScore (Tr : ℝ → Kernel (ℝ × E) E) (φ : ℝ × E → ℝ≥0∞)
    (s b : ℝ) (x : E) : ℝ≥0∞ :=
  ∫⁻ t in Ioc s b, ∫⁻ y, φ (t,y) ∂Tr s (t,x)

/-- Its counterpart on the one coupled exact path. -/
def pathScore (Z : ℝ → Ω → E) (φ : ℝ × E → ℝ≥0∞) (s b : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ t in Ioc s b, φ (t,Z t ω)

theorem measurable_rowScore [∀ t, IsMarkovKernel (Tr t)] {φ : ℝ × E → ℝ≥0∞}
    (hφ : Measurable φ) (s b : ℝ) : Measurable (rowScore Tr φ s b) := by
  have H : Measurable (fun p : (ℝ × E) × E => φ (p.1.1,p.2)) :=
    hφ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact ((H.lintegral_kernel_prod_right' (κ := Tr s)).comp measurable_swap).lintegral_prod_right'

theorem measurable_pathScore (M : PathMarkov P Tr l r) {φ : ℝ × E → ℝ≥0∞}
    (hφ : Measurable φ) (s b : ℝ) : Measurable (pathScore M.Zp φ s b) := by
  exact ((hφ.comp (measurable_fst.prodMk M.measurable_Zp)).comp
    measurable_swap).lintegral_prod_right'

/-- Restrict the deterministic-time Markov tower to a past-measurable event
and then integrate the test time. Infinite energies are allowed. -/
theorem restricted_rowScore_eq_pathScore [∀ t, IsMarkovKernel (Tr t)]
    (M : PathMarkov P Tr l r) {φ : ℝ × E → ℝ≥0∞} (hφ : Measurable φ)
    {s b : ℝ} (hls : l ≤ s) (hsr : s ≤ r) (hbr : b ≤ r)
    (V : Set Ω) (hV : MeasurableSet[M.Fil s] V) :
    (∫⁻ ω in V, rowScore Tr φ s b (M.Zp s ω) ∂P) =
    ∫⁻ ω in V, pathScore M.Zp φ s b ω ∂P := by
  have hVa : MeasurableSet V := M.Fil_le s hls hsr _ hV
  have hker : Measurable (fun q : (ℝ × E) × E => φ (q.1.1,q.2)) :=
    hφ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hL : Measurable (fun p : Ω × ℝ => ∫⁻ y,φ (p.2,y) ∂Tr s (p.2,M.Zp s p.1)) :=
    (hker.lintegral_kernel_prod_right' (κ := Tr s)).comp
      (measurable_snd.prodMk ((M.measurable_Zp_at s).comp measurable_fst))
  have hR : Measurable (fun p : Ω × ℝ => φ (p.2,M.Zp p.2 p.1)) :=
    hφ.comp (measurable_snd.prodMk (M.measurable_Zp.comp measurable_swap))
  unfold rowScore pathScore
  conv_lhs => rw [lintegral_lintegral_swap hL.aemeasurable]
  conv_rhs => rw [lintegral_lintegral_swap hR.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hφt : Measurable (fun y : E => φ (t,y)) := hφ.comp (measurable_const.prodMk measurable_id)
  let G : Ω × E → ℝ≥0∞ := (Prod.fst ⁻¹' V).indicator (fun p => φ (t,p.2))
  have hG : Measurable[(M.Fil s).prod mE] G :=
    (hφt.comp (@measurable_snd Ω E (M.Fil s) mE)).indicator
      (hV.preimage (@measurable_fst Ω E (M.Fil s) mE))
  have H := M.markov s t hls ht.1.le (ht.2.trans hbr) G hG
  rw [← lintegral_indicator hVa, ← lintegral_indicator hVa]
  convert H.symm using 1
  · apply lintegral_congr; intro ω; by_cases h : ω ∈ V <;> simp [G,h]
  · apply lintegral_congr; intro ω; by_cases h : ω ∈ V <;> simp [G,h]

omit mE [MeasurableSpace A] [MeasurableSpace Ξ] mΩ in
/-- Pathwise partition: these are consecutive cells of the *actual* adapted run.
Terminal repeats have zero energy. Includes truncation at any finite round. -/
theorem sum_pathScore_recorded_intervals
    (D : State N E × Ξ → Draw J A) (pad : Draw J A) (v : Sample N E Ξ)
    (time : Site N → ℝ) (ht : Monotone time) (Z : ℝ → Ω → E)
    (φ : ℝ × E → ℝ≥0∞) (ω : Ω) (n : ℕ) :
    (∑ i ∈ Finset.range n, pathScore Z φ (time (siteRun D pad v i))
      (time (siteRun D pad v (i+1))) ω) =
      pathScore Z φ (time (siteRun D pad v 0)) (time (siteRun D pad v n)) ω := by
  induction n with
  | zero => simp [pathScore]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold pathScore
    have h₁ := ht (siteRun_mono D pad v (Nat.zero_le n))
    have h₂ := ht (siteRun_mono D pad v (Nat.le_succ n))
    rw [← Set.Ioc_union_Ioc_eq_Ioc h₁ h₂]
    exact (lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)).symm

variable (D : State N E × Ξ → Draw J A) (pad : Draw J A)

omit mE [MeasurableSpace A] [MeasurableSpace Ξ] in
/-- Replacing the unseen suffix does not change the branch event `(start,end)=(a,b)`.
Only the current endpoint and the fresh exogenous seed determine the next site. -/
theorem score_sitePair_clamp_iff (x : Path N E) (ξ : ℕ → Ξ)
    (ab : Site N × Site N) (i : ℕ) :
    sitePair D pad (clampPath ab.1 x,ξ) i = ab ↔ sitePair D pad (x,ξ) i = ab := by
  have aux (x y : Path N E) (hxy : ∀ t ≤ ab.1, x t = y t)
      (H : sitePair D pad (x,ξ) i = ab) : sitePair D pad (y,ξ) i = ab := by
    have hs : siteRun D pad (x,ξ) i = ab.1 := congrArg Prod.fst H
    have hy := siteRun_causal D pad x y ξ ab.1 hxy i hs.le
    have hc : sitePair D pad (x,ξ) i = sitePair D pad (y,ξ) i := by
      apply Prod.ext hy
      change nextSite (siteRun D pad (x,ξ) i) (drawAt D pad (x,ξ) i (siteRun D pad (x,ξ) i)).1 =
        nextSite (siteRun D pad (y,ξ) i) (drawAt D pad (y,ξ) i (siteRun D pad (y,ξ) i)).1
      rw [← hy]; simp [hs, drawAt,readState,hxy _ le_rfl]
    exact hc.symm.trans H
  exact ⟨aux _ _ (fun t ht => clampPath_eq _ _ _ ht),aux _ _ (fun t ht => (clampPath_eq _ _ _ ht).symm)⟩

/-- The `i`th selected interval cost for the conditional transition from its exact start. -/
def recordedRowScore (Tr : ℝ → Kernel (ℝ × E) E) (φ : ℝ × E → ℝ≥0∞)
    (time : Site N → ℝ) (v : Sample N E Ξ) (i : ℕ) : ℝ≥0∞ :=
  rowScore Tr φ (time (sitePair D pad v i).1) (time (sitePair D pad v i).2)
    (current D pad v i).2

/-- Pullback of the actual November grid and external tape to the full panel domain. -/
def panelSample (Z : ℝ → Ω → E) (time : Site N → ℝ) (ω : Ω) (ξ : ℕ → Ξ) : Sample N E Ξ :=
  (sampleGrid time Z ω,ξ)

theorem measurable_recordedRowScore [∀ t, IsMarkovKernel (Tr t)]
    (hD : Measurable D) {φ : ℝ × E → ℝ≥0∞} (hφ : Measurable φ)
    (time : Site N → ℝ) (i : ℕ) : Measurable (fun v => recordedRowScore D pad Tr φ time v i) := by
  have hm : Measurable (fun q : (Site N × Site N) × E => rowScore Tr φ (time q.1.1) (time q.1.2) q.2) :=
    measurable_from_prod_countable_right fun ab => measurable_rowScore (Tr := Tr) hφ (time ab.1) (time ab.2)
  exact hm.comp ((measurable_sitePair D pad hD i).prodMk (measurable_snd.comp
    (measurable_current D pad hD i)))

/-- For a fixed external tape, the conditional *interior-time* score integral on one
actually selected interval equals that of the continuous exact panel on that same interval. -/
theorem recordedRowScore_tower_fixedTape [∀ t, IsMarkovKernel (Tr t)]
    (hD : Measurable D) (M : PathMarkov P Tr l r) {φ : ℝ × E → ℝ≥0∞} (hφ : Measurable φ)
    (time : Site N → ℝ) (ht : Monotone time) (hl : ∀ a, l ≤ time a) (hu : ∀ b, time b ≤ r)
    (ξ : ℕ → Ξ) (i : ℕ) :
    (∫⁻ ω, recordedRowScore D pad Tr φ time (panelSample M.Zp time ω ξ) i ∂P) =
    ∫⁻ ω, pathScore M.Zp φ (time (siteRun D pad (panelSample M.Zp time ω ξ) i))
      (time (siteRun D pad (panelSample M.Zp time ω ξ) (i+1))) ω ∂P := by
  let sample := fun ω => panelSample M.Zp time ω ξ
  let S := fun ω => sitePair D pad (sample ω) i
  let V := fun ab : Site N × Site N => S ⁻¹' {ab}
  have hsample : Measurable sample := (measurable_sampleGrid time M.Zp M.measurable_Zp_at).prodMk measurable_const
  have hV (ab) : MeasurableSet (V ab) := (MeasurableSet.singleton ab).preimage
    ((measurable_sitePair D pad hD i).comp hsample)
  have hpast (ab : Site N × Site N) : MeasurableSet[M.Fil (time ab.1)] (V ab) := by
    let X := fun ω => clampPath ab.1 (sampleGrid time M.Zp ω)
    have had := M.adapted
    have hX : Measurable[M.Fil (time ab.1)] X := by
      let : MeasurableSpace Ω := M.Fil (time ab.1)
      apply Measurable.of_eval
      intro j
      by_cases h : j ≤ ab.1
      · simpa only [X, clampPath, h, ite_true, sampleGrid] using had (time j) (time ab.1) (hl j) (ht h) (hu _)
      · simpa only [X, clampPath, h, ite_false, sampleGrid] using had (time ab.1) (time ab.1) (hl _) le_rfl (hu _)
    let Sc := fun ω => sitePair D pad (X ω,ξ) i
    have hSc : Measurable[M.Fil (time ab.1)] Sc :=
      (measurable_sitePair D pad hD i).comp (hX.prodMk measurable_const)
    have he : V ab = Sc ⁻¹' {ab} := Set.ext fun ω =>
      (score_sitePair_clamp_iff D pad (sampleGrid time M.Zp ω) ξ ab i).symm
    exact he ▸ (MeasurableSet.singleton ab).preimage hSc
  let L := fun ω => recordedRowScore D pad Tr φ time (sample ω) i
  let R := fun ω => pathScore M.Zp φ (time (S ω).1) (time (S ω).2) ω
  have hbranch (ab : Site N × Site N) : (∫⁻ ω in V ab,L ω ∂P) = ∫⁻ ω in V ab,R ω ∂P := by
    calc
      _ = ∫⁻ ω in V ab,rowScore Tr φ (time ab.1) (time ab.2) (M.Zp (time ab.1) ω) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (hV ab)] with ω hω
        have e : S ω = ab := hω
        have es : siteRun D pad (sample ω) i = ab.1 := congrArg Prod.fst e
        change rowScore Tr φ (time (S ω).1) (time (S ω).2) (M.Zp (time (siteRun D pad (sample ω) i)) ω) = _
        rw [e,es]
      _ = ∫⁻ ω in V ab,pathScore M.Zp φ (time ab.1) (time ab.2) ω ∂P :=
        restricted_rowScore_eq_pathScore M hφ (hl _) (hu _) (hu _) _ (hpast ab)
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (hV ab)] with ω hω
        have e : S ω = ab := hω
        simp only [R,e]
  have hdisj : Pairwise (Disjoint on V) := by
    intro a b hab; apply Set.disjoint_left.2; intro ω ha hb; exact hab (ha.symm.trans hb)
  have hall : ⋃ ab, V ab = Set.univ := Set.eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨S ω,rfl⟩
  change (∫⁻ ω,L ω ∂P) = ∫⁻ ω,R ω ∂P
  calc
    _ = ∫⁻ ω in ⋃ ab,V ab,L ω ∂P := by rw [hall,Measure.restrict_univ]
    _ = ∑' ab, ∫⁻ ω in V ab,L ω ∂P := lintegral_iUnion hV hdisj _
    _ = ∑' ab, ∫⁻ ω in V ab,R ω ∂P := tsum_congr hbranch
    _ = ∫⁻ ω in ⋃ ab,V ab,R ω ∂P := (lintegral_iUnion hV hdisj _).symm
    _ = _ := by rw [hall,Measure.restrict_univ]

/-- A finite truncation or the padded full run: no charge is multiplied by the
number of possible lengths or by the number of fine sites. -/
theorem sum_recordedRowScore_le_panel_fixedTape [∀ t, IsMarkovKernel (Tr t)]
    (hD : Measurable D) (M : PathMarkov P Tr l r) {φ : ℝ × E → ℝ≥0∞} (hφ : Measurable φ)
    (time : Site N → ℝ) (ht : Monotone time) (hl : ∀ a, l ≤ time a) (hu : ∀ b, time b ≤ r)
    (ξ : ℕ → Ξ) (n : ℕ) :
    (∫⁻ ω, ∑ i ∈ Finset.range n,recordedRowScore D pad Tr φ time (panelSample M.Zp time ω ξ) i ∂P) ≤
    ∫⁻ ω,pathScore M.Zp φ l r ω ∂P := by
  let sample := fun ω => panelSample M.Zp time ω ξ
  let L := fun i ω => recordedRowScore D pad Tr φ time (sample ω) i
  let R := fun i ω => pathScore M.Zp φ (time (siteRun D pad (sample ω) i))
      (time (siteRun D pad (sample ω) (i+1))) ω
  have hsample : Measurable sample := (measurable_sampleGrid time M.Zp M.measurable_Zp_at).prodMk measurable_const
  have hL (i) : Measurable (L i) := (measurable_recordedRowScore D pad hD hφ time i).comp hsample
  have hR (i) : Measurable (R i) := by
    have hm : Measurable (fun q : (Site N × Site N) × Ω => pathScore M.Zp φ (time q.1.1) (time q.1.2) q.2) :=
      measurable_from_prod_countable_right fun ab => measurable_pathScore M hφ (time ab.1) (time ab.2)
    exact hm.comp (((measurable_sitePair D pad hD i).comp hsample).prodMk measurable_id)
  calc
    _ = ∑ i ∈ Finset.range n,∫⁻ ω,L i ω ∂P := lintegral_finsetSum _ (fun i _ => hL i)
    _ = ∑ i ∈ Finset.range n,∫⁻ ω,R i ω ∂P := Finset.sum_congr rfl fun i _ =>
      recordedRowScore_tower_fixedTape D pad hD M hφ time ht hl hu ξ i
    _ = ∫⁻ ω,∑ i ∈ Finset.range n,R i ω ∂P := (lintegral_finsetSum _ (fun i _ => hR i)).symm
    _ ≤ _ := by
      apply lintegral_mono; intro ω
      change (∑ i ∈ Finset.range n,pathScore M.Zp φ (time (siteRun D pad (sample ω) i))
        (time (siteRun D pad (sample ω) (i+1))) ω) ≤ _
      rw [sum_pathScore_recorded_intervals D pad (sample ω) time ht M.Zp φ ω n]
      exact lintegral_mono_set (Ioc_subset_Ioc (hl _) (hu _))

/-- Product-law global accounting for the actual adaptive grid sampled from `M`.
The external tape can have arbitrary dependence among its coordinates. -/
theorem sum_recordedRowScore_le_time_marginals [∀ t, IsMarkovKernel (Tr t)]
    (hD : Measurable D) (M : PathMarkov P Tr l r) {φ : ℝ × E → ℝ≥0∞} (hφ : Measurable φ)
    (time : Site N → ℝ) (ht : Monotone time) (hl : ∀ a, l ≤ time a) (hu : ∀ b, time b ≤ r)
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T] (n : ℕ) :
    (∫⁻ v, ∑ i ∈ Finset.range n,recordedRowScore D pad Tr φ time v i
      ∂(sampledGridLaw P time M.Zp).prod T) ≤
    ∫⁻ u in Ioc l r, ∫⁻ y, φ (u,y) ∂P.map (M.Zp u) := by
  let L := fun v : Sample N E Ξ => ∑ i ∈ Finset.range n,recordedRowScore D pad Tr φ time v i
  have hL : Measurable L := Finset.measurable_sum _ (fun i _ => measurable_recordedRowScore D pad hD hφ time i)
  have hR : Measurable (fun p : Ω × ℝ => φ (p.2,M.Zp p.2 p.1)) :=
    hφ.comp (measurable_snd.prodMk (M.measurable_Zp.comp measurable_swap))
  calc
    _ = ∫⁻ ξ,∫⁻ x,L (x,ξ) ∂sampledGridLaw P time M.Zp ∂T := lintegral_prod_symm' _ hL
    _ ≤ ∫⁻ _ξ,∫⁻ ω,pathScore M.Zp φ l r ω ∂P ∂T := by
      apply lintegral_mono; intro ξ
      unfold sampledGridLaw
      change (∫⁻ x,L (x,ξ) ∂P.map (sampleGrid time M.Zp)) ≤ _
      rw [lintegral_map (f := fun x => L (x,ξ)) (hL.comp (measurable_id.prodMk measurable_const)) (measurable_sampleGrid time M.Zp M.measurable_Zp_at)]
      exact sum_recordedRowScore_le_panel_fixedTape D pad hD M hφ time ht hl hu ξ n
    _ = ∫⁻ ω,pathScore M.Zp φ l r ω ∂P := by simp
    _ = ∫⁻ u in Ioc l r,∫⁻ ω,φ (u,M.Zp u ω) ∂P := lintegral_lintegral_swap hR.aemeasurable
    _ = _ := by
      apply lintegral_congr; intro u
      exact (lintegral_map (hφ.comp (measurable_const.prodMk measurable_id)) (M.measurable_Zp_at u)).symm

end SqrtDiffusion.NovemberGridPadding.SinglePath
