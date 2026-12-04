import OMAStatements.S_mo_337847

/-!
A counterexample to the Banach-measure density statement.

Construct a finitely additive extension by compactness, impose translation and rotation
invariance by orbit averaging, and use reflection to obtain full isometry invariance.
A set exchanged with its complement by arbitrarily small translations has density
one half at every point for the resulting measure.

The use of small translations is motivated by John Griesmer's answer at
https://mathoverflow.net/a/337870.
-/

open Set MeasureTheory
open scoped ENNReal

namespace BanachCounterexample

abbrev Charge (X : Type*) := Set X → ℝ≥0∞

def Additive {X : Type*} (c : Charge X) : Prop :=
  c ∅ = 0 ∧ ∀ s t, Disjoint s t → c (s ∪ t) = c s + c t

def Extends {X : Type*} [MeasurableSpace X] (m : Measure X) (c : Charge X) : Prop :=
  Additive c ∧ ∀ s, NullMeasurableSet s m → c s = m s

theorem Additive.mono {X : Type*} {c : Charge X} (h : Additive c) : Monotone c := by
  intro s t hst
  have hcover : s ∪ (t \ s) = t := by
    rw [union_sdiff_self, union_eq_self_of_subset_left hst]
  calc
    c s ≤ c s + c (t \ s) := le_self_add
    _ = c (s ∪ (t \ s)) := (h.2 _ _ disjoint_sdiff_right).symm
    _ = c t := congrArg c hcover

theorem isClosed_additive {X : Type*} : IsClosed {c : Charge X | Additive c} := by
  have he : IsClosed {c : Charge X | c ∅ = 0} :=
    isClosed_eq (continuous_apply _) continuous_const
  have ha : IsClosed {c : Charge X | ∀ s t, Disjoint s t → c (s ∪ t) = c s + c t} := by
    simp only [← Set.iInter_ofPred]
    exact isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply _) ((continuous_apply s).add (continuous_apply t))
  exact he.inter ha

theorem isClosed_extends {X : Type*} [MeasurableSpace X] (m : Measure X) :
    IsClosed {c : Charge X | Extends m c} := by
  have h : IsClosed {c : Charge X | ∀ s, NullMeasurableSet s m → c s = m s} := by
    simp only [← Set.iInter_ofPred]
    exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply _) continuous_const
  exact isClosed_additive.inter h

-- A finite list of tests can be matched by moving every point to a representative of its atom.
private theorem finite_agreement {X : Type*} [MeasurableSpace X] [Nonempty X] (m : Measure X)
    (tests : Finset {s : Set X // NullMeasurableSet s m}) :
    ∃ c : Charge X, Additive c ∧ ∀ s ∈ tests, c s.val = m s.val := by
  classical
  let signature (x : X) : (↥tests → Bool) := fun s ↦ decide (x ∈ s.val.val)
  let rep (pattern : ↥tests → Bool) : X :=
    if h : ∃ x : X, signature x = pattern then h.choose else Classical.choice ‹Nonempty X›
  let g : X → X := fun x ↦ rep (signature x)
  have hsignature (x : X) : signature (g x) = signature x := by
    change signature (rep (signature x)) = signature x
    unfold rep
    rw [dif_pos (show ∃ y : X, signature y = signature x from ⟨x, rfl⟩)]
    exact Exists.choose_spec (show ∃ y : X, signature y = signature x from ⟨x, rfl⟩)
  have hfiber (b : ↥tests → Bool) : NullMeasurableSet (signature ⁻¹' {b}) m := by
    have heq : signature ⁻¹' {b} = ⋂ s : ↥tests, if b s then s.val.val else s.val.valᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, funext_iff]
      refine forall_congr' fun s ↦ ?_
      cases b s <;> simp [signature]
    rw [heq]
    exact NullMeasurableSet.iInter fun s ↦ by
      split_ifs
      · exact s.val.property
      · exact s.val.property.compl
  have hpre (s : Set X) : NullMeasurableSet (g ⁻¹' s) m := by
    have heq : g ⁻¹' s = ⋃ b : {b : ↥tests → Bool // rep b ∈ s}, signature ⁻¹' {b.val} := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_singleton_iff, Subtype.exists, exists_prop]
      change rep (signature x) ∈ s ↔ ∃ b, rep b ∈ s ∧ signature x = b
      constructor
      · intro hx
        exact ⟨_, hx, rfl⟩
      · rintro ⟨_, hb, rfl⟩
        exact hb
    rw [heq]
    exact NullMeasurableSet.iUnion fun b ↦ hfiber b.val
  refine ⟨fun s ↦ m (g ⁻¹' s), ⟨by simp, ?_⟩, ?_⟩
  · intro s t hst
    change m (g ⁻¹' (s ∪ t)) = m (g ⁻¹' s) + m (g ⁻¹' t)
    rw [preimage_union, measure_union₀ (hpre t) (hst.preimage g).aedisjoint]
  · intro s hs
    have heq : g ⁻¹' s.val = s.val := by
      ext x
      have hh := congrFun (hsignature x) ⟨s, hs⟩
      simpa [signature] using hh
    exact congrArg m heq

theorem exists_extension {X : Type*} [MeasurableSpace X] [Nonempty X] (m : Measure X) :
    ∃ c : Charge X, Extends m c := by
  classical
  let agree (s : {s : Set X // NullMeasurableSet s m}) : Set (Charge X) :=
    {c | c s.val = m s.val}
  have H := isClosed_additive.isCompact.inter_iInter_nonempty agree
    (fun _ ↦ isClosed_eq (continuous_apply _) continuous_const) ?_
  · obtain ⟨c, hc, h⟩ := H
    exact ⟨c, hc, fun s hs ↦ Set.mem_iInter.mp h ⟨s, hs⟩⟩
  · intro tests
    obtain ⟨c, hc, htests⟩ := finite_agreement m tests
    exact ⟨c, hc, Set.mem_iInter.mpr fun s ↦ Set.mem_iInter.mpr (htests s)⟩

end BanachCounterexample

open Set MeasureTheory Filter Bornology
open scoped ENNReal BigOperators Topology

namespace BanachCounterexample

def pull {X : Type*} (g : X → X) (c : Charge X) : Charge X :=
  fun s ↦ c (g ⁻¹' s)

theorem pull_extends {X : Type*} [MeasurableSpace X] {m : Measure X} {g : X → X}
    (hg : MeasurePreserving g m m) {c : Charge X} (hc : Extends m c) : Extends m (pull g c) := by
  refine ⟨⟨by simpa [pull] using hc.1.1, ?_⟩, ?_⟩
  · intro s t hst
    simpa only [pull, preimage_union] using hc.1.2 _ _ (hst.preimage g)
  · intro s hs
    exact (hc.2 _ (hs.preimage hg.quasiMeasurePreserving)).trans (hg.measure_preimage hs)

def Fixed {X : Type*} [Bornology X] (g : X → X) (c : Charge X) : Prop :=
  ∀ s, IsBounded s → c (g ⁻¹' s) = c s

theorem pull_fixed {X : Type*} [Bornology X] {f f' g : X → X} {c : Charge X}
    (hc : Fixed f' c) (hb : ∀ s, IsBounded s → IsBounded (g ⁻¹' s))
    (h : Function.Semiconj g f' f) : Fixed f (pull g c) := by
  intro s hs
  have heq : g ⁻¹' (f ⁻¹' s) = f' ⁻¹' (g ⁻¹' s) := by
    ext x
    change f (g x) ∈ s ↔ g (f' x) ∈ s
    rw [h x]
  simpa only [pull, heq] using hc _ (hb s hs)

def extensionClass {X : Type*} [MeasurableSpace X] [Bornology X]
    (m : Measure X) (H : Set (X → X)) : Set (Charge X) :=
  {c | Extends m c ∧ ∀ g ∈ H, Fixed g c}

theorem isClosed_fixed {X : Type*} [Bornology X] (g : X → X) :
    IsClosed {c : Charge X | Fixed g c} := by
  unfold Fixed
  simp only [← Set.iInter_ofPred]
  exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply _) (continuous_apply _)

theorem isClosed_extensionClass {X : Type*} [MeasurableSpace X] [Bornology X]
    (m : Measure X) (H : Set (X → X)) : IsClosed (extensionClass m H) := by
  have h : IsClosed {c : Charge X | ∀ g ∈ H, Fixed g c} := by
    simp only [← Set.iInter_ofPred]
    exact isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦ isClosed_fixed g
  exact (isClosed_extends m).inter h

noncomputable def weight (n : ℕ) : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹

noncomputable def average {X : Type*} (cs : ℕ → Charge X) (n : ℕ) : Charge X :=
  fun s ↦ weight n * ∑ i ∈ Finset.range (n + 1), cs i s

theorem average_mem {X : Type*} [MeasurableSpace X] [Bornology X] {m : Measure X}
    {H : Set (X → X)} {cs : ℕ → Charge X} (hc : ∀ i, cs i ∈ extensionClass m H) (n : ℕ) :
    average cs n ∈ extensionClass m H := by
  have hb (i : ℕ) : Extends m (cs i) ∧ ∀ g ∈ H, Fixed g (cs i) := hc i
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp [average, fun i ↦ (hb i).1.1.1]
  · intro s t hst
    simp [average, fun i ↦ (hb i).1.1.2 s t hst, Finset.sum_add_distrib, mul_add]
  · intro s hs
    have hw : weight n * ((n + 1 : ℕ) : ℝ≥0∞) = 1 := by
      exact ENNReal.inv_mul_cancel (by simp) (by simp)
    simp only [average, fun i ↦ (hb i).1.2 s hs, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← mul_assoc, hw, one_mul]
  · intro g hg s hs
    simp [average, fun i ↦ (hb i).2 g hg s hs]

-- Cesàro averages of a single orbit have an invariant cluster point.
private theorem exists_fixed_in_class {X : Type*} [MeasurableSpace X] [Bornology X]
    {m : Measure X} {H : Set (X → X)} {g : X → X}
    (localBound : ∀ s, IsBounded s → ∃ b, s ⊆ b ∧ NullMeasurableSet b m ∧ m b ≠ ⊤)
    (hne : (extensionClass m H).Nonempty)
    (hmap : MapsTo (pull g) (extensionClass m H) (extensionClass m H)) :
    ∃ c ∈ extensionClass m H, Fixed g c := by
  obtain ⟨c₀, hc₀⟩ := hne
  let orbit : ℕ → Charge X := fun i ↦ (pull g)^[i] c₀
  have horbit (i : ℕ) : orbit i ∈ extensionClass m H := hmap.iterate i hc₀
  let av := average orbit
  have hav (i : ℕ) : av i ∈ extensionClass m H := average_mem horbit i
  let ultr : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨c, -, hc⟩ := isCompact_univ.ultrafilter_le_nhds (ultr.map av) (by simp)
  have hlim : Tendsto av (ultr : Filter ℕ) (𝓝 c) := by
    change Filter.map av (ultr : Filter ℕ) ≤ 𝓝 c
    simpa using hc
  refine ⟨c, (isClosed_extensionClass m H).mem_of_tendsto hlim (Eventually.of_forall hav), ?_⟩
  intro s hs
  obtain ⟨b, hsb, hb, hfin⟩ := localBound s hs
  have hbound (i : ℕ) : orbit i s ≤ m b := by
    have h : Extends m (orbit i) := (horbit i).1
    exact (h.1.mono hsb).trans_eq (h.2 b hb)
  let sums (n : ℕ) (t : Set X) := ∑ i ∈ Finset.range (n + 1), orbit i t
  have hsums (n : ℕ) : sums n (g ⁻¹' s) + orbit 0 s = sums n s + orbit (n + 1) s := by
    have hshift (i : ℕ) : orbit i (g ⁻¹' s) = orbit (i + 1) s := by
      simp only [orbit, Function.iterate_succ_apply', pull]
    simp only [sums, hshift]
    exact (Finset.sum_range_succ' (fun i ↦ orbit i s) (n + 1)).symm.trans
      (Finset.sum_range_succ (fun i ↦ orbit i s) (n + 1))
  have hle (n : ℕ) : av n (g ⁻¹' s) ≤ av n s + weight n * m b := by
    have h : sums n (g ⁻¹' s) ≤ sums n s + m b := calc
      _ ≤ sums n (g ⁻¹' s) + orbit 0 s := le_self_add
      _ = sums n s + orbit (n + 1) s := hsums n
      _ ≤ _ := add_le_add le_rfl (hbound (n + 1))
    have hmul : weight n * sums n (g ⁻¹' s) ≤ weight n * (sums n s + m b) := by gcongr
    simpa only [av, average, sums, mul_add] using hmul
  have hge (n : ℕ) : av n s ≤ av n (g ⁻¹' s) + weight n * m b := by
    have h : sums n s ≤ sums n (g ⁻¹' s) + m b := calc
      _ ≤ sums n s + orbit (n + 1) s := le_self_add
      _ = sums n (g ⁻¹' s) + orbit 0 s := (hsums n).symm
      _ ≤ _ := add_le_add le_rfl (hbound 0)
    have hmul : weight n * sums n s ≤ weight n * (sums n (g ⁻¹' s) + m b) := by gcongr
    simpa only [av, average, sums, mul_add] using hmul
  have hweight : Tendsto weight (ultr : Filter ℕ) (𝓝 0) :=
    (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).mono_left (Ultrafilter.of_le _)
  have herr : Tendsto (fun n ↦ weight n * m b) (ultr : Filter ℕ) (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hweight (Or.inr hfin)
  have hleft : Tendsto (fun n ↦ av n (g ⁻¹' s)) (ultr : Filter ℕ) (𝓝 (c (g ⁻¹' s))) :=
    (continuous_apply _).continuousAt.tendsto.comp hlim
  have hright : Tendsto (fun n ↦ av n s) (ultr : Filter ℕ) (𝓝 (c s)) :=
    (continuous_apply _).continuousAt.tendsto.comp hlim
  apply le_antisymm
  · simpa only [add_zero] using le_of_tendsto_of_tendsto hleft (hright.add herr) (Eventually.of_forall hle)
  · simpa only [add_zero] using le_of_tendsto_of_tendsto hright (hleft.add herr) (Eventually.of_forall hge)

-- Commuting transformations can be imposed one at a time on any finite subfamily.
theorem exists_common_fixed {X : Type*} [MeasurableSpace X] [Bornology X] {ι : Type*}
    {m : Measure X} {H : Set (X → X)} (g : ι → X → X)
    (localBound : ∀ s, IsBounded s → ∃ b, s ⊆ b ∧ NullMeasurableSet b m ∧ m b ≠ ⊤)
    (hne : (extensionClass m H).Nonempty)
    (hg : ∀ i, MeasurePreserving (g i) m m)
    (hb : ∀ i s, IsBounded s → IsBounded (g i ⁻¹' s))
    (hH : ∀ i f, f ∈ H → ∃ f' ∈ H, Function.Semiconj (g i) f' f)
    (hcomm : ∀ i j, Function.Commute (g i) (g j)) :
    ∃ c ∈ extensionClass m H, ∀ i, Fixed (g i) c := by
  classical
  have hfinite (s : Finset ι) : (extensionClass m (H ∪ g '' (s : Set ι))).Nonempty := by
    induction s using Finset.induction_on with
    | empty => simpa using hne
    | insert i s _ ih =>
      have hmap : MapsTo (pull (g i)) (extensionClass m (H ∪ g '' (s : Set ι)))
          (extensionClass m (H ∪ g '' (s : Set ι))) := by
        intro c hc
        refine ⟨pull_extends (hg i) hc.1, ?_⟩
        intro f hf
        rcases hf with hbase | ⟨j, hj, rfl⟩
        · obtain ⟨f', hf', h⟩ := hH i f hbase
          exact pull_fixed (hc.2 f' (Or.inl hf')) (hb i) h
        · exact pull_fixed (hc.2 (g j) (Or.inr ⟨j, hj, rfl⟩)) (hb i) (hcomm i j)
      obtain ⟨c, hc, hfix⟩ := exists_fixed_in_class localBound ih hmap
      refine ⟨c, hc.1, ?_⟩
      intro f hf
      rcases hf with hbase | ⟨j, hj, rfl⟩
      · exact hc.2 f (Or.inl hbase)
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hfix
        · exact hc.2 (g j) (Or.inr ⟨j, hj, rfl⟩)
  have Hcompact := (isClosed_extensionClass m H).isCompact.inter_iInter_nonempty
    (fun i ↦ {c : Charge X | Fixed (g i) c}) (fun i ↦ isClosed_fixed (g i)) ?_
  · obtain ⟨c, hc, h⟩ := Hcompact
    exact ⟨c, hc, fun i ↦ Set.mem_iInter.mp h i⟩
  · intro s
    obtain ⟨c, hc⟩ := hfinite s
    refine ⟨c, ⟨hc.1, fun f hf ↦ hc.2 f (Or.inl hf)⟩, ?_⟩
    exact Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun hi ↦ hc.2 _ (Or.inr ⟨i, hi, rfl⟩)

end BanachCounterexample

open Set MeasureTheory Metric Bornology
open scoped ENNReal

namespace BanachCounterexample

noncomputable def regularize {X : Type*} [PseudoMetricSpace X] (x : X) (c : Charge X) : Charge X :=
  fun s ↦ ⨆ n : ℕ, c (s ∩ ball x (n : ℝ))

private theorem monotone_ball_cuts {X : Type*} [PseudoMetricSpace X] (x : X) (s : Set X) :
    Monotone (fun n : ℕ ↦ s ∩ ball x (n : ℝ)) := by
  intro i j hij
  exact inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.mpr hij))

theorem regularize_extends {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {m : Measure X} {c : Charge X} (x : X) (hc : Extends m c) :
    Extends m (regularize x c) := by
  refine ⟨⟨by simp [regularize, hc.1.1], ?_⟩, ?_⟩
  · intro s t hst
    have hadd (n : ℕ) : c ((s ∪ t) ∩ ball x (n : ℝ)) =
        c (s ∩ ball x (n : ℝ)) + c (t ∩ ball x (n : ℝ)) := by
      rw [union_inter_distrib_right]
      exact hc.1.2 _ _ (hst.mono inter_subset_left inter_subset_left)
    simp only [regularize, hadd]
    exact (ENNReal.iSup_add_iSup_of_monotone
      (f := fun n : ℕ ↦ c (s ∩ ball x (n : ℝ))) (g := fun n : ℕ ↦ c (t ∩ ball x (n : ℝ)))
      (hc.1.mono.comp (monotone_ball_cuts x s)) (hc.1.mono.comp (monotone_ball_cuts x t))).symm
  · intro s hs
    have heq (n : ℕ) : c (s ∩ ball x (n : ℝ)) = m (s ∩ ball x (n : ℝ)) :=
      hc.2 _ (hs.inter measurableSet_ball.nullMeasurableSet)
    calc
      regularize x c s = ⨆ n : ℕ, m (s ∩ ball x (n : ℝ)) := by simp only [regularize, heq]
      _ = m (⋃ n : ℕ, s ∩ ball x (n : ℝ)) := ((monotone_ball_cuts x s).measure_iUnion (μ := m)).symm
      _ = m s := by rw [← inter_iUnion, iUnion_ball_nat, inter_univ]

theorem le_regularize {X : Type*} [PseudoMetricSpace X] {c : Charge X} (x : X)
    (hc : Additive c) {s t : Set X} (hsub : s ⊆ t) (hbdd : IsBounded s) :
    c s ≤ regularize x c t := by
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_ball x).mp hbdd
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hcut : s ⊆ t ∩ ball x (n : ℝ) := subset_inter hsub (hr.trans (ball_subset_ball hn.le))
  exact (hc.mono hcut).trans (le_iSup (fun n : ℕ ↦ c (t ∩ ball x (n : ℝ))) n)

theorem regularize_preimage {X : Type*} [PseudoMetricSpace X] {c : Charge X} (x : X)
    (hc : Additive c) (g : X ≃ᵢ X) (hfix : ∀ s, IsBounded s → c (g ⁻¹' s) = c s)
    (s : Set X) : regularize x c (g ⁻¹' s) = regularize x c s := by
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    let t := g ⁻¹' s ∩ ball x (n : ℝ)
    have ht : IsBounded t := isBounded_ball.subset inter_subset_right
    have himg := g.isometry.lipschitz.isBounded_image ht
    have hsub : g '' t ⊆ s := image_subset_iff.mpr inter_subset_left
    have h := hfix (g '' t) himg
    rw [preimage_image_eq _ g.injective] at h
    exact h.le.trans (le_regularize x hc hsub himg)
  · refine iSup_le fun n ↦ ?_
    let t := s ∩ ball x (n : ℝ)
    have ht : IsBounded t := isBounded_ball.subset inter_subset_right
    have hpre := g.isometry.antilipschitz.isBounded_preimage ht
    exact (hfix t ht).ge.trans (le_regularize x hc (preimage_mono inter_subset_left) hpre)

end BanachCounterexample

theorem exists_local_half_shift :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, |t| < ε ∧ f t = 1 / 2 := by
  let p := Submodule.span ℚ ({(1 : ℝ)} : Set ℝ)
  have hirr : Real.sqrt 2 ∉ p := by
    change Real.sqrt 2 ∉ Submodule.span ℚ ({(1 : ℝ)} : Set ℝ)
    rw [Submodule.mem_span_singleton]
    rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, by simpa [Rat.smul_def] using hq⟩
  obtain ⟨f, hfSpan, hfTwo⟩ := LinearMap.exists_extend_of_notMem (0 : p →ₗ[ℚ] ℚ) hirr (1 / 2)
  have hOne : (1 : ℝ) ∈ p := Submodule.subset_span (by simp)
  have hfOne : f 1 = 0 := by
    have hx := LinearMap.congr_fun hfSpan (⟨1, hOne⟩ : p)
    simpa using hx
  refine ⟨f, ?_⟩
  intro ε hε
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn
    (show Real.sqrt 2 - ε < Real.sqrt 2 + ε by linarith)
  refine ⟨Real.sqrt 2 - (q : ℝ), ?_, ?_⟩
  · rw [abs_lt]
    constructor <;> linarith
  · have hq : f (q : ℝ) = 0 := by
      have hx := f.map_smul q (1 : ℝ)
      simpa [Rat.smul_def, hfOne] using hx
    rw [map_sub, hfTwo, hq, sub_zero]

private theorem fract_add_half (x : ℚ) :
    Int.fract (x + 1 / 2) < 1 / 2 ↔ 1 / 2 ≤ Int.fract x := by
  have hn := Int.fract_nonneg x
  have hl := Int.fract_lt_one x
  have hshift : Int.fract (x + 1 / 2) = Int.fract (Int.fract x + 1 / 2) := by
    calc
      _ = Int.fract (Int.fract x + 1 / 2 + (⌊x⌋ : ℚ)) := by
        congr 1
        linarith [Int.fract_add_floor x]
      _ = _ := Int.fract_add_intCast _ _
  rw [hshift]
  by_cases h : Int.fract x < 1 / 2
  · rw [Int.fract_eq_self.mpr (by constructor <;> linarith)]
    constructor <;> intro h' <;> linarith
  · have h' := le_of_not_gt h
    rw [← Int.fract_sub_one (Int.fract x + 1 / 2),
      Int.fract_eq_self.mpr (by constructor <;> linarith)]
    constructor <;> intro h'' <;> linarith

theorem exists_small_complement_shifts :
    ∃ A : Set ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ t : ℝ, |t| < ε ∧ ∀ x : ℝ, x + t ∈ A ↔ x ∉ A := by
  obtain ⟨f, hf⟩ := exists_local_half_shift
  refine ⟨{x | Int.fract (f x) < 1 / 2}, ?_⟩
  intro ε hε
  obtain ⟨t, ht, hft⟩ := hf ε hε
  refine ⟨t, ht, ?_⟩
  intro x
  change Int.fract (f (x + t)) < 1 / 2 ↔ ¬ Int.fract (f x) < 1 / 2
  rw [map_add, hft, fract_add_half, not_lt]

open Set MeasureTheory Metric Bornology Complex ComplexConjugate
open scoped ENNReal

namespace BanachCounterexample

private def shift (v : ℂ) (z : ℂ) : ℂ := z + v

private noncomputable def turn (a : Circle) (z : ℂ) : ℂ := rotation a z

private theorem shift_preimage_bounded (v : ℂ) {s : Set ℂ} (hs : IsBounded s) :
    IsBounded (shift v ⁻¹' s) :=
  (IsometryEquiv.vaddConst v).isometry.antilipschitz.isBounded_preimage hs

private theorem turn_preimage_bounded (a : Circle) {s : Set ℂ} (hs : IsBounded s) :
    IsBounded (turn a ⁻¹' s) := (rotation a).isometry.antilipschitz.isBounded_preimage hs

private theorem fixed_comp {X : Type*} [Bornology X] {c : Charge X} {f g : X → X}
    (hf : Fixed f c) (hg : Fixed g c) (hb : ∀ s, IsBounded s → IsBounded (f ⁻¹' s)) :
    Fixed (f ∘ g) c := by
  intro s hs
  change c (g ⁻¹' (f ⁻¹' s)) = c s
  rw [hg _ (hb _ hs), hf _ hs]

-- Translations and rotations are two commuting families. Conjugation normalizes both.
theorem exists_complex_banach_measure : ∃ c : Charge ℂ, Extends volume c ∧
    ∀ (g : ℂ ≃ᵢ ℂ) (s : Set ℂ), c (g '' s) = c s := by
  let m : Measure ℂ := volume
  have localBound : ∀ s : Set ℂ, IsBounded s → ∃ b, s ⊆ b ∧ NullMeasurableSet b m ∧ m b ≠ ⊤ := by
    intro s hs
    obtain ⟨r, hr⟩ := (isBounded_iff_subset_ball (0 : ℂ)).mp hs
    exact ⟨ball 0 r, hr, measurableSet_ball.nullMeasurableSet, measure_ball_ne_top⟩
  obtain ⟨raw, hraw⟩ := exists_extension m
  have initial : (extensionClass m ∅).Nonempty := ⟨raw, hraw, by simp⟩
  obtain ⟨ct, hct, hshift⟩ := exists_common_fixed shift localBound initial
    (fun v ↦ measurePreserving_add_right volume v)
    (fun v _ hs ↦ shift_preimage_bounded v hs)
    (by simp) (fun _ _ z ↦ by simp [shift, add_right_comm])
  have translations : (extensionClass m (range shift)).Nonempty := by
    refine ⟨ct, hct.1, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact hshift v
  obtain ⟨cr, hcr, hturn⟩ := exists_common_fixed turn localBound translations
    (fun a ↦ (rotation a).measurePreserving) (fun a _ hs ↦ turn_preimage_bounded a hs)
    (by
      rintro a _ ⟨v, rfl⟩
      refine ⟨shift ((rotation a).symm v), mem_range_self _, ?_⟩
      intro z
      change rotation a (z + (rotation a).symm v) = rotation a z + v
      rw [map_add, LinearIsometryEquiv.apply_symm_apply])
    (by
      intro a b z
      change (a : ℂ) * ((b : ℂ) * z) = (b : ℂ) * ((a : ℂ) * z)
      exact mul_left_comm _ _ _)
  have motions : (extensionClass m (range shift ∪ range turn)).Nonempty := by
    refine ⟨cr, hcr.1, ?_⟩
    intro f hf
    rcases hf with hbase | ⟨a, rfl⟩
    · exact hcr.2 f hbase
    · exact hturn a
  obtain ⟨cq, hcq, hconj⟩ := exists_common_fixed (fun _ : Unit ↦ fun z : ℂ ↦ conj z)
    localBound motions (fun _ ↦ conjLIE.measurePreserving)
    (fun _ _ hs ↦ conjLIE.isometry.antilipschitz.isBounded_preimage hs)
    (by
      intro _ f hf
      rcases hf with ⟨v, rfl⟩ | ⟨a, rfl⟩
      · refine ⟨shift (conj v), Or.inl (mem_range_self _), ?_⟩
        intro z
        simp [shift]
      · refine ⟨turn a⁻¹, Or.inr (mem_range_self _), ?_⟩
        intro z
        change conj (((a⁻¹ : Circle) : ℂ) * z) = (a : ℂ) * conj z
        rw [Circle.coe_inv_eq_conj, map_mul, conj_conj])
    (fun _ _ _ ↦ rfl)
  have hfixed (g : ℂ ≃ᵢ ℂ) : Fixed (g : ℂ → ℂ) cq := by
    let G := g.toRealAffineIsometryEquiv
    have hsplit : (g : ℂ → ℂ) = shift (g 0) ∘ G.linearIsometryEquiv := by
      funext z
      simpa [G, shift] using G.map_vadd (0 : ℂ) z
    rw [hsplit]
    apply fixed_comp (hcq.2 _ (Or.inl (mem_range_self _))) _ (fun _ hs ↦ shift_preimage_bounded _ hs)
    obtain ⟨a, ha | ha⟩ := linear_isometry_complex G.linearIsometryEquiv
    · rw [ha]
      exact hcq.2 _ (Or.inr (mem_range_self a))
    · rw [ha]
      exact fixed_comp (f := turn a) (g := fun z : ℂ ↦ conj z)
        (hcq.2 _ (Or.inr (mem_range_self a))) (hconj ())
        (fun _ hs ↦ turn_preimage_bounded a hs)
  refine ⟨regularize 0 cq, regularize_extends 0 hcq.1, ?_⟩
  intro g s
  have h := regularize_preimage 0 hcq.1.1 g (hfixed g) (g '' s)
  rwa [preimage_image_eq _ g.injective, eq_comm] at h

end BanachCounterexample

open Set MeasureTheory Metric
open scoped ENNReal

namespace BanachCounterexample

theorem exists_complex_cut : ∃ A : Set ℂ, ∀ ε : ℝ, 0 < ε →
    ∃ v : ℂ, ‖v‖ < ε ∧ ∀ z : ℂ, z + v ∈ A ↔ z ∉ A := by
  obtain ⟨S, hS⟩ := exists_small_complement_shifts
  refine ⟨Complex.re ⁻¹' S, ?_⟩
  intro ε hε
  obtain ⟨t, ht, hshift⟩ := hS ε hε
  refine ⟨(t : ℂ), by simpa using ht, ?_⟩
  intro z
  simpa only [mem_preimage, Complex.add_re, Complex.ofReal_re] using hshift z.re

private theorem split_charge {X : Type*} {c : Charge X} (hc : Additive c) (s A : Set X) :
    c s = c (s ∩ A) + c (s ∩ Aᶜ) := by
  have h : Disjoint (s ∩ A) (s ∩ Aᶜ) :=
    (disjoint_compl_right : Disjoint A Aᶜ).mono inter_subset_right inter_subset_right
  rw [← hc.2 _ _ h, ← inter_union_distrib_left, union_compl_self, inter_univ]

-- Translate the smaller ball's complement piece into the larger ball's A piece.
private theorem smaller_ball_mass_le_twice {c : Charge ℂ} (hc : Extends volume c)
    (htr : ∀ (v : ℂ) (s : Set ℂ), c ((fun z ↦ z + v) '' s) = c s)
    {A : Set ℂ} (hA : ∀ ε : ℝ, 0 < ε → ∃ v : ℂ, ‖v‖ < ε ∧ ∀ z, z + v ∈ A ↔ z ∉ A)
    (x : ℂ) {r' r : ℝ} (hr : r' < r) :
    (volume : Measure ℂ) (ball x r') ≤ c (ball x r ∩ A) + c (ball x r ∩ A) := by
  obtain ⟨v, hv, hshift⟩ := hA (r - r') (sub_pos.mpr hr)
  have hsubset : (fun z ↦ z + v) '' (ball x r' ∩ Aᶜ) ⊆ ball x r ∩ A := by
    rintro _ ⟨z, ⟨hzBall, hzA⟩, rfl⟩
    refine ⟨?_, (hshift z).mpr hzA⟩
    have htriangle := dist_triangle (z + v) z x
    have hdist : dist (z + v) z = ‖v‖ := by simp [dist_eq_norm]
    rw [hdist] at htriangle
    have hd : dist z x < r' := hzBall
    show dist (z + v) x < r
    linarith
  rw [← hc.2 _ measurableSet_ball.nullMeasurableSet, split_charge hc.1 (ball x r') A]
  exact add_le_add (hc.1.mono (inter_subset_inter_left _ (ball_subset_ball hr.le)))
    ((htr v _).ge.trans (hc.1.mono hsubset))

private theorem ball_mass_le_twice {c : Charge ℂ} (hc : Extends volume c)
    (htr : ∀ (v : ℂ) (s : Set ℂ), c ((fun z ↦ z + v) '' s) = c s)
    {A : Set ℂ} (hA : ∀ ε : ℝ, 0 < ε → ∃ v : ℂ, ‖v‖ < ε ∧ ∀ z, z + v ∈ A ↔ z ∉ A)
    (x : ℂ) (r : ℝ) : c (ball x r) ≤ c (ball x r ∩ A) + c (ball x r ∩ A) := by
  let radii := {q : ℚ // (q : ℝ) < r}
  let balls (q : radii) := ball x (q.val : ℝ)
  have hd : Directed (· ⊆ ·) balls := by
    intro q₁ q₂
    have hmax : max (q₁.val : ℝ) (q₂.val : ℝ) < r := max_lt q₁.property q₂.property
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hmax
    exact ⟨⟨q, hq₂⟩, ball_subset_ball (le_max_left _ _ |>.trans hq₁.le),
      ball_subset_ball (le_max_right _ _ |>.trans hq₁.le)⟩
  have hcover : (⋃ q, balls q) = ball x r := by
    ext z
    simp only [balls, mem_iUnion, mem_ball]
    constructor
    · rintro ⟨q, hz⟩
      exact hz.trans q.property
    · intro hz
      obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hz
      exact ⟨⟨q, hqr⟩, hq⟩
  calc
    c (ball x r) = (volume : Measure ℂ) (ball x r) := hc.2 _ measurableSet_ball.nullMeasurableSet
    _ = ⨆ q, (volume : Measure ℂ) (balls q) :=
      (congrArg (volume : Measure ℂ) hcover.symm).trans (hd.measure_iUnion (μ := volume))
    _ ≤ _ := iSup_le fun q ↦ smaller_ball_mass_le_twice hc htr hA x q.property

theorem complex_half_density {c : Charge ℂ} (hc : Extends volume c)
    (htr : ∀ (v : ℂ) (s : Set ℂ), c ((fun z ↦ z + v) '' s) = c s)
    {A : Set ℂ} (hA : ∀ ε : ℝ, 0 < ε → ∃ v : ℂ, ‖v‖ < ε ∧ ∀ z, z + v ∈ A ↔ z ∉ A)
    (x : ℂ) {r : ℝ} (hr : 0 < r) : c (ball x r ∩ A) / c (ball x r) = 1 / 2 := by
  let B := ball x r
  let a := c (B ∩ A)
  let b := c (B ∩ Aᶜ)
  have hpart : c B = a + b := split_charge hc.1 B A
  have hvol : c B = (volume : Measure ℂ) B := hc.2 _ measurableSet_ball.nullMeasurableSet
  have hfin : c B ≠ ⊤ := by rw [hvol]; exact measure_ball_ne_top
  have hz : c B ≠ 0 := by rw [hvol]; exact (measure_ball_pos volume x hr).ne'
  have hafin : a ≠ ⊤ := ne_top_of_le_ne_top hfin (hc.1.mono inter_subset_left)
  have hbfin : b ≠ ⊤ := ne_top_of_le_ne_top hfin (hc.1.mono inter_subset_left)
  have hAc : ∀ ε : ℝ, 0 < ε → ∃ v : ℂ, ‖v‖ < ε ∧ ∀ z, z + v ∈ Aᶜ ↔ z ∉ Aᶜ := by
    intro ε hε
    obtain ⟨v, hv, hs⟩ := hA ε hε
    exact ⟨v, hv, fun z ↦ by simpa only [mem_compl_iff] using not_congr (hs z)⟩
  have hleA : a + b ≤ a + a := hpart.ge.trans (ball_mass_le_twice hc htr hA x r)
  have hleAc : b + a ≤ b + b := (hpart.trans (add_comm a b)).ge.trans
    (ball_mass_le_twice hc htr hAc x r)
  have heq : a = b := le_antisymm ((ENNReal.add_le_add_iff_left hbfin).mp hleAc)
    ((ENNReal.add_le_add_iff_left hafin).mp hleA)
  have hdouble : c B = 2 * a := by rw [hpart, ← heq, two_mul]
  have hmul : (1 / 2 : ℝ≥0∞) * c B = a := by
    rw [hdouble, ENNReal.div_eq_inv_mul, mul_one, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  change a / c B = 1 / 2
  rw [← hmul, ENNReal.mul_div_cancel_right hz hfin]

end BanachCounterexample

open Set MeasureTheory Filter Metric BanachCounterexample OMA.S_mo_337847
open scoped ENNReal Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337847.main) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e : E ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let ie := e.toIsometryEquiv
  let me : E ≃ᵐ ℂ := ie.toHomeomorph.toMeasurableEquiv
  obtain ⟨c, hc, hinv⟩ := exists_complex_banach_measure
  obtain ⟨C, hC⟩ := exists_complex_cut
  let μ : Charge E := fun s ↦ c (ie '' s)
  let A := ie ⁻¹' C
  have hμ : IsBanachMeasure μ := by
    refine ⟨by simp [μ, hc.1.1], ?_, ?_, ?_⟩
    · intro s t hst
      simp only [μ, image_union]
      exact hc.1.2 _ _ (disjoint_image_of_injective ie.injective hst)
    · intro g s
      let j := (ie.symm.trans g).trans ie
      have heq : j '' (ie '' s) = ie '' (g '' s) := by
        simp [j, image_image]
        rfl
      exact (congrArg c heq).symm.trans (hinv j (ie '' s))
    · intro s hs
      have hp : MeasurePreserving me := e.measurePreserving
      have hp' := MeasurePreserving.symm me hp
      have heq : ie '' s = me.symm ⁻¹' s := by
        change ie '' s = ie.symm ⁻¹' s
        simpa using congrFun ie.symm.image_symm s
      calc
        μ s = c (me.symm ⁻¹' s) := congrArg c heq
        _ = (volume : Measure ℂ) (me.symm ⁻¹' s) := hc.2 _ (hs.preimage hp'.quasiMeasurePreserving)
        _ = volume s := hp'.measure_preimage hs
  have htr (v : ℂ) (s : Set ℂ) : c ((fun z ↦ z + v) '' s) = c s :=
    hinv (IsometryEquiv.vaddConst v) s
  have hratio (x : E) (r : ℝ) (hr : 0 < r) :
      μ (ball x r ∩ A) / μ (ball x r) = 1 / 2 := by
    have hrBall : ie '' ball x r = ball (ie x) r := ie.image_ball x r
    have hrCut : ie '' (ball x r ∩ A) = ball (ie x) r ∩ C := by
      change ie '' (ball x r ∩ ie ⁻¹' C) = _
      rw [image_inter_preimage, hrBall]
    simp only [μ, hrBall, hrCut]
    exact complex_half_density hc htr hC (ie x) hr
  intro ht
  have hbad : {x | ¬ (HasDensity μ A x 0 ∨ HasDensity μ A x 1)} = univ := by
    apply eq_univ_of_forall
    intro x hx
    have hev : (fun r : ℝ ↦ μ (ball x r ∩ A) / μ (ball x r)) =ᶠ[𝓝[Set.Ioi 0] 0]
        (fun _ : ℝ ↦ (1 / 2 : ℝ≥0∞)) := by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with r hr
      exact hratio x r hr
    have hhalf : HasDensity μ A x (1 / 2) := tendsto_const_nhds.congr' hev.symm
    rcases hx with hzero | hone
    · have h := tendsto_nhds_unique hhalf hzero
      norm_num at h
    · have h := tendsto_nhds_unique hhalf hone
      norm_num at h
  have hz := ht μ hμ A
  rw [hbad, hμ.2.2.2 _ MeasurableSet.univ.nullMeasurableSet] at hz
  have hpos : 0 < (volume : Measure E) univ :=
    (measure_ball_pos volume (0 : E) zero_lt_one).trans_le (measure_mono (subset_univ _))
  exact hpos.ne' hz
