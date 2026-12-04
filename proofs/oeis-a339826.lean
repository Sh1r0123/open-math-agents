import OMAStatements.S_oeis_a339826

-- Credit: @Sh1r0123
-- Code the two bisections by the same irrational rotation. Finite intersections
-- of right neighborhoods give repeated blocks. A separating arc rules out
-- each fixed shift, and hence any finite set of first-occurrence positions.
open OMA.S_oeis_a339826 Set Filter
open scoped goldenRatio Topology

private noncomputable def phase (j : ℕ) : ℝ := ((j : ℝ) + 1) * φ
private noncomputable def code (x : ℝ) : ℤ := 2 - ⌊x + φ⌋ + ⌊x⌋

private lemma word_code (j : ℕ) : word j = code (phase j) := by
  unfold word code phase
  ring_nf

private lemma periodic_code (x : ℝ) (z : ℤ) : code (x + z) = code x := by
  simp only [code, show x + (z : ℝ) + φ = (x + φ) + z by ring, Int.floor_add_intCast]
  ring

-- Every open interval contains a lift of a forward orbit point.
private lemma hit (b l u : ℝ) (h : l < u) :
    ∃ k : ℕ, ∃ z : ℤ, b + (k : ℝ) * (2 * φ) - z ∈ Ioo l u := by
  let q : ℝ → AddCircle (1 : ℝ) := fun x => x
  have hi : Irrational (2 * φ) := by
    simpa using Real.goldenRatio_irrational.natCast_mul (m := 2) (by decide)
  have hz : DenseRange fun n : ℤ => n • q (2 * φ) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hi)
  have hn := denseRange_zsmul_iff_nsmul.mp hz
  have ho : IsOpen (q '' Ioo (l - b) (u - b)) :=
    QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)) _ isOpen_Ioo
  obtain ⟨k, x, hx, he⟩ := hn.exists_mem_open ho ((nonempty_Ioo.mpr (sub_lt_sub_right h b)).image q)
  have hm : q ((k : ℝ) * (2 * φ)) = k • q (2 * φ) := by
    simpa only [nsmul_eq_mul] using (AddCircle.coe_nsmul (1 : ℝ) (n := k) (x := 2 * φ))
  have hzero : (↑((k : ℝ) * (2 * φ) - x) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (hm.trans he.symm)
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
  simp only [zsmul_eq_mul, mul_one] at hz
  exact ⟨k, z, by linarith [hx.1], by linarith [hx.2]⟩

private lemma stable (x : ℝ) : ∀ᶠ d in 𝓝[>] (0 : ℝ), code (x + d) = code x := by
  have floor_right (y : ℝ) : ∀ᶠ d in 𝓝[>] (0 : ℝ), ⌊y + d⌋ = ⌊y⌋ := by
    have h : 0 < (⌊y⌋ : ℝ) + 1 - y := by linarith [Int.lt_floor_add_one y]
    filter_upwards [Ioo_mem_nhdsGT h] with d hd
    exact Int.floor_eq_iff.mpr ⟨by linarith [Int.floor_le y, hd.1], by linarith [hd.2]⟩
  filter_upwards [floor_right x, floor_right (x + φ)] with d h h'
  simp only [code, show x + d + φ = x + φ + d by ring, h, h']

-- One positive displacement can preserve all letters of a finite block at once.
private lemma recur (u v n : ℕ) : ∃ k : ℕ, BlockEq u (v + 2 * k) n := by
  have hs := eventually_all.mpr (fun i : Fin n => stable (phase (u + 2 * i.val)))
  obtain ⟨ε, he, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  let b := ((v : ℝ) - u) * φ
  obtain ⟨k, z, hd⟩ := hit b 0 ε he
  let d := b + (k : ℝ) * (2 * φ) - (z : ℝ)
  refine ⟨k, fun i hi => ?_⟩
  have hp : phase (v + 2 * k + 2 * i) = phase (u + 2 * i) + d + (z : ℝ) := by
    dsimp [phase, d, b]
    push_cast
    ring
  rw [word_code, word_code, hp, periodic_code, hall hd ⟨i, hi⟩]

private lemma code_unit {x : ℝ} (h : x ∈ Ico 0 1) :
    code x = if x < 2 - φ then 1 else 0 := by
  have h₀ := Int.floor_eq_zero_iff.mpr h
  by_cases hc : x < 2 - φ
  · have hf : ⌊x + φ⌋ = 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith [h.1, Real.one_lt_goldenRatio]
    simp [code, h₀, hf, hc]
  · have hf : ⌊x + φ⌋ = 2 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith [h.2, Real.goldenRatio_lt_two]
    simp [code, h₀, hf, hc]

private lemma mismatch (j : ℕ) (hj : 0 < j) :
    ∃ i : ℕ, word (2 * i) ≠ word (j + 2 * i) := by
  let d := Int.fract ((j : ℝ) * φ)
  have hd : 0 < d := Int.fract_pos.mpr
    ((Real.goldenRatio_irrational.natCast_mul hj.ne').ne_int _)
  have hd' : d < 1 := Int.fract_lt_one _
  let t := 2 - φ
  have ht : 0 < t := sub_pos.mpr Real.goldenRatio_lt_two
  have ht' : t < 1 := by
    dsimp [t]
    linarith [Real.one_lt_goldenRatio]
  have he : max 0 (t - d) < min t (1 - d) :=
    max_lt_iff.mpr ⟨lt_min ht (by linarith), lt_min (by linarith) (by linarith)⟩
  obtain ⟨i, z, h, h'⟩ := hit φ _ _ he
  let x := φ + (i : ℝ) * (2 * φ) - (z : ℝ)
  have hx : 0 < x := lt_of_le_of_lt (le_max_left ..) h
  have hx' : x < t := lt_of_lt_of_le h' (min_le_left ..)
  have h₁ : t - d < x := lt_of_le_of_lt (le_max_right ..) h
  have h₂ : x < 1 - d := lt_of_lt_of_le h' (min_le_right ..)
  have left : phase (2 * i) = x + (z : ℝ) := by
    dsimp [phase, x]
    push_cast
    ring
  have right : phase (j + 2 * i) = (x + d) + ((z+⌊(j : ℝ) * φ⌋ : ℤ) : ℝ) := by
    dsimp only [phase, x, d, Int.fract]
    push_cast
    ring
  refine ⟨i, ?_⟩
  rw [word_code, word_code, left, right, periodic_code, periodic_code,
    code_unit ⟨hx.le, hx'.trans ht'⟩, code_unit (x := x + d) ⟨by linarith, by linarith⟩,
    if_pos hx', if_neg (show ¬ x + d < t by linarith)]
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a339826.main := by
  have prefix_match (n : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ BlockEq 0 (2 * k - 1) n := by
    obtain ⟨j, h⟩ := recur 0 1 n
    exact ⟨j + 1, by omega, by rwa [show 2 * (j + 1) - 1 = 1 + 2 * j by omega]⟩
  refine ⟨fun n _ => prefix_match n, ?_, ?_⟩
  · intro hfin
    have first (n : ℕ) : 1 ≤ a n ∧ BlockEq 0 (2 * a n - 1) n :=
      Nat.sInf_mem (prefix_match n)
    have skip (k : ℕ) (hk : k ∈ range (fun n => a (n + 1))) :
        ∀ᶠ n : ℕ in atTop, a (n + 1) ≠ k := by
      obtain ⟨m, rfl⟩ := hk
      have hk := (first (m + 1)).1
      obtain ⟨i, hi⟩ := mismatch (2 * a (m + 1) - 1) (by omega)
      filter_upwards [eventually_ge_atTop i] with n hn eq
      have h := (first (n + 1)).2 i (by omega)
      rw [eq] at h
      exact hi (by simpa using h)
    obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).mpr skip).exists
    exact hn _ ⟨n, rfl⟩ rfl
  · intro s n K
    obtain ⟨j, h⟩ := recur (2 * s + 1) (2 * (K + 1)) n
    exact ⟨K + 1 + j, by omega, by rwa [show 2 * (K + 1 + j) = 2 * (K + 1) + 2 * j by omega]⟩
