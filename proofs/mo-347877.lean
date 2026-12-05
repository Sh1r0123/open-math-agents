import OMAStatements.S_mo_347877

open Matrix OMA.S_mo_347877
open scoped Kronecker

private def baseHadamard : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 1, 1, 1; 1, -1, 1, 1; 1, 1, -1, 1; 1, 1, 1, -1]

private theorem sum_four (f : Fin 4 → ℝ) : (∑ j, f j) = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ]
  abel

private theorem baseHadamard_ok : baseHadamard.IsHadamard := by
  have symmetric : baseHadamardᵀ = baseHadamard := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have square : baseHadamard * baseHadamard = (4 : ℝ) • 1 := by
    ext i j
    rw [Matrix.mul_apply, sum_four]
    fin_cases i <;> fin_cases j <;>
      norm_num [baseHadamard, Matrix.one_apply, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      norm_num [baseHadamard, Unitary.mem_iff, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
  all_goals simpa [Matrix.conjTranspose_eq_transpose_of_trivial, symmetric] using square

private theorem regularHadamard (k : ℕ) :
    ∃ H : Matrix (Fin (4 ^ k)) (Fin (4 ^ k)) ℝ,
      H.IsHadamard ∧ ∀ i, ∑ j, H i j = (2 : ℝ) ^ k := by
  induction k with
  | zero =>
    change ∃ H : Matrix (Fin 1) (Fin 1) ℝ, H.IsHadamard ∧
      ∀ i, ∑ j, H i j = (2 : ℝ) ^ 0
    refine ⟨1, ⟨?_, by simp, by simp⟩, ?_⟩
    · intro i j
      rw [Subsingleton.elim j i]
      simp
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp
  | succ k ih =>
    obtain ⟨H, hH, hrow⟩ := ih
    let e : (Fin (4 ^ k) × Fin 4) ≃ Fin (4 ^ (k + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ 4 k).symm)
    refine ⟨Matrix.reindex e e (H ⊗ₖ baseHadamard),
      (hH.kronecker baseHadamard_ok).reindex e e, ?_⟩
    have baseSum (i : Fin 4) : ∑ j, baseHadamard i j = 2 := by
      rw [sum_four]
      fin_cases i <;>
        norm_num [baseHadamard, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
    intro i
    change (∑ j, H (e.symm i).1 (e.symm j).1 * baseHadamard (e.symm i).2 (e.symm j).2) = _
    calc
      _ = ∑ j : Fin (4 ^ k) × Fin 4, H (e.symm i).1 j.1 * baseHadamard (e.symm i).2 j.2 :=
        e.symm.sum_comp fun j ↦ H (e.symm i).1 j.1 * baseHadamard (e.symm i).2 j.2
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, baseSum, ← Finset.sum_mul, hrow, pow_succ]

private theorem sum_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ) : (∑ i, if i ∈ S then f i else 0) = ∑ i ∈ S, f i := by
  rw [← Finset.sum_filter, Finset.filter_univ_mem]

-- Disjointness gives card(S) * card(T) ≤ m². The Gram identity contributes a factor m.
private theorem cut_bound {m : ℕ} {z : ℝ} (hz : 0 ≤ z) (hm : (m : ℝ) = z ^ 2)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (hA : Aᵀ * A = (m : ℝ) • 1) (S T : Finset (Fin (2 * m))) (hST : Disjoint S T) :
    |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ (m : ℝ) * z := by
  let v (U : Finset (Fin (2 * m))) (i : Fin (2 * m)) : ℝ := if i ∈ U then 1 else 0
  have hv (U : Finset (Fin (2 * m))) : ∑ i, v U i ^ 2 = U.card := by
    simp only [v, apply_ite (fun x : ℝ ↦ x ^ 2), one_pow, zero_pow (by decide : 2 ≠ 0)]
    rw [sum_indicator]
    simp
  have hcut : (∑ i, v S i * (A *ᵥ v T) i) = ∑ i ∈ S, ∑ j ∈ T, A i j := by
    simp only [Matrix.mulVec, dotProduct, v, mul_ite, ite_mul, mul_one, one_mul,
      mul_zero, zero_mul, sum_indicator]
  have hnorm : ∑ i, (A *ᵥ v T) i ^ 2 = (m : ℝ) * T.card := by
    calc
      _ = (A *ᵥ v T) ⬝ᵥ (A *ᵥ v T) := by simp [pow_two, dotProduct]
      _ = v T ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ v T)) := (Matrix.dotProduct_transpose_mulVec A _ _).symm
      _ = _ := by
        rw [Matrix.mulVec_mulVec, hA, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
          smul_eq_mul, ← hv T]
        simp [dotProduct, pow_two]
  have hcard : (S.card : ℝ) + T.card ≤ 2 * (m : ℝ) := by
    have h := Finset.card_le_card (Finset.subset_univ (S ∪ T))
    rw [Finset.card_union_of_disjoint hST, Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hp : (S.card : ℝ) * T.card ≤ (m : ℝ) ^ 2 := by
    have hsq : ((S.card : ℝ) + T.card) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := by gcongr
    nlinarith [sq_nonneg ((S.card : ℝ) - T.card)]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v S) (A *ᵥ v T)
  rw [hcut, hnorm, hv] at hc
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (S.card : ℝ) * ((m : ℝ) * T.card) := hc
    _ = (m : ℝ) * (S.card * T.card) := by ring
    _ ≤ (m : ℝ) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [hm]; ring

-- The block construction also appears in PR #185827. Its constant row sums give
-- a maximizing cut, and the disjoint-cut bound makes its value exact.
set_option maxHeartbeats 1200000 in
private theorem exact_normalized_example (k : ℕ) :
    ∃ M : Matrix (Fin (2 * 4 ^ k)) (Fin (2 * 4 ^ k)) ℝ,
      InK M ∧ cutNorm M = 1 ∧ (∑ i, ∑ j, |M i j|) = 2 * (2 : ℝ) ^ k := by
  let m := 4 ^ k
  let z : ℝ := 2 ^ k
  have hm : (m : ℝ) = z ^ 2 := by
    dsimp [m, z]
    rw [Nat.cast_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have hz : 0 < z := by dsimp [z]; positivity
  obtain ⟨H, hH, hrow⟩ := regularHadamard k
  have hAbs (i j : Fin m) : |H i j| = 1 := by
    rcases (Unitary.mem_iff_eq_one_or_eq_neg_one (a := H i j)).mp (hH.apply_mem i j) with h | h
    <;> simp [h]
  have hleft : H * Hᵀ = (m : ℝ) • 1 := by
    simpa [m, Matrix.conjTranspose_eq_transpose_of_trivial] using hH.mul_conjTranspose
  have hright : Hᵀ * H = (m : ℝ) • 1 := by
    simpa [m, Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul
  let B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Matrix.fromBlocks 0 H (-Hᵀ) 0
  let e : (Fin m ⊕ Fin m) ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (two_mul m).symm)
  let R := Matrix.reindexAlgEquiv ℝ ℝ e
  let A := R B
  have hA (i j : Fin (2 * m)) : A i j = B (e.symm i) (e.symm j) := rfl
  have hdiag (i : Fin (2 * m)) : A i i = 0 := by
    rw [hA]
    cases e.symm i <;> simp [B]
  have htotal : ∑ i, ∑ j, A i j = 0 := by
    have hskew (i j : Fin (2 * m)) : A i j = -A j i := by
      simp only [hA]
      cases e.symm i <;> cases e.symm j <;> simp [B]
    have h := calc
      (∑ i, ∑ j, A i j) = ∑ i, ∑ j, -A j i := by simp only [← hskew]
      _ = -(∑ i, ∑ j, A i j) := by simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm]
    linarith
  have hl1 : ∑ i, ∑ j, |A i j| = 2 * (m : ℝ) ^ 2 := by
    calc
      _ = ∑ i : Fin (2 * m), ∑ j : Fin m ⊕ Fin m, |B (e.symm i) j| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [hA]
        exact e.symm.sum_comp (fun j ↦ |B (e.symm i) j|)
      _ = ∑ i : Fin m ⊕ Fin m, ∑ j, |B i j| := e.symm.sum_comp (fun i ↦ ∑ j, |B i j|)
      _ = _ := by
        simp [B, Fintype.sum_sum_type, hAbs, nsmul_eq_mul]
        ring
  have hgram : Aᵀ * A = (m : ℝ) • 1 := by
    have hB : Bᵀ * B = (m : ℝ) • 1 := by
      simp only [B, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero,
        Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.zero_mul, Matrix.mul_zero,
        add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hleft, hright]
      ext i j
      cases i <;> cases j <;> simp [Matrix.one_apply]
    rw [show Aᵀ = R Bᵀ from Matrix.transpose_reindex e e B]
    change R Bᵀ * R B = _
    rw [← map_mul, hB]
    simp [R]
  let c : ℝ := (m : ℝ) * z
  have hc : 0 < c := by rw [show c = (m : ℝ) * z from rfl, hm]; positivity
  let left : Fin m ↪ Fin (2 * m) := Function.Embedding.inl.trans e.toEmbedding
  let right : Fin m ↪ Fin (2 * m) := Function.Embedding.inr.trans e.toEmbedding
  let L := Finset.univ.map left
  let T := Finset.univ.map right
  have hLT : Disjoint L T := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b, _, h⟩ := Finset.mem_map.mp hj
    change e (Sum.inr b) = e (Sum.inl a) at h
    have hab := e.injective h
    cases hab
  have hmax : (∑ i ∈ L, ∑ j ∈ T, A i j) = c := by
    simp only [L, T, Finset.sum_map, left, right, Function.Embedding.trans_apply,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply, Equiv.toEmbedding_apply,
      hA, Equiv.symm_apply_apply, B, Matrix.fromBlocks_apply₁₂]
    rw [show (∑ i : Fin m, ∑ j : Fin m, H i j) = ∑ _ : Fin m, z from Finset.sum_congr rfl
      (fun i _ ↦ hrow i)]
    simp [c, nsmul_eq_mul]
  let M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := c⁻¹ • A
  have hscale (S U : Finset (Fin (2 * m))) :
      |∑ i ∈ S, ∑ j ∈ U, M i j| = c⁻¹ * |∑ i ∈ S, ∑ j ∈ U, A i j| := by
    simp [M, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, abs_mul, abs_of_pos (inv_pos.mpr hc)]
  refine ⟨M, ⟨fun i ↦ by simp [M, hdiag i], ?_⟩, ?_, ?_⟩
  · calc
      _ = c⁻¹ * (∑ i, ∑ j, A i j) := by
        simp only [M, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rfl
      _ = 0 := by rw [htotal, mul_zero]
  · apply IsGreatest.csSup_eq
    refine ⟨⟨L, T, hLT, by rw [hscale, hmax, abs_of_pos hc, inv_mul_cancel₀ hc.ne']⟩, ?_⟩
    rintro r ⟨S, U, hSU, rfl⟩
    rw [hscale, ← inv_mul_cancel₀ hc.ne']
    exact mul_le_mul_of_nonneg_left (cut_bound hz.le hm A hgram S U hSU) (by positivity)
  · simp only [M, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hc),
      ← Finset.mul_sum]
    rw [show (∑ i, ∑ j, |A i j|) = 2 * (m : ℝ) ^ 2 from hl1,
      inv_mul_eq_div, div_eq_iff hc.ne']
    change 2 * (m : ℝ) ^ 2 = 2 * z * ((m : ℝ) * z)
    rw [hm]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_347877.main := by
  intro k
  obtain ⟨M, hK, hcut, h₁⟩ := exact_normalized_example k
  refine ⟨M, hK, hcut, ?_⟩
  rw [h₁]
  have h : 0 ≤ (2 : ℝ) ^ k := by positivity
  linarith
