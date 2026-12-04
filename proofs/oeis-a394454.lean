import OMAStatements.S_oeis_a394454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a394454.main := by
  have h (p : ℕ) (hp : p.Prime) : {n : ℕ | 1 ≤ n ∧ p ∣ n.centralBinom}.Infinite :=
    Set.infinite_of_forall_exists_gt fun N ↦ by
      -- Take n + 1 to be a multiple of p larger than N + 1.
      have := Nat.le_mul_of_pos_left (N + 2) hp.pos
      have hd := Nat.succ_dvd_centralBinom (p * (N + 2) - 1)
      rw [Nat.sub_add_cancel (by omega)] at hd
      exact ⟨_, ⟨by omega, (dvd_mul_right p _).trans hd⟩, by omega⟩
  refine ⟨h, fun B N ↦ ?_⟩
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
  obtain ⟨n, hn, hN⟩ := (h p hp).exists_gt N
  exact ⟨n, hN, hpB.trans (Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
    (hp.mem_primeFactors hn.2 n.centralBinom_pos.ne'))⟩
