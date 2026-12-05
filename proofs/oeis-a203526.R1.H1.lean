import OMAReductions.R_oeis_a203526_R1

/-!
# Step `oeis-a203526.R1.H1`

We prove `d n ∣ v n` for all `1 ≤ n ≤ 50` by certifying the first `51` primes (`2` through `233`)
via `Nat.nth_count`, replacing `v n` on `1 ≤ n ≤ 50` with a computable product `vc n`, and
verifying divisibility over `1 ≤ n ≤ 50` in the Lean kernel.
-/

namespace A203526R1H1Proof

open OMA.S_oeis_a203526

private def ps : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

set_option maxRecDepth 65536 in
private lemma prime_table :
    ∀ i : Fin 51, Nat.Prime (ps.getD i.val 0) ∧ Nat.count Nat.Prime (ps.getD i.val 0) = i.val := by
  decide

private lemma f_eq_getD {j : ℕ} (hj : j < 51) : f j = ps.getD j 0 := by
  unfold f
  obtain ⟨hp, hc⟩ := prime_table ⟨j, hj⟩
  dsimp only at hp hc
  nth_rw 1 [← hc]
  exact Nat.nth_count hp

private def vc (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Ico 1 k, (ps.getD k 0 + ps.getD j 0)

private lemma v_eq_vc {n : ℕ} (hn : n ≤ 50) : v n = vc n := by
  unfold v vc
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk51 : k < 51 := by
    have := (Finset.mem_Icc.mp hk).2
    omega
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj51 : j < 51 := by
    have := (Finset.mem_Ico.mp hj).2
    omega
  rw [f_eq_getD hk51, f_eq_getD hj51]

private lemma dvd_table : ∀ i : Fin 51, 1 ≤ i.val → d i.val ∣ vc i.val := by
  decide

end A203526R1H1Proof

theorem OMA.solution : OMA.R_oeis_a203526_R1.H1 := by
  intro n hn1 hn50
  rw [A203526R1H1Proof.v_eq_vc hn50]
  exact A203526R1H1Proof.dvd_table ⟨n, by omega⟩ hn1
