import OMAReductions.R_oeis_a357678_R1_H2_R1

/-!
# Step `oeis-a357678.R1.H2.R1.H1`

Repeated modular squaring certifies explicit proper divisors of `10 ^ 2 ^ k + 1` for every
`2 ≤ k ≤ 20`.
-/

namespace A357678R1H2R1H1Proof

private lemma iter_sq_mod (d k : ℕ) : (fun r => r * r % d)^[k] (10 % d) = 10 ^ (2 ^ k) % d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← sq, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

private lemma not_prime_of_iter (k d e : ℕ) (hd2 : 2 ≤ d) (hde : d < 10 ^ e) (hek : e ≤ 2 ^ k)
    (hrem : (fun r => r * r % d)^[k] (10 % d) + 1 = d) :
    ¬ (10 ^ 2 ^ k + 1).Prime := by
  have hdvd : d ∣ 10 ^ 2 ^ k + 1 := by
    rw [iter_sq_mod] at hrem
    have hdiv := Nat.div_add_mod (10 ^ 2 ^ k) d
    refine ⟨10 ^ 2 ^ k / d + 1, ?_⟩
    rw [mul_add, mul_one]
    omega
  have hlt : d < 10 ^ 2 ^ k + 1 := by
    have hpow : 10 ^ e ≤ 10 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hek
    omega
  exact Nat.not_prime_of_dvd_of_lt hdvd hd2 hlt

end A357678R1H2R1H1Proof

theorem OMA.solution : OMA.R_oeis_a357678_R1_H2_R1.H1 := by
  intro k hlo hhi
  interval_cases k
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 2 73 4 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 3 17 8 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 4 353 16 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 5 19841 32 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 6 1265011073 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 7 257 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 8 10753 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 9 1514497 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 10 1856104284667693057 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 11 106907803649 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 12 458924033 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 13 3635898263938497962802538435084289 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 14 1702047085242613845984907230501142529 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 15 65537 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 16 8257537 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 17 175636481 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 18 639631361 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 19 70254593 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact A357678R1H2R1H1Proof.not_prime_of_iter 20 167772161 64 (by norm_num) (by norm_num) (by norm_num) rfl
