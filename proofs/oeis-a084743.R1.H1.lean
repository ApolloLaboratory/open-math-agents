import OMAReductions.R_oeis_a084743_R1

/-!
# Step `oeis-a084743.R1.H1`

Explicit exponents `k = 1, 1, 2, 1` for `n = 1, 2, 3, 4`, giving primes `2, 3, 11, 5`.
-/

theorem OMA.solution : OMA.R_oeis_a084743_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
