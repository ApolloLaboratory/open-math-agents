import OMAReductions.R_oeis_a195378_R1

/-!
# Step `oeis-a195378.R1.H1`

We prove `Nat.count IsTerm 286 = 154` by equipping `IsTerm` with an equivalent computable Boolean
test `isTermB` over decimal digits of `Nat.fib n` and evaluating the count up to `286` in the Lean
kernel.
-/

namespace A195378R1H1Proof

open OMA.S_oeis_a195378

private def isTermB (n : ℕ) : Bool :=
  (List.range 10).all fun d => decide (d ∈ Nat.digits 10 (Nat.fib n))

private lemma isTerm_iff (n : ℕ) : IsTerm n ↔ isTermB n = true := by
  unfold IsTerm IsPandigital isTermB
  simp [List.mem_range]

set_option maxRecDepth 65536 in
private lemma count_isTermB : Nat.count (fun n => isTermB n = true) 286 = 154 := by
  decide

end A195378R1H1Proof

theorem OMA.solution : OMA.R_oeis_a195378_R1.H1 := by
  classical
  unfold OMA.R_oeis_a195378_R1.H1
  rw [Nat.count_eq_card_filter_range,
    Finset.filter_congr (fun n _ => A195378R1H1Proof.isTerm_iff n),
    ← Nat.count_eq_card_filter_range]
  exact A195378R1H1Proof.count_isTermB
