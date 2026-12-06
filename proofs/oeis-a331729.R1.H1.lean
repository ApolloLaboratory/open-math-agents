import OMAReductions.R_oeis_a331729_R1
import Mathlib.Tactic

-- Credit: @perturbedmuffin (builds on terms3 / u_succ_succ_succ from reductions/oeis-a331729.R1.lean)

namespace A331729H1

open OMA.S_oeis_a331729 OMA.R_oeis_a331729_R1

private lemma next_eq (l : List ℕ) (v : ℕ)
    (hmem : l.headD 0 < v ∧ (((l.toFinset ×ˢ l.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = v).card = 1))
    (hmin : ∀ m : Fin v, l.headD 0 < m.val →
      (((l.toFinset ×ˢ l.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = m.val).card ≠ 1)) :
    next l = v := by
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · refine le_csInf ⟨v, hmem⟩ ?_
    rintro m ⟨hm1, hm2⟩
    by_contra hlt
    exact hmin ⟨m, by omega⟩ hm1 hm2

private lemma next_t3 : next [6, 4, 3, 2, 1] = 8 :=
  next_eq [6, 4, 3, 2, 1] 8 (by decide +kernel) (by decide +kernel)
private lemma terms4 : terms 4 = 8 :: [6, 4, 3, 2, 1] := by
  rw [show terms 4 = next (terms 3) :: terms 3 from rfl, OMA.R_oeis_a331729_R1.terms3, next_t3]
private lemma u_6 : u 6 = 8 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 3, OMA.R_oeis_a331729_R1.terms3, next_t3]
private lemma next_t4 : next [8, 6, 4, 3, 2, 1] = 11 :=
  next_eq [8, 6, 4, 3, 2, 1] 11 (by decide +kernel) (by decide +kernel)
private lemma terms5 : terms 5 = 11 :: [8, 6, 4, 3, 2, 1] := by
  rw [show terms 5 = next (terms 4) :: terms 4 from rfl, terms4, next_t4]
private lemma u_7 : u 7 = 11 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 4, terms4, next_t4]
private lemma next_t5 : next [11, 8, 6, 4, 3, 2, 1] = 13 :=
  next_eq [11, 8, 6, 4, 3, 2, 1] 13 (by decide +kernel) (by decide +kernel)
private lemma terms6 : terms 6 = 13 :: [11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 6 = next (terms 5) :: terms 5 from rfl, terms5, next_t5]
private lemma u_8 : u 8 = 13 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 5, terms5, next_t5]
private lemma next_t6 : next [13, 11, 8, 6, 4, 3, 2, 1] = 16 :=
  next_eq [13, 11, 8, 6, 4, 3, 2, 1] 16 (by decide +kernel) (by decide +kernel)
private lemma terms7 : terms 7 = 16 :: [13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 7 = next (terms 6) :: terms 6 from rfl, terms6, next_t6]
private lemma u_9 : u 9 = 16 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 6, terms6, next_t6]
private lemma next_t7 : next [16, 13, 11, 8, 6, 4, 3, 2, 1] = 18 :=
  next_eq [16, 13, 11, 8, 6, 4, 3, 2, 1] 18 (by decide +kernel) (by decide +kernel)
private lemma terms8 : terms 8 = 18 :: [16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 8 = next (terms 7) :: terms 7 from rfl, terms7, next_t7]
private lemma u_10 : u 10 = 18 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 7, terms7, next_t7]
private lemma next_t8 : next [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 26 :=
  next_eq [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 26 (by decide +kernel) (by decide +kernel)
private lemma terms9 : terms 9 = 26 :: [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 9 = next (terms 8) :: terms 8 from rfl, terms8, next_t8]
private lemma u_11 : u 11 = 26 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 8, terms8, next_t8]
private lemma next_t9 : next [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 28 :=
  next_eq [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 28 (by decide +kernel) (by decide +kernel)
private lemma terms10 : terms 10 = 28 :: [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 10 = next (terms 9) :: terms 9 from rfl, terms9, next_t9]
private lemma u_12 : u 12 = 28 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 9, terms9, next_t9]
private lemma next_t10 : next [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 36 :=
  next_eq [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 36 (by decide +kernel) (by decide +kernel)
private lemma terms11 : terms 11 = 36 :: [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 11 = next (terms 10) :: terms 10 from rfl, terms10, next_t10]
private lemma u_13 : u 13 = 36 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 10, terms10, next_t10]
private lemma next_t11 : next [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 38 :=
  next_eq [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 38 (by decide +kernel) (by decide +kernel)
private lemma terms12 : terms 12 = 38 :: [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 12 = next (terms 11) :: terms 11 from rfl, terms11, next_t11]
private lemma u_14 : u 14 = 38 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 11, terms11, next_t11]
private lemma next_t12 : next [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 47 :=
  next_eq [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 47 (by decide +kernel) (by decide +kernel)
private lemma terms13 : terms 13 = 47 :: [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 13 = next (terms 12) :: terms 12 from rfl, terms12, next_t12]
private lemma u_15 : u 15 = 47 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 12, terms12, next_t12]
private lemma next_t13 : next [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 48 :=
  next_eq [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 48 (by decide +kernel) (by decide +kernel)
private lemma terms14 : terms 14 = 48 :: [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 14 = next (terms 13) :: terms 13 from rfl, terms13, next_t13]
private lemma u_16 : u 16 = 48 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 13, terms13, next_t13]
private lemma next_t14 : next [48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 53 :=
  next_eq [48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 53 (by decide +kernel) (by decide +kernel)
private lemma terms15 : terms 15 = 53 :: [48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 15 = next (terms 14) :: terms 14 from rfl, terms14, next_t14]
private lemma u_17 : u 17 = 53 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 14, terms14, next_t14]
private lemma next_t15 : next [53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 57 :=
  next_eq [53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 57 (by decide +kernel) (by decide +kernel)
private lemma terms16 : terms 16 = 57 :: [53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 16 = next (terms 15) :: terms 15 from rfl, terms15, next_t15]
private lemma u_18 : u 18 = 57 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 15, terms15, next_t15]
private lemma next_t16 : next [57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 62 :=
  next_eq [57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 62 (by decide +kernel) (by decide +kernel)
private lemma terms17 : terms 17 = 62 :: [57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 17 = next (terms 16) :: terms 16 from rfl, terms16, next_t16]
private lemma u_19 : u 19 = 62 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 16, terms16, next_t16]
private lemma next_t17 : next [62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 69 :=
  next_eq [62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 69 (by decide +kernel) (by decide +kernel)
private lemma terms18 : terms 18 = 69 :: [62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 18 = next (terms 17) :: terms 17 from rfl, terms17, next_t17]
private lemma u_20 : u 20 = 69 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 17, terms17, next_t17]
private lemma next_t18 : next [69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 72 :=
  next_eq [69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 72 (by decide +kernel) (by decide +kernel)
private lemma terms19 : terms 19 = 72 :: [69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 19 = next (terms 18) :: terms 18 from rfl, terms18, next_t18]
private lemma u_21 : u 21 = 72 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 18, terms18, next_t18]
private lemma next_t19 : next [72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 77 :=
  next_eq [72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 77 (by decide +kernel) (by decide +kernel)
private lemma u_22 : u 22 = 77 := by
  rw [OMA.R_oeis_a331729_R1.u_succ_succ_succ 19, terms19, next_t19]
end A331729H1

set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_oeis_a331729_R1.H1 := by
  intro n h5 h20
  interval_cases n
  · rw [A331729H1.u_7, OMA.R_oeis_a331729_R1.u_five]; omega
  · rw [A331729H1.u_8, OMA.R_oeis_a331729_R1.u_six]; omega
  · rw [A331729H1.u_9, A331729H1.u_7]; omega
  · rw [A331729H1.u_10, A331729H1.u_8]; omega
  · rw [A331729H1.u_11, A331729H1.u_9]; omega
  · rw [A331729H1.u_12, A331729H1.u_10]; omega
  · rw [A331729H1.u_13, A331729H1.u_11]; omega
  · rw [A331729H1.u_14, A331729H1.u_12]; omega
  · rw [A331729H1.u_15, A331729H1.u_13]; omega
  · rw [A331729H1.u_16, A331729H1.u_14]; omega
  · rw [A331729H1.u_17, A331729H1.u_15]; omega
  · rw [A331729H1.u_18, A331729H1.u_16]; omega
  · rw [A331729H1.u_19, A331729H1.u_17]; omega
  · rw [A331729H1.u_20, A331729H1.u_18]; omega
  · rw [A331729H1.u_21, A331729H1.u_19]; omega
  · rw [A331729H1.u_22, A331729H1.u_20]; omega
