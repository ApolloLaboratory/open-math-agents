import OMAReductions.R_oeis_a103513_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

namespace LucasK11
private abbrev P : ℕ := 100280245063
private abbrev G : ZMod P := (3 : ℕ)
private lemma sq_0 : G ^ 1 = (3 : ℕ) := by simp [G]
private lemma sq_1 : G ^ 2 = (9 : ℕ) := by
  rw [show (2 : ℕ) = 1 + 1 by norm_num, pow_add, sq_0, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_2 : G ^ 4 = (81 : ℕ) := by
  rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, sq_1, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_3 : G ^ 8 = (6561 : ℕ) := by
  rw [show (8 : ℕ) = 4 + 4 by norm_num, pow_add, sq_2, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_4 : G ^ 16 = (43046721 : ℕ) := by
  rw [show (16 : ℕ) = 8 + 8 by norm_num, pow_add, sq_3, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_5 : G ^ 32 = (41820577727 : ℕ) := by
  rw [show (32 : ℕ) = 16 + 16 by norm_num, pow_add, sq_4, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_6 : G ^ 64 = (22487609565 : ℕ) := by
  rw [show (64 : ℕ) = 32 + 32 by norm_num, pow_add, sq_5, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_7 : G ^ 128 = (21217033708 : ℕ) := by
  rw [show (128 : ℕ) = 64 + 64 by norm_num, pow_add, sq_6, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_8 : G ^ 256 = (4845987643 : ℕ) := by
  rw [show (256 : ℕ) = 128 + 128 by norm_num, pow_add, sq_7, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_9 : G ^ 512 = (35532550294 : ℕ) := by
  rw [show (512 : ℕ) = 256 + 256 by norm_num, pow_add, sq_8, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_10 : G ^ 1024 = (68639743684 : ℕ) := by
  rw [show (1024 : ℕ) = 512 + 512 by norm_num, pow_add, sq_9, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_11 : G ^ 2048 = (83078544454 : ℕ) := by
  rw [show (2048 : ℕ) = 1024 + 1024 by norm_num, pow_add, sq_10, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_12 : G ^ 4096 = (5564140292 : ℕ) := by
  rw [show (4096 : ℕ) = 2048 + 2048 by norm_num, pow_add, sq_11, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_13 : G ^ 8192 = (47662854143 : ℕ) := by
  rw [show (8192 : ℕ) = 4096 + 4096 by norm_num, pow_add, sq_12, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_14 : G ^ 16384 = (12790206843 : ℕ) := by
  rw [show (16384 : ℕ) = 8192 + 8192 by norm_num, pow_add, sq_13, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_15 : G ^ 32768 = (91209277419 : ℕ) := by
  rw [show (32768 : ℕ) = 16384 + 16384 by norm_num, pow_add, sq_14, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_16 : G ^ 65536 = (1642377019 : ℕ) := by
  rw [show (65536 : ℕ) = 32768 + 32768 by norm_num, pow_add, sq_15, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_17 : G ^ 131072 = (61477912041 : ℕ) := by
  rw [show (131072 : ℕ) = 65536 + 65536 by norm_num, pow_add, sq_16, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_18 : G ^ 262144 = (90924498617 : ℕ) := by
  rw [show (262144 : ℕ) = 131072 + 131072 by norm_num, pow_add, sq_17, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_19 : G ^ 524288 = (97874517461 : ℕ) := by
  rw [show (524288 : ℕ) = 262144 + 262144 by norm_num, pow_add, sq_18, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_20 : G ^ 1048576 = (67938034085 : ℕ) := by
  rw [show (1048576 : ℕ) = 524288 + 524288 by norm_num, pow_add, sq_19, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_21 : G ^ 2097152 = (19334002296 : ℕ) := by
  rw [show (2097152 : ℕ) = 1048576 + 1048576 by norm_num, pow_add, sq_20, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_22 : G ^ 4194304 = (70530397836 : ℕ) := by
  rw [show (4194304 : ℕ) = 2097152 + 2097152 by norm_num, pow_add, sq_21, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_23 : G ^ 8388608 = (88357825039 : ℕ) := by
  rw [show (8388608 : ℕ) = 4194304 + 4194304 by norm_num, pow_add, sq_22, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_24 : G ^ 16777216 = (49887168398 : ℕ) := by
  rw [show (16777216 : ℕ) = 8388608 + 8388608 by norm_num, pow_add, sq_23, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_25 : G ^ 33554432 = (2757448678 : ℕ) := by
  rw [show (33554432 : ℕ) = 16777216 + 16777216 by norm_num, pow_add, sq_24, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_26 : G ^ 67108864 = (62695324938 : ℕ) := by
  rw [show (67108864 : ℕ) = 33554432 + 33554432 by norm_num, pow_add, sq_25, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_27 : G ^ 134217728 = (39993775218 : ℕ) := by
  rw [show (134217728 : ℕ) = 67108864 + 67108864 by norm_num, pow_add, sq_26, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_28 : G ^ 268435456 = (93499876299 : ℕ) := by
  rw [show (268435456 : ℕ) = 134217728 + 134217728 by norm_num, pow_add, sq_27, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_29 : G ^ 536870912 = (44164706584 : ℕ) := by
  rw [show (536870912 : ℕ) = 268435456 + 268435456 by norm_num, pow_add, sq_28, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_30 : G ^ 1073741824 = (39875832336 : ℕ) := by
  rw [show (1073741824 : ℕ) = 536870912 + 536870912 by norm_num, pow_add, sq_29, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_31 : G ^ 2147483648 = (48279383177 : ℕ) := by
  rw [show (2147483648 : ℕ) = 1073741824 + 1073741824 by norm_num, pow_add, sq_30, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_32 : G ^ 4294967296 = (19226202686 : ℕ) := by
  rw [show (4294967296 : ℕ) = 2147483648 + 2147483648 by norm_num, pow_add, sq_31, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_33 : G ^ 8589934592 = (13720270608 : ℕ) := by
  rw [show (8589934592 : ℕ) = 4294967296 + 4294967296 by norm_num, pow_add, sq_32, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_34 : G ^ 17179869184 = (24537257038 : ℕ) := by
  rw [show (17179869184 : ℕ) = 8589934592 + 8589934592 by norm_num, pow_add, sq_33, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_35 : G ^ 34359738368 = (64174416908 : ℕ) := by
  rw [show (34359738368 : ℕ) = 17179869184 + 17179869184 by norm_num, pow_add, sq_34, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_36 : G ^ 68719476736 = (78473738523 : ℕ) := by
  rw [show (68719476736 : ℕ) = 34359738368 + 34359738368 by norm_num, pow_add, sq_35, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_0 : G ^ 2 = (9 : ℕ) := sq_1
private lemma hpm1_1 : G ^ 6 = (729 : ℕ) := by
  rw [show (6 : ℕ) = 2 + 4 by norm_num, pow_add, hpm1_0, sq_2, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_2 : G ^ 70 = (47787427616 : ℕ) := by
  rw [show (70 : ℕ) = 6 + 64 by norm_num, pow_add, hpm1_1, sq_6, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_3 : G ^ 326 = (76109147646 : ℕ) := by
  rw [show (326 : ℕ) = 70 + 256 by norm_num, pow_add, hpm1_2, sq_8, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_4 : G ^ 838 = (66822588571 : ℕ) := by
  rw [show (838 : ℕ) = 326 + 512 by norm_num, pow_add, hpm1_3, sq_9, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_5 : G ^ 2886 = (8472323218 : ℕ) := by
  rw [show (2886 : ℕ) = 838 + 2048 by norm_num, pow_add, hpm1_4, sq_11, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_6 : G ^ 6982 = (12104359077 : ℕ) := by
  rw [show (6982 : ℕ) = 2886 + 4096 by norm_num, pow_add, hpm1_5, sq_12, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_7 : G ^ 72518 = (75566966954 : ℕ) := by
  rw [show (72518 : ℕ) = 6982 + 65536 by norm_num, pow_add, hpm1_6, sq_16, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_8 : G ^ 203590 = (41322298296 : ℕ) := by
  rw [show (203590 : ℕ) = 72518 + 131072 by norm_num, pow_add, hpm1_7, sq_17, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_9 : G ^ 727878 = (12019633208 : ℕ) := by
  rw [show (727878 : ℕ) = 203590 + 524288 by norm_num, pow_add, hpm1_8, sq_19, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_10 : G ^ 2825030 = (28650851412 : ℕ) := by
  rw [show (2825030 : ℕ) = 727878 + 2097152 by norm_num, pow_add, hpm1_9, sq_21, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_11 : G ^ 19602246 = (91822970112 : ℕ) := by
  rw [show (19602246 : ℕ) = 2825030 + 16777216 by norm_num, pow_add, hpm1_10, sq_24, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_12 : G ^ 153819974 = (30568637525 : ℕ) := by
  rw [show (153819974 : ℕ) = 19602246 + 134217728 by norm_num, pow_add, hpm1_11, sq_27, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_13 : G ^ 422255430 = (12444105294 : ℕ) := by
  rw [show (422255430 : ℕ) = 153819974 + 268435456 by norm_num, pow_add, hpm1_12, sq_28, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_14 : G ^ 1495997254 = (47482534531 : ℕ) := by
  rw [show (1495997254 : ℕ) = 422255430 + 1073741824 by norm_num, pow_add, hpm1_13, sq_30, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_15 : G ^ 5790964550 = (6392946825 : ℕ) := by
  rw [show (5790964550 : ℕ) = 1495997254 + 4294967296 by norm_num, pow_add, hpm1_14, sq_32, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_16 : G ^ 14380899142 = (29171237857 : ℕ) := by
  rw [show (14380899142 : ℕ) = 5790964550 + 8589934592 by norm_num, pow_add, hpm1_15, sq_33, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_17 : G ^ 31560768326 = (94296389076 : ℕ) := by
  rw [show (31560768326 : ℕ) = 14380899142 + 17179869184 by norm_num, pow_add, hpm1_16, sq_34, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_18 : G ^ 100280245062 = (1 : ℕ) := by
  rw [show (100280245062 : ℕ) = 31560768326 + 68719476736 by norm_num, pow_add, hpm1_17, sq_36, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_final : G ^ 100280245062 = (1 : ℕ) := hpm1_18
private lemma hq_0_0 : G ^ 1 = (3 : ℕ) := sq_0
private lemma hq_0_1 : G ^ 3 = (27 : ℕ) := by
  rw [show (3 : ℕ) = 1 + 2 by norm_num, pow_add, hq_0_0, sq_1, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_2 : G ^ 35 = (26072902936 : ℕ) := by
  rw [show (35 : ℕ) = 3 + 32 by norm_num, pow_add, hq_0_1, sq_5, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_3 : G ^ 163 = (6548441782 : ℕ) := by
  rw [show (163 : ℕ) = 35 + 128 by norm_num, pow_add, hq_0_2, sq_7, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_4 : G ^ 419 = (50008779654 : ℕ) := by
  rw [show (419 : ℕ) = 163 + 256 by norm_num, pow_add, hq_0_3, sq_8, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_5 : G ^ 1443 = (97085176963 : ℕ) := by
  rw [show (1443 : ℕ) = 419 + 1024 by norm_num, pow_add, hq_0_4, sq_10, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_6 : G ^ 3491 = (39341351033 : ℕ) := by
  rw [show (3491 : ℕ) = 1443 + 2048 by norm_num, pow_add, hq_0_5, sq_11, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_7 : G ^ 36259 = (11003717301 : ℕ) := by
  rw [show (36259 : ℕ) = 3491 + 32768 by norm_num, pow_add, hq_0_6, sq_15, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_8 : G ^ 101795 = (61660519920 : ℕ) := by
  rw [show (101795 : ℕ) = 36259 + 65536 by norm_num, pow_add, hq_0_7, sq_16, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_9 : G ^ 363939 = (52759909517 : ℕ) := by
  rw [show (363939 : ℕ) = 101795 + 262144 by norm_num, pow_add, hq_0_8, sq_18, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_10 : G ^ 1412515 = (23775600387 : ℕ) := by
  rw [show (1412515 : ℕ) = 363939 + 1048576 by norm_num, pow_add, hq_0_9, sq_20, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_11 : G ^ 9801123 = (51475280832 : ℕ) := by
  rw [show (9801123 : ℕ) = 1412515 + 8388608 by norm_num, pow_add, hq_0_10, sq_23, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_12 : G ^ 76909987 = (26211619739 : ℕ) := by
  rw [show (76909987 : ℕ) = 9801123 + 67108864 by norm_num, pow_add, hq_0_11, sq_26, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_13 : G ^ 211127715 = (52893672730 : ℕ) := by
  rw [show (211127715 : ℕ) = 76909987 + 134217728 by norm_num, pow_add, hq_0_12, sq_27, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_14 : G ^ 747998627 = (19092365193 : ℕ) := by
  rw [show (747998627 : ℕ) = 211127715 + 536870912 by norm_num, pow_add, hq_0_13, sq_29, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_15 : G ^ 2895482275 = (57530868970 : ℕ) := by
  rw [show (2895482275 : ℕ) = 747998627 + 2147483648 by norm_num, pow_add, hq_0_14, sq_31, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_16 : G ^ 7190449571 = (98455576387 : ℕ) := by
  rw [show (7190449571 : ℕ) = 2895482275 + 4294967296 by norm_num, pow_add, hq_0_15, sq_32, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_17 : G ^ 15780384163 = (32999870479 : ℕ) := by
  rw [show (15780384163 : ℕ) = 7190449571 + 8589934592 by norm_num, pow_add, hq_0_16, sq_33, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_18 : G ^ 50140122531 = (100280245062 : ℕ) := by
  rw [show (50140122531 : ℕ) = 15780384163 + 34359738368 by norm_num, pow_add, hq_0_17, sq_35, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_final : G ^ 50140122531 = (100280245062 : ℕ) := hq_0_18
private lemma hne_0 : G ^ ((P - 1) / 2) ≠ 1 := by
  have : Fact (1 < P) := ⟨by norm_num [P]⟩
  rw [show (P - 1) / 2 = 50140122531 by norm_num [P], hq_0_final]
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_one] at hv
  norm_num [P] at hv
private lemma hq_1_0 : G ^ 2 = (9 : ℕ) := sq_1
private lemma hq_1_1 : G ^ 66 = (1827995959 : ℕ) := by
  rw [show (66 : ℕ) = 2 + 64 by norm_num, pow_add, hq_1_0, sq_6, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_2 : G ^ 194 = (61179164967 : ℕ) := by
  rw [show (194 : ℕ) = 66 + 128 by norm_num, pow_add, hq_1_1, sq_7, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_3 : G ^ 450 = (71164036171 : ℕ) := by
  rw [show (450 : ℕ) = 194 + 256 by norm_num, pow_add, hq_1_2, sq_8, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_4 : G ^ 962 = (18821634848 : ℕ) := by
  rw [show (962 : ℕ) = 450 + 512 by norm_num, pow_add, hq_1_3, sq_9, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_5 : G ^ 5058 = (59765056069 : ℕ) := by
  rw [show (5058 : ℕ) = 962 + 4096 by norm_num, pow_add, hq_1_4, sq_12, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_6 : G ^ 13250 = (47616785247 : ℕ) := by
  rw [show (13250 : ℕ) = 5058 + 8192 by norm_num, pow_add, hq_1_5, sq_13, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_7 : G ^ 46018 = (22014456683 : ℕ) := by
  rw [show (46018 : ℕ) = 13250 + 32768 by norm_num, pow_add, hq_1_6, sq_15, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_8 : G ^ 111554 = (97637035938 : ℕ) := by
  rw [show (111554 : ℕ) = 46018 + 65536 by norm_num, pow_add, hq_1_7, sq_16, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_9 : G ^ 242626 = (14385414777 : ℕ) := by
  rw [show (242626 : ℕ) = 111554 + 131072 by norm_num, pow_add, hq_1_8, sq_17, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_10 : G ^ 2339778 = (76064912647 : ℕ) := by
  rw [show (2339778 : ℕ) = 242626 + 2097152 by norm_num, pow_add, hq_1_9, sq_21, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_11 : G ^ 6534082 = (90041100984 : ℕ) := by
  rw [show (6534082 : ℕ) = 2339778 + 4194304 by norm_num, pow_add, hq_1_10, sq_22, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_12 : G ^ 140751810 = (62364184339 : ℕ) := by
  rw [show (140751810 : ℕ) = 6534082 + 134217728 by norm_num, pow_add, hq_1_11, sq_27, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_13 : G ^ 1214493634 = (24737289547 : ℕ) := by
  rw [show (1214493634 : ℕ) = 140751810 + 1073741824 by norm_num, pow_add, hq_1_12, sq_30, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_14 : G ^ 3361977282 = (88894988247 : ℕ) := by
  rw [show (3361977282 : ℕ) = 1214493634 + 2147483648 by norm_num, pow_add, hq_1_13, sq_31, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_15 : G ^ 7656944578 = (29499293856 : ℕ) := by
  rw [show (7656944578 : ℕ) = 3361977282 + 4294967296 by norm_num, pow_add, hq_1_14, sq_32, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_16 : G ^ 16246879170 = (83026750235 : ℕ) := by
  rw [show (16246879170 : ℕ) = 7656944578 + 8589934592 by norm_num, pow_add, hq_1_15, sq_33, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_17 : G ^ 33426748354 = (97626405916 : ℕ) := by
  rw [show (33426748354 : ℕ) = 16246879170 + 17179869184 by norm_num, pow_add, hq_1_16, sq_34, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_final : G ^ 33426748354 = (97626405916 : ℕ) := hq_1_17
private lemma hne_1 : G ^ ((P - 1) / 3) ≠ 1 := by
  have : Fact (1 < P) := ⟨by norm_num [P]⟩
  rw [show (P - 1) / 3 = 33426748354 by norm_num [P], hq_1_final]
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_one] at hv
  norm_num [P] at hv
private lemma hq_2_0 : G ^ 2 = (9 : ℕ) := sq_1
private lemma hq_2_1 : G ^ 18 = (387420489 : ℕ) := by
  rw [show (18 : ℕ) = 2 + 16 by norm_num, pow_add, hq_2_0, sq_4, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_2 : G ^ 82 = (25696979780 : ℕ) := by
  rw [show (82 : ℕ) = 18 + 64 by norm_num, pow_add, hq_2_1, sq_6, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_3 : G ^ 210 = (42216545569 : ℕ) := by
  rw [show (210 : ℕ) = 82 + 128 by norm_num, pow_add, hq_2_2, sq_7, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_4 : G ^ 722 = (47418027394 : ℕ) := by
  rw [show (722 : ℕ) = 210 + 512 by norm_num, pow_add, hq_2_3, sq_9, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_5 : G ^ 2770 = (41581886914 : ℕ) := by
  rw [show (2770 : ℕ) = 722 + 2048 by norm_num, pow_add, hq_2_4, sq_11, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_6 : G ^ 10962 = (87494013645 : ℕ) := by
  rw [show (10962 : ℕ) = 2770 + 8192 by norm_num, pow_add, hq_2_5, sq_13, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_7 : G ^ 27346 = (20532077147 : ℕ) := by
  rw [show (27346 : ℕ) = 10962 + 16384 by norm_num, pow_add, hq_2_6, sq_14, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_8 : G ^ 60114 = (79695795877 : ℕ) := by
  rw [show (60114 : ℕ) = 27346 + 32768 by norm_num, pow_add, hq_2_7, sq_15, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_9 : G ^ 125650 = (79100875391 : ℕ) := by
  rw [show (125650 : ℕ) = 60114 + 65536 by norm_num, pow_add, hq_2_8, sq_16, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_10 : G ^ 387794 = (31067151589 : ℕ) := by
  rw [show (387794 : ℕ) = 125650 + 262144 by norm_num, pow_add, hq_2_9, sq_18, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_11 : G ^ 4582098 = (95866988518 : ℕ) := by
  rw [show (4582098 : ℕ) = 387794 + 4194304 by norm_num, pow_add, hq_2_10, sq_22, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_12 : G ^ 12970706 = (86847649745 : ℕ) := by
  rw [show (12970706 : ℕ) = 4582098 + 8388608 by norm_num, pow_add, hq_2_11, sq_23, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_13 : G ^ 29747922 = (68325936029 : ℕ) := by
  rw [show (29747922 : ℕ) = 12970706 + 16777216 by norm_num, pow_add, hq_2_12, sq_24, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_final : G ^ 29747922 = (68325936029 : ℕ) := hq_2_13
private lemma hne_2 : G ^ ((P - 1) / 3371) ≠ 1 := by
  have : Fact (1 < P) := ⟨by norm_num [P]⟩
  rw [show (P - 1) / 3371 = 29747922 by norm_num [P], hq_2_final]
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_one] at hv
  norm_num [P] at hv
private lemma hq_3_0 : G ^ 2 = (9 : ℕ) := sq_1
private lemma hq_3_1 : G ^ 258 = (43613888787 : ℕ) := by
  rw [show (258 : ℕ) = 2 + 256 by norm_num, pow_add, hq_3_0, sq_8, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_2 : G ^ 770 = (28500368863 : ℕ) := by
  rw [show (770 : ℕ) = 258 + 512 by norm_num, pow_add, hq_3_1, sq_9, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_3 : G ^ 1794 = (38101824889 : ℕ) := by
  rw [show (1794 : ℕ) = 770 + 1024 by norm_num, pow_add, hq_3_2, sq_10, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_4 : G ^ 3842 = (25573306579 : ℕ) := by
  rw [show (3842 : ℕ) = 1794 + 2048 by norm_num, pow_add, hq_3_3, sq_11, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_5 : G ^ 20226 = (48135969373 : ℕ) := by
  rw [show (20226 : ℕ) = 3842 + 16384 by norm_num, pow_add, hq_3_4, sq_14, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_final : G ^ 20226 = (48135969373 : ℕ) := hq_3_5
private lemma hne_3 : G ^ ((P - 1) / 4957987) ≠ 1 := by
  have : Fact (1 < P) := ⟨by norm_num [P]⟩
  rw [show (P - 1) / 4957987 = 20226 by norm_num [P], hq_3_final]
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_one] at hv
  norm_num [P] at hv
private lemma pm1_fac : P - 1 = (2 * (3 * (3371 * 4957987))) := by norm_num [P]
private lemma hp_q_0 : Nat.Prime 2 := by norm_num
private lemma hp_q_1 : Nat.Prime 3 := by norm_num
private lemma hp_q_2 : Nat.Prime 3371 := by norm_num
private lemma hp_q_3 : Nat.Prime 4957987 := by norm_num
lemma prime_k11 : Nat.Prime 100280245063 := by
  refine lucas_primality P G ?_ ?_
  · rw [show P - 1 = 100280245062 by norm_num [P], hpm1_final]; try simp
  · intro q hqp hqd
    rw [pm1_fac] at hqd
    rcases hqp.dvd_mul.mp hqd with hdcur | hqd
    · have heq : q = 2 := ((hp_q_0.dvd_iff_eq hqp.ne_one).mp hdcur).symm
      subst heq; exact hne_0
    ·
      rcases hqp.dvd_mul.mp hqd with hdcur | hqd
      · have heq : q = 3 := ((hp_q_1.dvd_iff_eq hqp.ne_one).mp hdcur).symm
        subst heq; exact hne_1
      ·
        rcases hqp.dvd_mul.mp hqd with hdcur | hqd
        · have heq : q = 3371 := ((hp_q_2.dvd_iff_eq hqp.ne_one).mp hdcur).symm
          subst heq; exact hne_2
        ·
          have heq : q = 4957987 := ((hp_q_3.dvd_iff_eq hqp.ne_one).mp hqd).symm
          subst heq; exact hne_3
end LucasK11

namespace A103513H1

private lemma nth_1 : Nat.nth Nat.Prime 1 = 3 := by
  rw [← show Nat.count Nat.Prime 3 = 1 from by decide +kernel]
  exact Nat.nth_count (by norm_num)

private lemma hp_1 : primorial 3 / 2 = 3 := by decide +kernel

private lemma nth_2 : Nat.nth Nat.Prime 2 = 5 := by
  rw [← show Nat.count Nat.Prime 5 = 2 from by decide +kernel]
  exact Nat.nth_count (by norm_num)

private lemma hp_2 : primorial 5 / 2 = 15 := by decide +kernel

private lemma nth_3 : Nat.nth Nat.Prime 3 = 7 := by
  rw [← show Nat.count Nat.Prime 7 = 3 from by decide +kernel]
  exact Nat.nth_count (by norm_num)

private lemma hp_3 : primorial 7 / 2 = 105 := by decide +kernel

private lemma nth_4 : Nat.nth Nat.Prime 4 = 11 := by
  rw [← show Nat.count Nat.Prime 11 = 4 from by decide +kernel]
  exact Nat.nth_count (by norm_num)

private lemma hp_4 : primorial 11 / 2 = 1155 := by decide +kernel

private lemma nth_5 : Nat.nth Nat.Prime 5 = 13 := by
  rw [← show Nat.count Nat.Prime 13 = 5 from by decide +kernel]
  exact Nat.nth_count (by norm_num)

private lemma hp_5 : primorial 13 / 2 = 15015 := by decide +kernel

private lemma nth_6 : Nat.nth Nat.Prime 6 = 17 := by
  rw [← show Nat.count Nat.Prime 17 = 6 from by decide +kernel]
  exact Nat.nth_count (by norm_num)

private lemma hp_6 : primorial 17 / 2 = 255255 := by decide +kernel

private lemma nth_7 : Nat.nth Nat.Prime 7 = 19 := by
  rw [← show Nat.count Nat.Prime 19 = 7 from by decide +kernel]
  exact Nat.nth_count (by norm_num)

private lemma hp_7 : primorial 19 / 2 = 4849845 := by decide +kernel

private lemma nth_8 : Nat.nth Nat.Prime 8 = 23 := by
  rw [← show Nat.count Nat.Prime 23 = 8 from by decide +kernel]
  exact Nat.nth_count (by norm_num)

private lemma hp_8 : primorial 23 / 2 = 111546435 := by decide +kernel

private lemma nth_9 : Nat.nth Nat.Prime 9 = 29 := by
  rw [← show Nat.count Nat.Prime 29 = 9 from by decide +kernel]
  exact Nat.nth_count (by norm_num)

private lemma hp_9 : primorial 29 / 2 = 3234846615 := by decide +kernel

private lemma nth_10 : Nat.nth Nat.Prime 10 = 31 := by
  rw [← show Nat.count Nat.Prime 31 = 10 from by decide +kernel]
  exact Nat.nth_count (by norm_num)

private lemma hp_10 : primorial 31 / 2 = 100280245065 := by decide +kernel

end A103513H1

set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_oeis_a103513_R1.H1 := by
  intro k h2 h11
  interval_cases k
  · refine ⟨0, ?_⟩; change (primorial (Nat.nth Nat.Prime 1) / 2 - 2 ^ 0).Prime; rw [A103513H1.nth_1, A103513H1.hp_1]; norm_num
  · refine ⟨1, ?_⟩; change (primorial (Nat.nth Nat.Prime 2) / 2 - 2 ^ 1).Prime; rw [A103513H1.nth_2, A103513H1.hp_2]; norm_num
  · refine ⟨1, ?_⟩; change (primorial (Nat.nth Nat.Prime 3) / 2 - 2 ^ 1).Prime; rw [A103513H1.nth_3, A103513H1.hp_3]; norm_num
  · refine ⟨1, ?_⟩; change (primorial (Nat.nth Nat.Prime 4) / 2 - 2 ^ 1).Prime; rw [A103513H1.nth_4, A103513H1.hp_4]; norm_num
  · refine ⟨1, ?_⟩; change (primorial (Nat.nth Nat.Prime 5) / 2 - 2 ^ 1).Prime; rw [A103513H1.nth_5, A103513H1.hp_5]; norm_num
  · refine ⟨1, ?_⟩; change (primorial (Nat.nth Nat.Prime 6) / 2 - 2 ^ 1).Prime; rw [A103513H1.nth_6, A103513H1.hp_6]; norm_num
  · refine ⟨1, ?_⟩; change (primorial (Nat.nth Nat.Prime 7) / 2 - 2 ^ 1).Prime; rw [A103513H1.nth_7, A103513H1.hp_7]; norm_num
  · refine ⟨1, ?_⟩; change (primorial (Nat.nth Nat.Prime 8) / 2 - 2 ^ 1).Prime; rw [A103513H1.nth_8, A103513H1.hp_8]; norm_num
  · refine ⟨3, ?_⟩; change (primorial (Nat.nth Nat.Prime 9) / 2 - 2 ^ 3).Prime; rw [A103513H1.nth_9, A103513H1.hp_9]; norm_num
  · refine ⟨1, ?_⟩; change (primorial (Nat.nth Nat.Prime 10) / 2 - 2 ^ 1).Prime; rw [A103513H1.nth_10, A103513H1.hp_10, show 100280245065 - 2 ^ 1 = 100280245063 by norm_num]; exact LucasK11.prime_k11
