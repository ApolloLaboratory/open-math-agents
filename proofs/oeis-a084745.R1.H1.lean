import OMAReductions.R_oeis_a084745_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

namespace Lucas11
private abbrev P : ℕ := 5559917313492231463
private abbrev G : ZMod P := (5 : ℕ)
private lemma sq_0 : G ^ 1 = (5 : ℕ) := by simp [G]
private lemma sq_1 : G ^ 2 = (25 : ℕ) := by
  rw [show (2 : ℕ) = 1 + 1 by norm_num, pow_add, sq_0, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_2 : G ^ 4 = (625 : ℕ) := by
  rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, sq_1, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_3 : G ^ 8 = (390625 : ℕ) := by
  rw [show (8 : ℕ) = 4 + 4 by norm_num, pow_add, sq_2, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_4 : G ^ 16 = (152587890625 : ℕ) := by
  rw [show (16 : ℕ) = 8 + 8 by norm_num, pow_add, sq_3, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_5 : G ^ 32 = (3690573794989755044 : ℕ) := by
  rw [show (32 : ℕ) = 16 + 16 by norm_num, pow_add, sq_4, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_6 : G ^ 64 = (2185814747422684205 : ℕ) := by
  rw [show (64 : ℕ) = 32 + 32 by norm_num, pow_add, sq_5, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_7 : G ^ 128 = (5494097612798690295 : ℕ) := by
  rw [show (128 : ℕ) = 64 + 64 by norm_num, pow_add, sq_6, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_8 : G ^ 256 = (3750814778155976851 : ℕ) := by
  rw [show (256 : ℕ) = 128 + 128 by norm_num, pow_add, sq_7, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_9 : G ^ 512 = (3979412116784150036 : ℕ) := by
  rw [show (512 : ℕ) = 256 + 256 by norm_num, pow_add, sq_8, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_10 : G ^ 1024 = (4084909054102424688 : ℕ) := by
  rw [show (1024 : ℕ) = 512 + 512 by norm_num, pow_add, sq_9, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_11 : G ^ 2048 = (3346035142709150135 : ℕ) := by
  rw [show (2048 : ℕ) = 1024 + 1024 by norm_num, pow_add, sq_10, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_12 : G ^ 4096 = (2728644024616360836 : ℕ) := by
  rw [show (4096 : ℕ) = 2048 + 2048 by norm_num, pow_add, sq_11, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_13 : G ^ 8192 = (290313467480848673 : ℕ) := by
  rw [show (8192 : ℕ) = 4096 + 4096 by norm_num, pow_add, sq_12, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_14 : G ^ 16384 = (4554223809292536019 : ℕ) := by
  rw [show (16384 : ℕ) = 8192 + 8192 by norm_num, pow_add, sq_13, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_15 : G ^ 32768 = (2288068360406851306 : ℕ) := by
  rw [show (32768 : ℕ) = 16384 + 16384 by norm_num, pow_add, sq_14, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_16 : G ^ 65536 = (5379365081054404640 : ℕ) := by
  rw [show (65536 : ℕ) = 32768 + 32768 by norm_num, pow_add, sq_15, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_17 : G ^ 131072 = (4702856344382773085 : ℕ) := by
  rw [show (131072 : ℕ) = 65536 + 65536 by norm_num, pow_add, sq_16, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_18 : G ^ 262144 = (4881388524922161886 : ℕ) := by
  rw [show (262144 : ℕ) = 131072 + 131072 by norm_num, pow_add, sq_17, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_19 : G ^ 524288 = (2737169941402675973 : ℕ) := by
  rw [show (524288 : ℕ) = 262144 + 262144 by norm_num, pow_add, sq_18, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_20 : G ^ 1048576 = (5281490283032726444 : ℕ) := by
  rw [show (1048576 : ℕ) = 524288 + 524288 by norm_num, pow_add, sq_19, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_21 : G ^ 2097152 = (2245260607176966326 : ℕ) := by
  rw [show (2097152 : ℕ) = 1048576 + 1048576 by norm_num, pow_add, sq_20, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_22 : G ^ 4194304 = (4974682031653326811 : ℕ) := by
  rw [show (4194304 : ℕ) = 2097152 + 2097152 by norm_num, pow_add, sq_21, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_23 : G ^ 8388608 = (2004926867047356339 : ℕ) := by
  rw [show (8388608 : ℕ) = 4194304 + 4194304 by norm_num, pow_add, sq_22, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_24 : G ^ 16777216 = (3300054644786248261 : ℕ) := by
  rw [show (16777216 : ℕ) = 8388608 + 8388608 by norm_num, pow_add, sq_23, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_25 : G ^ 33554432 = (3524371762437157058 : ℕ) := by
  rw [show (33554432 : ℕ) = 16777216 + 16777216 by norm_num, pow_add, sq_24, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_26 : G ^ 67108864 = (3940585047748391043 : ℕ) := by
  rw [show (67108864 : ℕ) = 33554432 + 33554432 by norm_num, pow_add, sq_25, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_27 : G ^ 134217728 = (3657424376388820663 : ℕ) := by
  rw [show (134217728 : ℕ) = 67108864 + 67108864 by norm_num, pow_add, sq_26, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_28 : G ^ 268435456 = (400102888248230533 : ℕ) := by
  rw [show (268435456 : ℕ) = 134217728 + 134217728 by norm_num, pow_add, sq_27, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_29 : G ^ 536870912 = (1315714744083246072 : ℕ) := by
  rw [show (536870912 : ℕ) = 268435456 + 268435456 by norm_num, pow_add, sq_28, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_30 : G ^ 1073741824 = (1696916849341754844 : ℕ) := by
  rw [show (1073741824 : ℕ) = 536870912 + 536870912 by norm_num, pow_add, sq_29, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_31 : G ^ 2147483648 = (2644886944163754759 : ℕ) := by
  rw [show (2147483648 : ℕ) = 1073741824 + 1073741824 by norm_num, pow_add, sq_30, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_32 : G ^ 4294967296 = (2438743009039487248 : ℕ) := by
  rw [show (4294967296 : ℕ) = 2147483648 + 2147483648 by norm_num, pow_add, sq_31, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_33 : G ^ 8589934592 = (736741982348520545 : ℕ) := by
  rw [show (8589934592 : ℕ) = 4294967296 + 4294967296 by norm_num, pow_add, sq_32, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_34 : G ^ 17179869184 = (3129434570538357363 : ℕ) := by
  rw [show (17179869184 : ℕ) = 8589934592 + 8589934592 by norm_num, pow_add, sq_33, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_35 : G ^ 34359738368 = (2922385541448899890 : ℕ) := by
  rw [show (34359738368 : ℕ) = 17179869184 + 17179869184 by norm_num, pow_add, sq_34, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_36 : G ^ 68719476736 = (3621380812906937974 : ℕ) := by
  rw [show (68719476736 : ℕ) = 34359738368 + 34359738368 by norm_num, pow_add, sq_35, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_37 : G ^ 137438953472 = (5389647953254713623 : ℕ) := by
  rw [show (137438953472 : ℕ) = 68719476736 + 68719476736 by norm_num, pow_add, sq_36, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_38 : G ^ 274877906944 = (620801979418457277 : ℕ) := by
  rw [show (274877906944 : ℕ) = 137438953472 + 137438953472 by norm_num, pow_add, sq_37, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_39 : G ^ 549755813888 = (4471221369782898534 : ℕ) := by
  rw [show (549755813888 : ℕ) = 274877906944 + 274877906944 by norm_num, pow_add, sq_38, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_40 : G ^ 1099511627776 = (5548697309754248580 : ℕ) := by
  rw [show (1099511627776 : ℕ) = 549755813888 + 549755813888 by norm_num, pow_add, sq_39, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_41 : G ^ 2199023255552 = (1681774437831750514 : ℕ) := by
  rw [show (2199023255552 : ℕ) = 1099511627776 + 1099511627776 by norm_num, pow_add, sq_40, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_42 : G ^ 4398046511104 = (2731816753098449243 : ℕ) := by
  rw [show (4398046511104 : ℕ) = 2199023255552 + 2199023255552 by norm_num, pow_add, sq_41, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_43 : G ^ 8796093022208 = (500262275907788281 : ℕ) := by
  rw [show (8796093022208 : ℕ) = 4398046511104 + 4398046511104 by norm_num, pow_add, sq_42, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_44 : G ^ 17592186044416 = (2254465439899284784 : ℕ) := by
  rw [show (17592186044416 : ℕ) = 8796093022208 + 8796093022208 by norm_num, pow_add, sq_43, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_45 : G ^ 35184372088832 = (5502989668375537330 : ℕ) := by
  rw [show (35184372088832 : ℕ) = 17592186044416 + 17592186044416 by norm_num, pow_add, sq_44, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_46 : G ^ 70368744177664 = (831055136218542841 : ℕ) := by
  rw [show (70368744177664 : ℕ) = 35184372088832 + 35184372088832 by norm_num, pow_add, sq_45, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_47 : G ^ 140737488355328 = (2702124924232833914 : ℕ) := by
  rw [show (140737488355328 : ℕ) = 70368744177664 + 70368744177664 by norm_num, pow_add, sq_46, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_48 : G ^ 281474976710656 = (4640497420268474647 : ℕ) := by
  rw [show (281474976710656 : ℕ) = 140737488355328 + 140737488355328 by norm_num, pow_add, sq_47, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_49 : G ^ 562949953421312 = (2705828182718769618 : ℕ) := by
  rw [show (562949953421312 : ℕ) = 281474976710656 + 281474976710656 by norm_num, pow_add, sq_48, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_50 : G ^ 1125899906842624 = (2438527189427292007 : ℕ) := by
  rw [show (1125899906842624 : ℕ) = 562949953421312 + 562949953421312 by norm_num, pow_add, sq_49, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_51 : G ^ 2251799813685248 = (293435202836105615 : ℕ) := by
  rw [show (2251799813685248 : ℕ) = 1125899906842624 + 1125899906842624 by norm_num, pow_add, sq_50, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_52 : G ^ 4503599627370496 = (2466458882314287747 : ℕ) := by
  rw [show (4503599627370496 : ℕ) = 2251799813685248 + 2251799813685248 by norm_num, pow_add, sq_51, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_53 : G ^ 9007199254740992 = (4243918076738404676 : ℕ) := by
  rw [show (9007199254740992 : ℕ) = 4503599627370496 + 4503599627370496 by norm_num, pow_add, sq_52, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_54 : G ^ 18014398509481984 = (3958931099337345773 : ℕ) := by
  rw [show (18014398509481984 : ℕ) = 9007199254740992 + 9007199254740992 by norm_num, pow_add, sq_53, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_55 : G ^ 36028797018963968 = (2263734014938430797 : ℕ) := by
  rw [show (36028797018963968 : ℕ) = 18014398509481984 + 18014398509481984 by norm_num, pow_add, sq_54, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_56 : G ^ 72057594037927936 = (513652651991833339 : ℕ) := by
  rw [show (72057594037927936 : ℕ) = 36028797018963968 + 36028797018963968 by norm_num, pow_add, sq_55, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_57 : G ^ 144115188075855872 = (3681121151991352888 : ℕ) := by
  rw [show (144115188075855872 : ℕ) = 72057594037927936 + 72057594037927936 by norm_num, pow_add, sq_56, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_58 : G ^ 288230376151711744 = (5444073212366309908 : ℕ) := by
  rw [show (288230376151711744 : ℕ) = 144115188075855872 + 144115188075855872 by norm_num, pow_add, sq_57, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_59 : G ^ 576460752303423488 = (3374247139613433670 : ℕ) := by
  rw [show (576460752303423488 : ℕ) = 288230376151711744 + 288230376151711744 by norm_num, pow_add, sq_58, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_60 : G ^ 1152921504606846976 = (2652037898846833370 : ℕ) := by
  rw [show (1152921504606846976 : ℕ) = 576460752303423488 + 576460752303423488 by norm_num, pow_add, sq_59, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_61 : G ^ 2305843009213693952 = (3276038378919144124 : ℕ) := by
  rw [show (2305843009213693952 : ℕ) = 1152921504606846976 + 1152921504606846976 by norm_num, pow_add, sq_60, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma sq_62 : G ^ 4611686018427387904 = (1422937562541648851 : ℕ) := by
  rw [show (4611686018427387904 : ℕ) = 2305843009213693952 + 2305843009213693952 by norm_num, pow_add, sq_61, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_0 : G ^ 2 = (25 : ℕ) := sq_1
private lemma hpm1_1 : G ^ 6 = (15625 : ℕ) := by
  rw [show (6 : ℕ) = 2 + 4 by norm_num, pow_add, hpm1_0, sq_2, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_2 : G ^ 38 = (3313088486990059727 : ℕ) := by
  rw [show (38 : ℕ) = 6 + 32 by norm_num, pow_add, hpm1_1, sq_5, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_3 : G ^ 294 = (4636360556760581964 : ℕ) := by
  rw [show (294 : ℕ) = 38 + 256 by norm_num, pow_add, hpm1_2, sq_8, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_4 : G ^ 1318 = (3417635001073143809 : ℕ) := by
  rw [show (1318 : ℕ) = 294 + 1024 by norm_num, pow_add, hpm1_3, sq_10, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_5 : G ^ 9510 = (205934455752798217 : ℕ) := by
  rw [show (9510 : ℕ) = 1318 + 8192 by norm_num, pow_add, hpm1_4, sq_13, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_6 : G ^ 42278 = (516531458133692259 : ℕ) := by
  rw [show (42278 : ℕ) = 9510 + 32768 by norm_num, pow_add, hpm1_5, sq_15, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_7 : G ^ 107814 = (1424000895893379129 : ℕ) := by
  rw [show (107814 : ℕ) = 42278 + 65536 by norm_num, pow_add, hpm1_6, sq_16, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_8 : G ^ 238886 = (238320699328137224 : ℕ) := by
  rw [show (238886 : ℕ) = 107814 + 131072 by norm_num, pow_add, hpm1_7, sq_17, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_9 : G ^ 501030 = (5413772814025104103 : ℕ) := by
  rw [show (501030 : ℕ) = 238886 + 262144 by norm_num, pow_add, hpm1_8, sq_18, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_10 : G ^ 1025318 = (148751546538989566 : ℕ) := by
  rw [show (1025318 : ℕ) = 501030 + 524288 by norm_num, pow_add, hpm1_9, sq_19, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_11 : G ^ 2073894 = (335351959963401467 : ℕ) := by
  rw [show (2073894 : ℕ) = 1025318 + 1048576 by norm_num, pow_add, hpm1_10, sq_20, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_12 : G ^ 4171046 = (1896689953483651761 : ℕ) := by
  rw [show (4171046 : ℕ) = 2073894 + 2097152 by norm_num, pow_add, hpm1_11, sq_21, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_13 : G ^ 20948262 = (2396381844511039216 : ℕ) := by
  rw [show (20948262 : ℕ) = 4171046 + 16777216 by norm_num, pow_add, hpm1_12, sq_24, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_14 : G ^ 54502694 = (991275969624099097 : ℕ) := by
  rw [show (54502694 : ℕ) = 20948262 + 33554432 by norm_num, pow_add, hpm1_13, sq_25, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_15 : G ^ 1128244518 = (2418488066669825410 : ℕ) := by
  rw [show (1128244518 : ℕ) = 54502694 + 1073741824 by norm_num, pow_add, hpm1_14, sq_30, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_16 : G ^ 3275728166 = (568429721705557554 : ℕ) := by
  rw [show (3275728166 : ℕ) = 1128244518 + 2147483648 by norm_num, pow_add, hpm1_15, sq_31, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_17 : G ^ 11865662758 = (3674366439467607431 : ℕ) := by
  rw [show (11865662758 : ℕ) = 3275728166 + 8589934592 by norm_num, pow_add, hpm1_16, sq_33, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_18 : G ^ 29045531942 = (4254526381778920915 : ℕ) := by
  rw [show (29045531942 : ℕ) = 11865662758 + 17179869184 by norm_num, pow_add, hpm1_17, sq_34, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_19 : G ^ 97765008678 = (3786441777617446273 : ℕ) := by
  rw [show (97765008678 : ℕ) = 29045531942 + 68719476736 by norm_num, pow_add, hpm1_18, sq_36, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_20 : G ^ 372642915622 = (5181272458079077879 : ℕ) := by
  rw [show (372642915622 : ℕ) = 97765008678 + 274877906944 by norm_num, pow_add, hpm1_19, sq_38, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_21 : G ^ 1472154543398 = (997589747546220490 : ℕ) := by
  rw [show (1472154543398 : ℕ) = 372642915622 + 1099511627776 by norm_num, pow_add, hpm1_20, sq_40, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_22 : G ^ 3671177798950 = (3872587781243070559 : ℕ) := by
  rw [show (3671177798950 : ℕ) = 1472154543398 + 2199023255552 by norm_num, pow_add, hpm1_21, sq_41, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_23 : G ^ 12467270821158 = (4220311253338167511 : ℕ) := by
  rw [show (12467270821158 : ℕ) = 3671177798950 + 8796093022208 by norm_num, pow_add, hpm1_22, sq_43, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_24 : G ^ 82836014998822 = (4371729219162612039 : ℕ) := by
  rw [show (82836014998822 : ℕ) = 12467270821158 + 70368744177664 by norm_num, pow_add, hpm1_23, sq_46, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_25 : G ^ 223573503354150 = (5415511122877415656 : ℕ) := by
  rw [show (223573503354150 : ℕ) = 82836014998822 + 140737488355328 by norm_num, pow_add, hpm1_24, sq_47, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_26 : G ^ 2475373317039398 = (2514205293229932362 : ℕ) := by
  rw [show (2475373317039398 : ℕ) = 223573503354150 + 2251799813685248 by norm_num, pow_add, hpm1_25, sq_51, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_27 : G ^ 11482572571780390 = (1697604258182516169 : ℕ) := by
  rw [show (11482572571780390 : ℕ) = 2475373317039398 + 9007199254740992 by norm_num, pow_add, hpm1_26, sq_53, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_28 : G ^ 83540166609708326 = (3362781846058112036 : ℕ) := by
  rw [show (83540166609708326 : ℕ) = 11482572571780390 + 72057594037927936 by norm_num, pow_add, hpm1_27, sq_56, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_29 : G ^ 371770542761420070 = (2268562531249375437 : ℕ) := by
  rw [show (371770542761420070 : ℕ) = 83540166609708326 + 288230376151711744 by norm_num, pow_add, hpm1_28, sq_58, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_30 : G ^ 948231295064843558 = (3685331756731757925 : ℕ) := by
  rw [show (948231295064843558 : ℕ) = 371770542761420070 + 576460752303423488 by norm_num, pow_add, hpm1_29, sq_59, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_31 : G ^ 5559917313492231462 = (1 : ℕ) := by
  rw [show (5559917313492231462 : ℕ) = 948231295064843558 + 4611686018427387904 by norm_num, pow_add, hpm1_30, sq_62, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hpm1_final : G ^ 5559917313492231462 = (1 : ℕ) := hpm1_31
private lemma hq_0_0 : G ^ 1 = (5 : ℕ) := sq_0
private lemma hq_0_1 : G ^ 3 = (125 : ℕ) := by
  rw [show (3 : ℕ) = 1 + 2 by norm_num, pow_add, hq_0_0, sq_1, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_2 : G ^ 19 = (19073486328125 : ℕ) := by
  rw [show (19 : ℕ) = 3 + 16 by norm_num, pow_add, hq_0_1, sq_4, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_3 : G ^ 147 = (802690575726919530 : ℕ) := by
  rw [show (147 : ℕ) = 19 + 128 by norm_num, pow_add, hq_0_2, sq_7, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_4 : G ^ 659 = (2090463547812677672 : ℕ) := by
  rw [show (659 : ℕ) = 147 + 512 by norm_num, pow_add, hq_0_3, sq_9, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_5 : G ^ 4755 = (2548757851327475427 : ℕ) := by
  rw [show (4755 : ℕ) = 659 + 4096 by norm_num, pow_add, hq_0_4, sq_12, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_6 : G ^ 21139 = (1261038750586219405 : ℕ) := by
  rw [show (21139 : ℕ) = 4755 + 16384 by norm_num, pow_add, hq_0_5, sq_14, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_7 : G ^ 53907 = (2280399437818927899 : ℕ) := by
  rw [show (53907 : ℕ) = 21139 + 32768 by norm_num, pow_add, hq_0_6, sq_15, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_8 : G ^ 119443 = (5040888491697615069 : ℕ) := by
  rw [show (119443 : ℕ) = 53907 + 65536 by norm_num, pow_add, hq_0_7, sq_16, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_9 : G ^ 250515 = (4018497292384199708 : ℕ) := by
  rw [show (250515 : ℕ) = 119443 + 131072 by norm_num, pow_add, hq_0_8, sq_17, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_10 : G ^ 512659 = (1148567181262932878 : ℕ) := by
  rw [show (512659 : ℕ) = 250515 + 262144 by norm_num, pow_add, hq_0_9, sq_18, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_11 : G ^ 1036947 = (2599854899739035327 : ℕ) := by
  rw [show (1036947 : ℕ) = 512659 + 524288 by norm_num, pow_add, hq_0_10, sq_19, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_12 : G ^ 2085523 = (2838563061137693854 : ℕ) := by
  rw [show (2085523 : ℕ) = 1036947 + 1048576 by norm_num, pow_add, hq_0_11, sq_20, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_13 : G ^ 10474131 = (1622316790085949144 : ℕ) := by
  rw [show (10474131 : ℕ) = 2085523 + 8388608 by norm_num, pow_add, hq_0_12, sq_23, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_14 : G ^ 27251347 = (3550786544949364556 : ℕ) := by
  rw [show (27251347 : ℕ) = 10474131 + 16777216 by norm_num, pow_add, hq_0_13, sq_24, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_15 : G ^ 564122259 = (2857287765449380034 : ℕ) := by
  rw [show (564122259 : ℕ) = 27251347 + 536870912 by norm_num, pow_add, hq_0_14, sq_29, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_16 : G ^ 1637864083 = (1614296217113050432 : ℕ) := by
  rw [show (1637864083 : ℕ) = 564122259 + 1073741824 by norm_num, pow_add, hq_0_15, sq_30, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_17 : G ^ 5932831379 = (2983070946612700380 : ℕ) := by
  rw [show (5932831379 : ℕ) = 1637864083 + 4294967296 by norm_num, pow_add, hq_0_16, sq_32, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_18 : G ^ 14522765971 = (5430213859155412363 : ℕ) := by
  rw [show (14522765971 : ℕ) = 5932831379 + 8589934592 by norm_num, pow_add, hq_0_17, sq_33, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_19 : G ^ 48882504339 = (5495281001789486406 : ℕ) := by
  rw [show (48882504339 : ℕ) = 14522765971 + 34359738368 by norm_num, pow_add, hq_0_18, sq_35, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_20 : G ^ 186321457811 = (2589167014665065747 : ℕ) := by
  rw [show (186321457811 : ℕ) = 48882504339 + 137438953472 by norm_num, pow_add, hq_0_19, sq_37, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_21 : G ^ 736077271699 = (1157009724121824098 : ℕ) := by
  rw [show (736077271699 : ℕ) = 186321457811 + 549755813888 by norm_num, pow_add, hq_0_20, sq_39, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_22 : G ^ 1835588899475 = (717425079801229094 : ℕ) := by
  rw [show (1835588899475 : ℕ) = 736077271699 + 1099511627776 by norm_num, pow_add, hq_0_21, sq_40, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_23 : G ^ 6233635410579 = (5198578392888706748 : ℕ) := by
  rw [show (6233635410579 : ℕ) = 1835588899475 + 4398046511104 by norm_num, pow_add, hq_0_22, sq_42, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_24 : G ^ 41418007499411 = (5249938143924023642 : ℕ) := by
  rw [show (41418007499411 : ℕ) = 6233635410579 + 35184372088832 by norm_num, pow_add, hq_0_23, sq_45, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_25 : G ^ 111786751677075 = (5460205542548227359 : ℕ) := by
  rw [show (111786751677075 : ℕ) = 41418007499411 + 70368744177664 by norm_num, pow_add, hq_0_24, sq_46, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_26 : G ^ 1237686658519699 = (5442680489760098731 : ℕ) := by
  rw [show (1237686658519699 : ℕ) = 111786751677075 + 1125899906842624 by norm_num, pow_add, hq_0_25, sq_50, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_27 : G ^ 5741286285890195 = (5466444501698414473 : ℕ) := by
  rw [show (5741286285890195 : ℕ) = 1237686658519699 + 4503599627370496 by norm_num, pow_add, hq_0_26, sq_52, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_28 : G ^ 41770083304854163 = (2082330479439404209 : ℕ) := by
  rw [show (41770083304854163 : ℕ) = 5741286285890195 + 36028797018963968 by norm_num, pow_add, hq_0_27, sq_55, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_29 : G ^ 185885271380710035 = (1172086572858761900 : ℕ) := by
  rw [show (185885271380710035 : ℕ) = 41770083304854163 + 144115188075855872 by norm_num, pow_add, hq_0_28, sq_57, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_30 : G ^ 474115647532421779 = (2606197143199470011 : ℕ) := by
  rw [show (474115647532421779 : ℕ) = 185885271380710035 + 288230376151711744 by norm_num, pow_add, hq_0_29, sq_58, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_31 : G ^ 2779958656746115731 = (5559917313492231462 : ℕ) := by
  rw [show (2779958656746115731 : ℕ) = 474115647532421779 + 2305843009213693952 by norm_num, pow_add, hq_0_30, sq_61, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_0_final : G ^ 2779958656746115731 = (5559917313492231462 : ℕ) := hq_0_31
private lemma hne_0 : G ^ ((P - 1) / 2) ≠ 1 := by
  have : Fact (1 < P) := ⟨by norm_num [P]⟩
  rw [show (P - 1) / 2 = 2779958656746115731 by norm_num [P], hq_0_final]
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_one] at hv
  norm_num [P] at hv
private lemma hq_1_0 : G ^ 2 = (25 : ℕ) := sq_1
private lemma hq_1_1 : G ^ 34 = (3305667858868172692 : ℕ) := by
  rw [show (34 : ℕ) = 2 + 32 by norm_num, pow_add, hq_1_0, sq_5, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_2 : G ^ 98 = (4115584480495393017 : ℕ) := by
  rw [show (98 : ℕ) = 34 + 64 by norm_num, pow_add, hq_1_1, sq_6, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_3 : G ^ 1122 = (5301734207023047351 : ℕ) := by
  rw [show (1122 : ℕ) = 98 + 1024 by norm_num, pow_add, hq_1_2, sq_10, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_4 : G ^ 3170 = (5130522689239006466 : ℕ) := by
  rw [show (3170 : ℕ) = 1122 + 2048 by norm_num, pow_add, hq_1_3, sq_11, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_5 : G ^ 35938 = (2736913172599924675 : ℕ) := by
  rw [show (35938 : ℕ) = 3170 + 32768 by norm_num, pow_add, hq_1_4, sq_15, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_6 : G ^ 167010 = (4116349872861152101 : ℕ) := by
  rw [show (167010 : ℕ) = 35938 + 131072 by norm_num, pow_add, hq_1_5, sq_17, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_7 : G ^ 691298 = (2656626452373626240 : ℕ) := by
  rw [show (691298 : ℕ) = 167010 + 524288 by norm_num, pow_add, hq_1_6, sq_19, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_8 : G ^ 2788450 = (3767832647859850705 : ℕ) := by
  rw [show (2788450 : ℕ) = 691298 + 2097152 by norm_num, pow_add, hq_1_7, sq_21, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_9 : G ^ 6982754 = (3155381123873951674 : ℕ) := by
  rw [show (6982754 : ℕ) = 2788450 + 4194304 by norm_num, pow_add, hq_1_8, sq_22, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_10 : G ^ 40537186 = (761078984342117285 : ℕ) := by
  rw [show (40537186 : ℕ) = 6982754 + 33554432 by norm_num, pow_add, hq_1_9, sq_25, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_11 : G ^ 107646050 = (1817271280792609436 : ℕ) := by
  rw [show (107646050 : ℕ) = 40537186 + 67108864 by norm_num, pow_add, hq_1_10, sq_26, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_12 : G ^ 376081506 = (3452273087292965252 : ℕ) := by
  rw [show (376081506 : ℕ) = 107646050 + 268435456 by norm_num, pow_add, hq_1_11, sq_28, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_13 : G ^ 2523565154 = (117604785862849463 : ℕ) := by
  rw [show (2523565154 : ℕ) = 376081506 + 2147483648 by norm_num, pow_add, hq_1_12, sq_31, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_14 : G ^ 6818532450 = (3915493336118962637 : ℕ) := by
  rw [show (6818532450 : ℕ) = 2523565154 + 4294967296 by norm_num, pow_add, hq_1_13, sq_32, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_15 : G ^ 15408467042 = (2576286409662607973 : ℕ) := by
  rw [show (15408467042 : ℕ) = 6818532450 + 8589934592 by norm_num, pow_add, hq_1_14, sq_33, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_16 : G ^ 32588336226 = (2279494926529495376 : ℕ) := by
  rw [show (32588336226 : ℕ) = 15408467042 + 17179869184 by norm_num, pow_add, hq_1_15, sq_34, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_17 : G ^ 307466243170 = (1355027491742399332 : ℕ) := by
  rw [show (307466243170 : ℕ) = 32588336226 + 274877906944 by norm_num, pow_add, hq_1_16, sq_38, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_18 : G ^ 857222057058 = (4195587424181996624 : ℕ) := by
  rw [show (857222057058 : ℕ) = 307466243170 + 549755813888 by norm_num, pow_add, hq_1_17, sq_39, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_19 : G ^ 1956733684834 = (932145470725279355 : ℕ) := by
  rw [show (1956733684834 : ℕ) = 857222057058 + 1099511627776 by norm_num, pow_add, hq_1_18, sq_40, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_20 : G ^ 4155756940386 = (4867011429602928391 : ℕ) := by
  rw [show (4155756940386 : ℕ) = 1956733684834 + 2199023255552 by norm_num, pow_add, hq_1_19, sq_41, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_21 : G ^ 74524501118050 = (3741952414246692846 : ℕ) := by
  rw [show (74524501118050 : ℕ) = 4155756940386 + 70368744177664 by norm_num, pow_add, hq_1_20, sq_46, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_22 : G ^ 2326324314803298 = (752175145812666581 : ℕ) := by
  rw [show (2326324314803298 : ℕ) = 74524501118050 + 2251799813685248 by norm_num, pow_add, hq_1_21, sq_51, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_23 : G ^ 6829923942173794 = (1239688627093356837 : ℕ) := by
  rw [show (6829923942173794 : ℕ) = 2326324314803298 + 4503599627370496 by norm_num, pow_add, hq_1_22, sq_52, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_24 : G ^ 15837123196914786 = (2604605981587648219 : ℕ) := by
  rw [show (15837123196914786 : ℕ) = 6829923942173794 + 9007199254740992 by norm_num, pow_add, hq_1_23, sq_53, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_25 : G ^ 51865920215878754 = (591509190202066670 : ℕ) := by
  rw [show (51865920215878754 : ℕ) = 15837123196914786 + 36028797018963968 by norm_num, pow_add, hq_1_24, sq_55, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_26 : G ^ 123923514253806690 = (4382121480590381103 : ℕ) := by
  rw [show (123923514253806690 : ℕ) = 51865920215878754 + 72057594037927936 by norm_num, pow_add, hq_1_25, sq_56, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_27 : G ^ 700384266557230178 = (5221416050824269888 : ℕ) := by
  rw [show (700384266557230178 : ℕ) = 123923514253806690 + 576460752303423488 by norm_num, pow_add, hq_1_26, sq_59, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_28 : G ^ 1853305771164077154 = (5452491636899936284 : ℕ) := by
  rw [show (1853305771164077154 : ℕ) = 700384266557230178 + 1152921504606846976 by norm_num, pow_add, hq_1_27, sq_60, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_1_final : G ^ 1853305771164077154 = (5452491636899936284 : ℕ) := hq_1_28
private lemma hne_1 : G ^ ((P - 1) / 3) ≠ 1 := by
  have : Fact (1 < P) := ⟨by norm_num [P]⟩
  rw [show (P - 1) / 3 = 1853305771164077154 by norm_num [P], hq_1_final]
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_one] at hv
  norm_num [P] at hv
private lemma hq_2_0 : G ^ 2 = (25 : ℕ) := sq_1
private lemma hq_2_1 : G ^ 6 = (15625 : ℕ) := by
  rw [show (6 : ℕ) = 2 + 4 by norm_num, pow_add, hq_2_0, sq_2, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_2 : G ^ 70 = (4343289010155057379 : ℕ) := by
  rw [show (70 : ℕ) = 6 + 64 by norm_num, pow_add, hq_2_1, sq_6, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_3 : G ^ 198 = (3059083328270485242 : ℕ) := by
  rw [show (198 : ℕ) = 70 + 128 by norm_num, pow_add, hq_2_2, sq_7, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_4 : G ^ 2246 = (2782519781535695983 : ℕ) := by
  rw [show (2246 : ℕ) = 198 + 2048 by norm_num, pow_add, hq_2_3, sq_11, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_5 : G ^ 6342 = (3564630989895960681 : ℕ) := by
  rw [show (6342 : ℕ) = 2246 + 4096 by norm_num, pow_add, hq_2_4, sq_12, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_6 : G ^ 137414 = (3259085510141629606 : ℕ) := by
  rw [show (137414 : ℕ) = 6342 + 131072 by norm_num, pow_add, hq_2_5, sq_17, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_7 : G ^ 399558 = (3070654160088792526 : ℕ) := by
  rw [show (399558 : ℕ) = 137414 + 262144 by norm_num, pow_add, hq_2_6, sq_18, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_8 : G ^ 923846 = (1135105586217111144 : ℕ) := by
  rw [show (923846 : ℕ) = 399558 + 524288 by norm_num, pow_add, hq_2_7, sq_19, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_9 : G ^ 1972422 = (3609729782136799980 : ℕ) := by
  rw [show (1972422 : ℕ) = 923846 + 1048576 by norm_num, pow_add, hq_2_8, sq_20, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_10 : G ^ 6166726 = (5060309718853678050 : ℕ) := by
  rw [show (6166726 : ℕ) = 1972422 + 4194304 by norm_num, pow_add, hq_2_9, sq_22, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_11 : G ^ 22943942 = (4744899514447572602 : ℕ) := by
  rw [show (22943942 : ℕ) = 6166726 + 16777216 by norm_num, pow_add, hq_2_10, sq_24, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_12 : G ^ 90052806 = (2501260015164366525 : ℕ) := by
  rw [show (90052806 : ℕ) = 22943942 + 67108864 by norm_num, pow_add, hq_2_11, sq_26, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_13 : G ^ 224270534 = (3908562360250867043 : ℕ) := by
  rw [show (224270534 : ℕ) = 90052806 + 134217728 by norm_num, pow_add, hq_2_12, sq_27, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_14 : G ^ 761141446 = (590342875145247025 : ℕ) := by
  rw [show (761141446 : ℕ) = 224270534 + 536870912 by norm_num, pow_add, hq_2_13, sq_29, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_15 : G ^ 1834883270 = (1172347522375711454 : ℕ) := by
  rw [show (1834883270 : ℕ) = 761141446 + 1073741824 by norm_num, pow_add, hq_2_14, sq_30, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_16 : G ^ 3982366918 = (3026279997799862837 : ℕ) := by
  rw [show (3982366918 : ℕ) = 1834883270 + 2147483648 by norm_num, pow_add, hq_2_15, sq_31, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_17 : G ^ 8277334214 = (1398951827369552239 : ℕ) := by
  rw [show (8277334214 : ℕ) = 3982366918 + 4294967296 by norm_num, pow_add, hq_2_16, sq_32, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_18 : G ^ 16867268806 = (1837765968328537303 : ℕ) := by
  rw [show (16867268806 : ℕ) = 8277334214 + 8589934592 by norm_num, pow_add, hq_2_17, sq_33, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_19 : G ^ 34047137990 = (3961492874632758973 : ℕ) := by
  rw [show (34047137990 : ℕ) = 16867268806 + 17179869184 by norm_num, pow_add, hq_2_18, sq_34, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_20 : G ^ 102766614726 = (5018080531634907374 : ℕ) := by
  rw [show (102766614726 : ℕ) = 34047137990 + 68719476736 by norm_num, pow_add, hq_2_19, sq_36, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_21 : G ^ 377644521670 = (961163553400602765 : ℕ) := by
  rw [show (377644521670 : ℕ) = 102766614726 + 274877906944 by norm_num, pow_add, hq_2_20, sq_38, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_22 : G ^ 927400335558 = (3720669987805679724 : ℕ) := by
  rw [show (927400335558 : ℕ) = 377644521670 + 549755813888 by norm_num, pow_add, hq_2_21, sq_39, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_23 : G ^ 2026911963334 = (1647094158550432296 : ℕ) := by
  rw [show (2026911963334 : ℕ) = 927400335558 + 1099511627776 by norm_num, pow_add, hq_2_22, sq_40, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_24 : G ^ 6424958474438 = (3491470366980142296 : ℕ) := by
  rw [show (6424958474438 : ℕ) = 2026911963334 + 4398046511104 by norm_num, pow_add, hq_2_23, sq_42, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_25 : G ^ 15221051496646 = (2923565502258242849 : ℕ) := by
  rw [show (15221051496646 : ℕ) = 6424958474438 + 8796093022208 by norm_num, pow_add, hq_2_24, sq_43, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_26 : G ^ 50405423585478 = (1089857778474386445 : ℕ) := by
  rw [show (50405423585478 : ℕ) = 15221051496646 + 35184372088832 by norm_num, pow_add, hq_2_25, sq_45, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_27 : G ^ 120774167763142 = (1656217491422350345 : ℕ) := by
  rw [show (120774167763142 : ℕ) = 50405423585478 + 70368744177664 by norm_num, pow_add, hq_2_26, sq_46, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_28 : G ^ 261511656118470 = (4270099049801591462 : ℕ) := by
  rw [show (261511656118470 : ℕ) = 120774167763142 + 140737488355328 by norm_num, pow_add, hq_2_27, sq_47, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_29 : G ^ 542986632829126 = (294065195544902881 : ℕ) := by
  rw [show (542986632829126 : ℕ) = 261511656118470 + 281474976710656 by norm_num, pow_add, hq_2_28, sq_48, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_30 : G ^ 2794786446514374 = (1332029603348345422 : ℕ) := by
  rw [show (2794786446514374 : ℕ) = 542986632829126 + 2251799813685248 by norm_num, pow_add, hq_2_29, sq_51, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_31 : G ^ 38823583465478342 = (1509321448912574484 : ℕ) := by
  rw [show (38823583465478342 : ℕ) = 2794786446514374 + 36028797018963968 by norm_num, pow_add, hq_2_30, sq_55, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_32 : G ^ 327053959617190086 = (4869482459139269639 : ℕ) := by
  rw [show (327053959617190086 : ℕ) = 38823583465478342 + 288230376151711744 by norm_num, pow_add, hq_2_31, sq_58, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_2_final : G ^ 327053959617190086 = (4869482459139269639 : ℕ) := hq_2_32
private lemma hne_2 : G ^ ((P - 1) / 17) ≠ 1 := by
  have : Fact (1 < P) := ⟨by norm_num [P]⟩
  rw [show (P - 1) / 17 = 327053959617190086 by norm_num [P], hq_2_final]
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_one] at hv
  norm_num [P] at hv
private lemma hq_3_0 : G ^ 2 = (25 : ℕ) := sq_1
private lemma hq_3_1 : G ^ 18 = (3814697265625 : ℕ) := by
  rw [show (18 : ℕ) = 2 + 16 by norm_num, pow_add, hq_3_0, sq_4, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_2 : G ^ 50 = (4327641419598683968 : ℕ) := by
  rw [show (50 : ℕ) = 18 + 32 by norm_num, pow_add, hq_3_1, sq_5, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_3 : G ^ 114 = (3552629390528146698 : ℕ) := by
  rw [show (114 : ℕ) = 50 + 64 by norm_num, pow_add, hq_3_2, sq_6, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_4 : G ^ 242 = (1856997971616727357 : ℕ) := by
  rw [show (242 : ℕ) = 114 + 128 by norm_num, pow_add, hq_3_3, sq_7, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_5 : G ^ 16626 = (2717627007295430708 : ℕ) := by
  rw [show (16626 : ℕ) = 242 + 16384 by norm_num, pow_add, hq_3_4, sq_14, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_6 : G ^ 49394 = (1840088953172328812 : ℕ) := by
  rw [show (49394 : ℕ) = 16626 + 32768 by norm_num, pow_add, hq_3_5, sq_15, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_7 : G ^ 114930 = (5246322964885761378 : ℕ) := by
  rw [show (114930 : ℕ) = 49394 + 65536 by norm_num, pow_add, hq_3_6, sq_16, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_8 : G ^ 377074 = (4202315634739964129 : ℕ) := by
  rw [show (377074 : ℕ) = 114930 + 262144 by norm_num, pow_add, hq_3_7, sq_18, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_9 : G ^ 901362 = (27981263190460931 : ℕ) := by
  rw [show (901362 : ℕ) = 377074 + 524288 by norm_num, pow_add, hq_3_8, sq_19, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_10 : G ^ 9289970 = (3013167148046988766 : ℕ) := by
  rw [show (9289970 : ℕ) = 901362 + 8388608 by norm_num, pow_add, hq_3_9, sq_23, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_11 : G ^ 143507698 = (5104973709717535511 : ℕ) := by
  rw [show (143507698 : ℕ) = 9289970 + 134217728 by norm_num, pow_add, hq_3_10, sq_27, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_12 : G ^ 411943154 = (4083487176406411845 : ℕ) := by
  rw [show (411943154 : ℕ) = 143507698 + 268435456 by norm_num, pow_add, hq_3_11, sq_28, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_13 : G ^ 2559426802 = (1072417326294543778 : ℕ) := by
  rw [show (2559426802 : ℕ) = 411943154 + 2147483648 by norm_num, pow_add, hq_3_12, sq_31, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_14 : G ^ 6854394098 = (254085818631068516 : ℕ) := by
  rw [show (6854394098 : ℕ) = 2559426802 + 4294967296 by norm_num, pow_add, hq_3_13, sq_32, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_15 : G ^ 24034263282 = (4331737105187129546 : ℕ) := by
  rw [show (24034263282 : ℕ) = 6854394098 + 17179869184 by norm_num, pow_add, hq_3_14, sq_34, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_16 : G ^ 1123545891058 = (1025991547569004367 : ℕ) := by
  rw [show (1123545891058 : ℕ) = 24034263282 + 1099511627776 by norm_num, pow_add, hq_3_15, sq_40, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_17 : G ^ 3322569146610 = (3611244043882303712 : ℕ) := by
  rw [show (3322569146610 : ℕ) = 1123545891058 + 2199023255552 by norm_num, pow_add, hq_3_16, sq_41, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_18 : G ^ 12118662168818 = (1191472046758228784 : ℕ) := by
  rw [show (12118662168818 : ℕ) = 3322569146610 + 8796093022208 by norm_num, pow_add, hq_3_17, sq_43, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_19 : G ^ 29710848213234 = (3963299015090665924 : ℕ) := by
  rw [show (29710848213234 : ℕ) = 12118662168818 + 17592186044416 by norm_num, pow_add, hq_3_18, sq_44, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_20 : G ^ 170448336568562 = (1054210571545077742 : ℕ) := by
  rw [show (170448336568562 : ℕ) = 29710848213234 + 140737488355328 by norm_num, pow_add, hq_3_19, sq_47, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_21 : G ^ 2422248150253810 = (1213481040282190962 : ℕ) := by
  rw [show (2422248150253810 : ℕ) = 170448336568562 + 2251799813685248 by norm_num, pow_add, hq_3_20, sq_51, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_22 : G ^ 6925847777624306 = (3909056456351596637 : ℕ) := by
  rw [show (6925847777624306 : ℕ) = 2422248150253810 + 4503599627370496 by norm_num, pow_add, hq_3_21, sq_52, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_23 : G ^ 15933047032365298 = (2124533833852322469 : ℕ) := by
  rw [show (15933047032365298 : ℕ) = 6925847777624306 + 9007199254740992 by norm_num, pow_add, hq_3_22, sq_53, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_24 : G ^ 51961844051329266 = (4736188441301785975 : ℕ) := by
  rw [show (51961844051329266 : ℕ) = 15933047032365298 + 36028797018963968 by norm_num, pow_add, hq_3_23, sq_55, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_3_final : G ^ 51961844051329266 = (4736188441301785975 : ℕ) := hq_3_24
private lemma hne_3 : G ^ ((P - 1) / 107) ≠ 1 := by
  have : Fact (1 < P) := ⟨by norm_num [P]⟩
  rw [show (P - 1) / 107 = 51961844051329266 by norm_num [P], hq_3_final]
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_one] at hv
  norm_num [P] at hv
private lemma hq_4_0 : G ^ 2 = (25 : ℕ) := sq_1
private lemma hq_4_1 : G ^ 6 = (15625 : ℕ) := by
  rw [show (6 : ℕ) = 2 + 4 by norm_num, pow_add, hq_4_0, sq_2, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_2 : G ^ 14 = (6103515625 : ℕ) := by
  rw [show (14 : ℕ) = 6 + 8 by norm_num, pow_add, hq_4_1, sq_3, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_3 : G ^ 78 = (5181131605334431814 : ℕ) := by
  rw [show (78 : ℕ) = 14 + 64 by norm_num, pow_add, hq_4_2, sq_6, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_4 : G ^ 2126 = (1677568623873295440 : ℕ) := by
  rw [show (2126 : ℕ) = 78 + 2048 by norm_num, pow_add, hq_4_3, sq_11, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_5 : G ^ 6222 = (5101305992932029071 : ℕ) := by
  rw [show (6222 : ℕ) = 2126 + 4096 by norm_num, pow_add, hq_4_4, sq_12, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_6 : G ^ 22606 = (86897830654911975 : ℕ) := by
  rw [show (22606 : ℕ) = 6222 + 16384 by norm_num, pow_add, hq_4_5, sq_14, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_7 : G ^ 55374 = (560213449691124029 : ℕ) := by
  rw [show (55374 : ℕ) = 22606 + 32768 by norm_num, pow_add, hq_4_6, sq_15, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_8 : G ^ 1103950 = (3738762408492104839 : ℕ) := by
  rw [show (1103950 : ℕ) = 55374 + 1048576 by norm_num, pow_add, hq_4_7, sq_20, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_9 : G ^ 3201102 = (1088463997607186615 : ℕ) := by
  rw [show (3201102 : ℕ) = 1103950 + 2097152 by norm_num, pow_add, hq_4_8, sq_21, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_10 : G ^ 7395406 = (2299815213157356762 : ℕ) := by
  rw [show (7395406 : ℕ) = 3201102 + 4194304 by norm_num, pow_add, hq_4_9, sq_22, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_11 : G ^ 15784014 = (833636159370427713 : ℕ) := by
  rw [show (15784014 : ℕ) = 7395406 + 8388608 by norm_num, pow_add, hq_4_10, sq_23, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_12 : G ^ 32561230 = (5234105697111418773 : ℕ) := by
  rw [show (32561230 : ℕ) = 15784014 + 16777216 by norm_num, pow_add, hq_4_11, sq_24, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_13 : G ^ 99670094 = (3657804216514014717 : ℕ) := by
  rw [show (99670094 : ℕ) = 32561230 + 67108864 by norm_num, pow_add, hq_4_12, sq_26, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_14 : G ^ 1173411918 = (3959737089672331052 : ℕ) := by
  rw [show (1173411918 : ℕ) = 99670094 + 1073741824 by norm_num, pow_add, hq_4_13, sq_30, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_15 : G ^ 3320895566 = (4326246093251880907 : ℕ) := by
  rw [show (3320895566 : ℕ) = 1173411918 + 2147483648 by norm_num, pow_add, hq_4_14, sq_31, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_16 : G ^ 7615862862 = (4203597031203052067 : ℕ) := by
  rw [show (7615862862 : ℕ) = 3320895566 + 4294967296 by norm_num, pow_add, hq_4_15, sq_32, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_17 : G ^ 16205797454 = (4873815937016929649 : ℕ) := by
  rw [show (16205797454 : ℕ) = 7615862862 + 8589934592 by norm_num, pow_add, hq_4_16, sq_33, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_18 : G ^ 50565535822 = (38509705084040844 : ℕ) := by
  rw [show (50565535822 : ℕ) = 16205797454 + 34359738368 by norm_num, pow_add, hq_4_17, sq_35, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_19 : G ^ 188004489294 = (3388646847873149041 : ℕ) := by
  rw [show (188004489294 : ℕ) = 50565535822 + 137438953472 by norm_num, pow_add, hq_4_18, sq_37, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_20 : G ^ 462882396238 = (3242757848691324478 : ℕ) := by
  rw [show (462882396238 : ℕ) = 188004489294 + 274877906944 by norm_num, pow_add, hq_4_19, sq_38, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_21 : G ^ 1012638210126 = (4353147809918274893 : ℕ) := by
  rw [show (1012638210126 : ℕ) = 462882396238 + 549755813888 by norm_num, pow_add, hq_4_20, sq_39, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_22 : G ^ 2112149837902 = (2892129326357839552 : ℕ) := by
  rw [show (2112149837902 : ℕ) = 1012638210126 + 1099511627776 by norm_num, pow_add, hq_4_21, sq_40, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_23 : G ^ 4311173093454 = (2605765154205571922 : ℕ) := by
  rw [show (4311173093454 : ℕ) = 2112149837902 + 2199023255552 by norm_num, pow_add, hq_4_22, sq_41, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_4_final : G ^ 4311173093454 = (2605765154205571922 : ℕ) := hq_4_23
private lemma hne_4 : G ^ ((P - 1) / 1289653) ≠ 1 := by
  have : Fact (1 < P) := ⟨by norm_num [P]⟩
  rw [show (P - 1) / 1289653 = 4311173093454 by norm_num [P], hq_4_final]
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_one] at hv
  norm_num [P] at hv
private lemma hq_5_0 : G ^ 2 = (25 : ℕ) := sq_1
private lemma hq_5_1 : G ^ 6 = (15625 : ℕ) := by
  rw [show (6 : ℕ) = 2 + 4 by norm_num, pow_add, hq_5_0, sq_2, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_2 : G ^ 14 = (6103515625 : ℕ) := by
  rw [show (14 : ℕ) = 6 + 8 by norm_num, pow_add, hq_5_1, sq_3, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_3 : G ^ 30 = (2816383262275861304 : ℕ) := by
  rw [show (30 : ℕ) = 14 + 16 by norm_num, pow_add, hq_5_2, sq_4, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_4 : G ^ 158 = (375124455413073181 : ℕ) := by
  rw [show (158 : ℕ) = 30 + 128 by norm_num, pow_add, hq_5_3, sq_7, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_5 : G ^ 414 = (5063069768454519187 : ℕ) := by
  rw [show (414 : ℕ) = 158 + 256 by norm_num, pow_add, hq_5_4, sq_8, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_6 : G ^ 926 = (1928892218456265815 : ℕ) := by
  rw [show (926 : ℕ) = 414 + 512 by norm_num, pow_add, hq_5_5, sq_9, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_7 : G ^ 2974 = (1114700192038236758 : ℕ) := by
  rw [show (2974 : ℕ) = 926 + 2048 by norm_num, pow_add, hq_5_6, sq_11, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_8 : G ^ 7070 = (3287408847866919470 : ℕ) := by
  rw [show (7070 : ℕ) = 2974 + 4096 by norm_num, pow_add, hq_5_7, sq_12, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_9 : G ^ 23454 = (967140211829160105 : ℕ) := by
  rw [show (23454 : ℕ) = 7070 + 16384 by norm_num, pow_add, hq_5_8, sq_14, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_10 : G ^ 56222 = (2385377764094639614 : ℕ) := by
  rw [show (56222 : ℕ) = 23454 + 32768 by norm_num, pow_add, hq_5_9, sq_15, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_11 : G ^ 187294 = (3537381192744233319 : ℕ) := by
  rw [show (187294 : ℕ) = 56222 + 131072 by norm_num, pow_add, hq_5_10, sq_17, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_12 : G ^ 711582 = (2937425665569860772 : ℕ) := by
  rw [show (711582 : ℕ) = 187294 + 524288 by norm_num, pow_add, hq_5_11, sq_19, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_13 : G ^ 1760158 = (4673392997448514526 : ℕ) := by
  rw [show (1760158 : ℕ) = 711582 + 1048576 by norm_num, pow_add, hq_5_12, sq_20, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_14 : G ^ 5954462 = (4687094111026900076 : ℕ) := by
  rw [show (5954462 : ℕ) = 1760158 + 4194304 by norm_num, pow_add, hq_5_13, sq_22, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_15 : G ^ 14343070 = (464167477290526464 : ℕ) := by
  rw [show (14343070 : ℕ) = 5954462 + 8388608 by norm_num, pow_add, hq_5_14, sq_23, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_16 : G ^ 81451934 = (5507431396502525202 : ℕ) := by
  rw [show (81451934 : ℕ) = 14343070 + 67108864 by norm_num, pow_add, hq_5_15, sq_26, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_17 : G ^ 349887390 = (750612982962914301 : ℕ) := by
  rw [show (349887390 : ℕ) = 81451934 + 268435456 by norm_num, pow_add, hq_5_16, sq_28, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_18 : G ^ 1423629214 = (1093480329862489900 : ℕ) := by
  rw [show (1423629214 : ℕ) = 349887390 + 1073741824 by norm_num, pow_add, hq_5_17, sq_30, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_19 : G ^ 3571112862 = (1358967339973330993 : ℕ) := by
  rw [show (3571112862 : ℕ) = 1423629214 + 2147483648 by norm_num, pow_add, hq_5_18, sq_31, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_20 : G ^ 7866080158 = (4655274721737331583 : ℕ) := by
  rw [show (7866080158 : ℕ) = 3571112862 + 4294967296 by norm_num, pow_add, hq_5_19, sq_32, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_21 : G ^ 42225818526 = (2536347164223085232 : ℕ) := by
  rw [show (42225818526 : ℕ) = 7866080158 + 34359738368 by norm_num, pow_add, hq_5_20, sq_35, ← Nat.cast_mul, ← ZMod.natCast_mod]; try norm_num [P]
private lemma hq_5_final : G ^ 42225818526 = (2536347164223085232 : ℕ) := hq_5_21
private lemma hne_5 : G ^ ((P - 1) / 131671037) ≠ 1 := by
  have : Fact (1 < P) := ⟨by norm_num [P]⟩
  rw [show (P - 1) / 131671037 = 42225818526 by norm_num [P], hq_5_final]
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_one] at hv
  norm_num [P] at hv
private lemma pm1_fac : P - 1 = (2 * (3 ^ 2 * (17 * (107 * (1289653 * 131671037))))) := by norm_num [P]
private lemma hp_q_0 : Nat.Prime 2 := by norm_num
private lemma hp_q_1 : Nat.Prime 3 := by norm_num
private lemma hp_q_2 : Nat.Prime 17 := by norm_num
private lemma hp_q_3 : Nat.Prime 107 := by norm_num
private lemma hp_q_4 : Nat.Prime 1289653 := by norm_num
private lemma hp_q_5 : Nat.Prime 131671037 := by norm_num
lemma prime_11_18 : Nat.Prime 5559917313492231463 := by
  refine lucas_primality P G ?_ ?_
  · rw [show P - 1 = 5559917313492231462 by norm_num [P], hpm1_final]; try simp
  · intro q hqp hqd
    rw [pm1_fac] at hqd
    rcases hqp.dvd_mul.mp hqd with hdcur | hqd
    · have heq : q = 2 := ((hp_q_0.dvd_iff_eq hqp.ne_one).mp hdcur).symm
      subst heq; exact hne_0
    ·
      rcases hqp.dvd_mul.mp hqd with hdcur | hqd
      · have hd1 : q ∣ 3 := hqp.dvd_of_dvd_pow hdcur
        have heq : q = 3 := ((hp_q_1.dvd_iff_eq hqp.ne_one).mp hd1).symm
        subst heq; exact hne_1
      ·
        rcases hqp.dvd_mul.mp hqd with hdcur | hqd
        · have heq : q = 17 := ((hp_q_2.dvd_iff_eq hqp.ne_one).mp hdcur).symm
          subst heq; exact hne_2
        ·
          rcases hqp.dvd_mul.mp hqd with hdcur | hqd
          · have heq : q = 107 := ((hp_q_3.dvd_iff_eq hqp.ne_one).mp hdcur).symm
            subst heq; exact hne_3
          ·
            rcases hqp.dvd_mul.mp hqd with hdcur | hqd
            · have heq : q = 1289653 := ((hp_q_4.dvd_iff_eq hqp.ne_one).mp hdcur).symm
              subst heq; exact hne_4
            ·
              have heq : q = 131671037 := ((hp_q_5.dvd_iff_eq hqp.ne_one).mp hqd).symm
              subst heq; exact hne_5
end Lucas11

set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_oeis_a084745_R1.H1 := by
  intro n hhi hlo
  by_cases _hm_2_21 : n ≤ 11
  ·
    have _hlo : 2 ≤ n := by omega
    have _hhi : n ≤ 11 := by omega
    interval_cases n
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · refine ⟨18, by norm_num, ?_⟩; rw [show 11 ^ 18 - 18 = 5559917313492231463 by norm_num]; exact Lucas11.prime_11_18
  ·
    have _hlo : 12 ≤ n := by omega
    have _hhi : n ≤ 21 := by omega
    interval_cases n
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨6, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
