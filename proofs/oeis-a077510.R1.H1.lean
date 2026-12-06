import OMAReductions.R_oeis_a077510_R1

namespace A077510P
lemma pc6 : Nat.primeCounting 6 = 3 := by decide
lemma pc7 : Nat.primeCounting 7 = 4 := by decide
lemma pc23 : Nat.primeCounting 23 = 9 := by decide
lemma pc47 : Nat.primeCounting 47 = 15 := by decide
end A077510P

theorem OMA.solution : OMA.R_oeis_a077510_R1.H1 := by
  intro k hhi hlo
  by_cases _hm_6_300 : k ≤ 153
  ·
    by_cases _hm_6_153 : k ≤ 79
    ·
      by_cases _hm_6_79 : k ≤ 42
      ·
        by_cases _hm_6_42 : k ≤ 24
        ·
          have _hlo : 6 ≤ k := by omega
          have _hhi : k ≤ 24 := by omega
          interval_cases k
          · exact ⟨7, by norm_num, by decide, by have h := A077510P.pc6; omega⟩
          · exact ⟨11, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 7 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨11, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 8 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨11, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 9 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨11, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 10 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨13, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 11 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨13, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 12 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨17, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 13 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨17, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 14 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨17, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 15 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨17, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 16 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨19, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 17 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨19, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 18 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨23, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 19 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨23, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 20 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨23, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 21 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨23, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 7 ≤ 22 by decide); have h0 := A077510P.pc7; omega⟩
          · exact ⟨29, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 23 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨29, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 24 by decide); have h0 := A077510P.pc23; omega⟩
        ·
          have _hlo : 25 ≤ k := by omega
          have _hhi : k ≤ 42 := by omega
          interval_cases k
          · exact ⟨29, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 25 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨29, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 26 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨29, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 27 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨29, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 28 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨31, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 29 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨31, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 30 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨37, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 31 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨37, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 32 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨37, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 33 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨37, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 34 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨37, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 35 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨37, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 36 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨41, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 37 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨41, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 38 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨41, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 39 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨41, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 40 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨43, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 41 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨43, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 42 by decide); have h0 := A077510P.pc23; omega⟩
      ·
        by_cases _hm_43_79 : k ≤ 61
        ·
          have _hlo : 43 ≤ k := by omega
          have _hhi : k ≤ 61 := by omega
          interval_cases k
          · exact ⟨47, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 43 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨47, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 44 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨47, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 45 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨47, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 23 ≤ 46 by decide); have h0 := A077510P.pc23; omega⟩
          · exact ⟨53, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 47 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨53, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 48 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨53, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 49 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨53, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 50 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨53, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 51 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨53, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 52 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨59, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 53 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨59, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 54 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨59, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 55 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨59, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 56 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨59, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 57 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨59, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 58 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨61, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 59 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨61, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 60 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨67, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 61 by decide); have h0 := A077510P.pc47; omega⟩
        ·
          have _hlo : 62 ≤ k := by omega
          have _hhi : k ≤ 79 := by omega
          interval_cases k
          · exact ⟨67, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 62 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨67, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 63 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨67, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 64 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨67, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 65 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨67, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 66 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨71, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 67 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨71, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 68 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨71, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 69 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨71, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 70 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨73, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 71 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨73, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 72 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨79, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 73 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨79, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 74 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨79, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 75 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨79, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 76 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨79, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 77 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨79, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 78 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨83, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 79 by decide); have h0 := A077510P.pc47; omega⟩
    ·
      by_cases _hm_80_153 : k ≤ 116
      ·
        by_cases _hm_80_116 : k ≤ 98
        ·
          have _hlo : 80 ≤ k := by omega
          have _hhi : k ≤ 98 := by omega
          interval_cases k
          · exact ⟨83, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 80 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨83, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 81 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨83, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 82 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨89, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 83 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨89, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 84 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨89, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 85 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨89, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 86 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨89, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 87 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨89, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 88 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨97, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 89 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨97, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 90 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨97, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 91 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨97, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 92 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨97, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 93 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨97, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 94 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨97, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 95 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨97, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 96 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨101, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 97 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨101, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 98 by decide); have h0 := A077510P.pc47; omega⟩
        ·
          have _hlo : 99 ≤ k := by omega
          have _hhi : k ≤ 116 := by omega
          interval_cases k
          · exact ⟨101, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 99 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨101, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 100 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨103, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 101 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨103, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 102 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨107, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 103 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨107, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 104 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨107, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 105 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨107, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 106 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨109, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 107 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨109, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 108 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨113, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 109 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨113, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 110 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨113, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 111 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨113, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 112 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨127, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 113 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨127, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 114 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨127, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 115 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨127, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 116 by decide); have h0 := A077510P.pc47; omega⟩
      ·
        by_cases _hm_117_153 : k ≤ 135
        ·
          have _hlo : 117 ≤ k := by omega
          have _hhi : k ≤ 135 := by omega
          interval_cases k
          · exact ⟨127, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 117 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨127, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 118 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨127, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 119 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨127, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 120 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨127, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 121 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨127, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 122 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨127, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 123 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨127, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 124 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨127, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 125 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨127, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 126 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨131, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 127 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨131, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 128 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨131, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 129 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨131, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 130 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨137, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 131 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨137, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 132 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨137, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 133 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨137, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 134 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨137, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 135 by decide); have h0 := A077510P.pc47; omega⟩
        ·
          have _hlo : 136 ≤ k := by omega
          have _hhi : k ≤ 153 := by omega
          interval_cases k
          · exact ⟨137, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 136 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨139, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 137 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨139, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 138 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨149, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 139 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨149, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 140 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨149, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 141 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨149, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 142 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨149, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 143 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨149, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 144 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨149, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 145 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨149, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 146 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨149, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 147 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨149, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 148 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨151, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 149 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨151, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 150 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨157, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 151 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨157, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 152 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨157, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 153 by decide); have h0 := A077510P.pc47; omega⟩
  ·
    by_cases _hm_154_300 : k ≤ 227
    ·
      by_cases _hm_154_227 : k ≤ 190
      ·
        by_cases _hm_154_190 : k ≤ 172
        ·
          have _hlo : 154 ≤ k := by omega
          have _hhi : k ≤ 172 := by omega
          interval_cases k
          · exact ⟨157, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 154 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨157, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 155 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨157, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 156 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨163, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 157 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨163, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 158 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨163, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 159 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨163, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 160 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨163, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 161 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨163, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 162 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨167, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 163 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨167, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 164 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨167, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 165 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨167, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 166 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨173, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 167 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨173, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 168 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨173, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 169 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨173, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 170 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨173, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 171 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨173, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 172 by decide); have h0 := A077510P.pc47; omega⟩
        ·
          have _hlo : 173 ≤ k := by omega
          have _hhi : k ≤ 190 := by omega
          interval_cases k
          · exact ⟨179, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 173 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨179, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 174 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨179, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 175 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨179, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 176 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨179, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 177 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨179, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 178 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨181, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 179 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨181, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 180 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨191, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 181 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨191, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 182 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨191, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 183 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨191, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 184 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨191, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 185 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨191, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 186 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨191, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 187 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨191, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 188 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨191, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 189 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨191, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 190 by decide); have h0 := A077510P.pc47; omega⟩
      ·
        by_cases _hm_191_227 : k ≤ 209
        ·
          have _hlo : 191 ≤ k := by omega
          have _hhi : k ≤ 209 := by omega
          interval_cases k
          · exact ⟨193, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 191 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨193, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 192 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨197, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 193 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨197, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 194 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨197, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 195 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨197, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 196 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨199, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 197 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨199, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 198 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨211, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 199 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨211, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 200 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨211, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 201 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨211, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 202 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨211, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 203 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨211, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 204 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨211, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 205 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨211, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 206 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨211, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 207 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨211, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 208 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨211, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 209 by decide); have h0 := A077510P.pc47; omega⟩
        ·
          have _hlo : 210 ≤ k := by omega
          have _hhi : k ≤ 227 := by omega
          interval_cases k
          · exact ⟨211, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 210 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨223, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 211 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨223, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 212 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨223, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 213 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨223, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 214 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨223, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 215 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨223, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 216 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨223, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 217 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨223, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 218 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨223, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 219 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨223, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 220 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨223, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 221 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨223, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 222 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨227, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 223 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨227, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 224 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨227, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 225 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨227, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 226 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨229, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 227 by decide); have h0 := A077510P.pc47; omega⟩
    ·
      by_cases _hm_228_300 : k ≤ 264
      ·
        by_cases _hm_228_264 : k ≤ 246
        ·
          have _hlo : 228 ≤ k := by omega
          have _hhi : k ≤ 246 := by omega
          interval_cases k
          · exact ⟨229, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 228 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨233, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 229 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨233, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 230 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨233, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 231 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨233, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 232 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨239, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 233 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨239, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 234 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨239, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 235 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨239, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 236 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨239, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 237 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨239, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 238 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨241, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 239 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨241, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 240 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨251, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 241 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨251, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 242 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨251, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 243 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨251, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 244 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨251, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 245 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨251, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 246 by decide); have h0 := A077510P.pc47; omega⟩
        ·
          have _hlo : 247 ≤ k := by omega
          have _hhi : k ≤ 264 := by omega
          interval_cases k
          · exact ⟨251, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 247 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨251, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 248 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨251, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 249 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨251, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 250 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨257, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 251 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨257, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 252 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨257, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 253 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨257, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 254 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨257, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 255 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨257, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 256 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨263, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 257 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨263, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 258 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨263, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 259 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨263, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 260 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨263, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 261 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨263, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 262 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨269, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 263 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨269, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 264 by decide); have h0 := A077510P.pc47; omega⟩
      ·
        by_cases _hm_265_300 : k ≤ 282
        ·
          have _hlo : 265 ≤ k := by omega
          have _hhi : k ≤ 282 := by omega
          interval_cases k
          · exact ⟨269, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 265 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨269, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 266 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨269, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 267 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨269, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 268 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨271, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 269 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨271, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 270 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨277, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 271 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨277, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 272 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨277, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 273 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨277, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 274 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨277, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 275 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨277, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 276 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨281, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 277 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨281, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 278 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨281, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 279 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨281, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 280 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨283, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 281 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨283, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 282 by decide); have h0 := A077510P.pc47; omega⟩
        ·
          have _hlo : 283 ≤ k := by omega
          have _hhi : k ≤ 300 := by omega
          interval_cases k
          · exact ⟨293, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 283 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨293, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 284 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨293, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 285 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨293, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 286 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨293, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 287 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨293, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 288 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨293, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 289 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨293, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 290 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨293, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 291 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨293, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 292 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨307, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 293 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨307, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 294 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨307, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 295 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨307, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 296 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨307, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 297 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨307, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 298 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨307, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 299 by decide); have h0 := A077510P.pc47; omega⟩
          · exact ⟨307, by norm_num, by decide, by have h := Nat.monotone_primeCounting (show 47 ≤ 300 by decide); have h0 := A077510P.pc47; omega⟩
