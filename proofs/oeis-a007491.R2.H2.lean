import OMAReductions.R_oeis_a007491_R2

/-!
# Step `oeis-a007491.R2.H2`

Explicit prime witnesses in `(n ^ 2, (n + 1) ^ 2)` for every `1 ≤ n ≤ 100`.
-/

theorem OMA.solution : OMA.R_oeis_a007491_R2.H2 := by
  intro n hhi hlo
  interval_cases n
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num⟩
  · exact ⟨29, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by norm_num⟩
  · exact ⟨53, by decide, by decide, by norm_num⟩
  · exact ⟨67, by decide, by decide, by norm_num⟩
  · exact ⟨83, by decide, by decide, by norm_num⟩
  · exact ⟨101, by decide, by decide, by norm_num⟩
  · exact ⟨127, by decide, by decide, by norm_num⟩
  · exact ⟨149, by decide, by decide, by norm_num⟩
  · exact ⟨173, by decide, by decide, by norm_num⟩
  · exact ⟨197, by decide, by decide, by norm_num⟩
  · exact ⟨227, by decide, by decide, by norm_num⟩
  · exact ⟨257, by decide, by decide, by norm_num⟩
  · exact ⟨293, by decide, by decide, by norm_num⟩
  · exact ⟨331, by decide, by decide, by norm_num⟩
  · exact ⟨367, by decide, by decide, by norm_num⟩
  · exact ⟨401, by decide, by decide, by norm_num⟩
  · exact ⟨443, by decide, by decide, by norm_num⟩
  · exact ⟨487, by decide, by decide, by norm_num⟩
  · exact ⟨541, by decide, by decide, by norm_num⟩
  · exact ⟨577, by decide, by decide, by norm_num⟩
  · exact ⟨631, by decide, by decide, by norm_num⟩
  · exact ⟨677, by decide, by decide, by norm_num⟩
  · exact ⟨733, by decide, by decide, by norm_num⟩
  · exact ⟨787, by decide, by decide, by norm_num⟩
  · exact ⟨853, by decide, by decide, by norm_num⟩
  · exact ⟨907, by decide, by decide, by norm_num⟩
  · exact ⟨967, by decide, by decide, by norm_num⟩
  · exact ⟨1031, by decide, by decide, by norm_num⟩
  · exact ⟨1091, by decide, by decide, by norm_num⟩
  · exact ⟨1163, by decide, by decide, by norm_num⟩
  · exact ⟨1229, by decide, by decide, by norm_num⟩
  · exact ⟨1297, by decide, by decide, by norm_num⟩
  · exact ⟨1373, by decide, by decide, by norm_num⟩
  · exact ⟨1447, by decide, by decide, by norm_num⟩
  · exact ⟨1523, by decide, by decide, by norm_num⟩
  · exact ⟨1601, by decide, by decide, by norm_num⟩
  · exact ⟨1693, by decide, by decide, by norm_num⟩
  · exact ⟨1777, by decide, by decide, by norm_num⟩
  · exact ⟨1861, by decide, by decide, by norm_num⟩
  · exact ⟨1949, by decide, by decide, by norm_num⟩
  · exact ⟨2027, by decide, by decide, by norm_num⟩
  · exact ⟨2129, by decide, by decide, by norm_num⟩
  · exact ⟨2213, by decide, by decide, by norm_num⟩
  · exact ⟨2309, by decide, by decide, by norm_num⟩
  · exact ⟨2411, by decide, by decide, by norm_num⟩
  · exact ⟨2503, by decide, by decide, by norm_num⟩
  · exact ⟨2609, by decide, by decide, by norm_num⟩
  · exact ⟨2707, by decide, by decide, by norm_num⟩
  · exact ⟨2819, by decide, by decide, by norm_num⟩
  · exact ⟨2917, by decide, by decide, by norm_num⟩
  · exact ⟨3037, by decide, by decide, by norm_num⟩
  · exact ⟨3137, by decide, by decide, by norm_num⟩
  · exact ⟨3251, by decide, by decide, by norm_num⟩
  · exact ⟨3371, by decide, by decide, by norm_num⟩
  · exact ⟨3491, by decide, by decide, by norm_num⟩
  · exact ⟨3607, by decide, by decide, by norm_num⟩
  · exact ⟨3727, by decide, by decide, by norm_num⟩
  · exact ⟨3847, by decide, by decide, by norm_num⟩
  · exact ⟨3989, by decide, by decide, by norm_num⟩
  · exact ⟨4099, by decide, by decide, by norm_num⟩
  · exact ⟨4229, by decide, by decide, by norm_num⟩
  · exact ⟨4357, by decide, by decide, by norm_num⟩
  · exact ⟨4493, by decide, by decide, by norm_num⟩
  · exact ⟨4637, by decide, by decide, by norm_num⟩
  · exact ⟨4783, by decide, by decide, by norm_num⟩
  · exact ⟨4903, by decide, by decide, by norm_num⟩
  · exact ⟨5051, by decide, by decide, by norm_num⟩
  · exact ⟨5189, by decide, by decide, by norm_num⟩
  · exact ⟨5333, by decide, by decide, by norm_num⟩
  · exact ⟨5477, by decide, by decide, by norm_num⟩
  · exact ⟨5639, by decide, by decide, by norm_num⟩
  · exact ⟨5779, by decide, by decide, by norm_num⟩
  · exact ⟨5939, by decide, by decide, by norm_num⟩
  · exact ⟨6089, by decide, by decide, by norm_num⟩
  · exact ⟨6247, by decide, by decide, by norm_num⟩
  · exact ⟨6421, by decide, by decide, by norm_num⟩
  · exact ⟨6563, by decide, by decide, by norm_num⟩
  · exact ⟨6733, by decide, by decide, by norm_num⟩
  · exact ⟨6899, by decide, by decide, by norm_num⟩
  · exact ⟨7057, by decide, by decide, by norm_num⟩
  · exact ⟨7229, by decide, by decide, by norm_num⟩
  · exact ⟨7411, by decide, by decide, by norm_num⟩
  · exact ⟨7573, by decide, by decide, by norm_num⟩
  · exact ⟨7753, by decide, by decide, by norm_num⟩
  · exact ⟨7927, by decide, by decide, by norm_num⟩
  · exact ⟨8101, by decide, by decide, by norm_num⟩
  · exact ⟨8287, by decide, by decide, by norm_num⟩
  · exact ⟨8467, by decide, by decide, by norm_num⟩
  · exact ⟨8663, by decide, by decide, by norm_num⟩
  · exact ⟨8837, by decide, by decide, by norm_num⟩
  · exact ⟨9029, by decide, by decide, by norm_num⟩
  · exact ⟨9221, by decide, by decide, by norm_num⟩
  · exact ⟨9413, by decide, by decide, by norm_num⟩
  · exact ⟨9613, by decide, by decide, by norm_num⟩
  · exact ⟨9803, by decide, by decide, by norm_num⟩
  · exact ⟨10007, by decide, by decide, by norm_num⟩
