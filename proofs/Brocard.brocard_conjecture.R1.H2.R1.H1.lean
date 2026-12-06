import OMAReductions.R_Brocard_brocard_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H2_R1.H1 := by
  intro x hlo hhi
  by_cases _hm_2_255 : x ≤ 128
  ·
    by_cases _hm_2_128 : x ≤ 65
    ·
      by_cases _hm_2_65 : x ≤ 33
      ·
        by_cases _hm_2_33 : x ≤ 17
        ·
          have _hlo : 2 ≤ x := by omega
          have _hhi : x ≤ 17 := by omega
          interval_cases x
          · exact ⟨7, by norm_num, by decide, by decide⟩
          · exact ⟨13, by norm_num, by decide, by decide⟩
          · exact ⟨23, by norm_num, by decide, by decide⟩
          · exact ⟨31, by norm_num, by decide, by decide⟩
          · exact ⟨43, by norm_num, by decide, by decide⟩
          · exact ⟨59, by norm_num, by decide, by decide⟩
          · exact ⟨73, by norm_num, by decide, by decide⟩
          · exact ⟨97, by norm_num, by decide, by decide⟩
          · exact ⟨113, by norm_num, by decide, by decide⟩
          · exact ⟨137, by norm_num, by decide, by decide⟩
          · exact ⟨157, by norm_num, by decide, by decide⟩
          · exact ⟨191, by norm_num, by decide, by decide⟩
          · exact ⟨211, by norm_num, by decide, by decide⟩
          · exact ⟨241, by norm_num, by decide, by decide⟩
          · exact ⟨277, by norm_num, by decide, by decide⟩
          · exact ⟨307, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 18 ≤ x := by omega
          have _hhi : x ≤ 33 := by omega
          interval_cases x
          · exact ⟨347, by norm_num, by decide, by decide⟩
          · exact ⟨383, by norm_num, by decide, by decide⟩
          · exact ⟨421, by norm_num, by decide, by decide⟩
          · exact ⟨463, by norm_num, by decide, by decide⟩
          · exact ⟨509, by norm_num, by decide, by decide⟩
          · exact ⟨557, by norm_num, by decide, by decide⟩
          · exact ⟨601, by norm_num, by decide, by decide⟩
          · exact ⟨653, by norm_num, by decide, by decide⟩
          · exact ⟨709, by norm_num, by decide, by decide⟩
          · exact ⟨757, by norm_num, by decide, by decide⟩
          · exact ⟨821, by norm_num, by decide, by decide⟩
          · exact ⟨877, by norm_num, by decide, by decide⟩
          · exact ⟨937, by norm_num, by decide, by decide⟩
          · exact ⟨997, by norm_num, by decide, by decide⟩
          · exact ⟨1061, by norm_num, by decide, by decide⟩
          · exact ⟨1123, by norm_num, by decide, by decide⟩
      ·
        by_cases _hm_34_65 : x ≤ 49
        ·
          have _hlo : 34 ≤ x := by omega
          have _hhi : x ≤ 49 := by omega
          interval_cases x
          · exact ⟨1193, by norm_num, by decide, by decide⟩
          · exact ⟨1277, by norm_num, by decide, by decide⟩
          · exact ⟨1361, by norm_num, by decide, by decide⟩
          · exact ⟨1409, by norm_num, by decide, by decide⟩
          · exact ⟨1483, by norm_num, by decide, by decide⟩
          · exact ⟨1567, by norm_num, by decide, by decide⟩
          · exact ⟨1657, by norm_num, by decide, by decide⟩
          · exact ⟨1723, by norm_num, by decide, by decide⟩
          · exact ⟨1811, by norm_num, by decide, by decide⟩
          · exact ⟨1901, by norm_num, by decide, by decide⟩
          · exact ⟨1987, by norm_num, by decide, by decide⟩
          · exact ⟨2081, by norm_num, by decide, by decide⟩
          · exact ⟨2179, by norm_num, by decide, by decide⟩
          · exact ⟨2267, by norm_num, by decide, by decide⟩
          · exact ⟨2357, by norm_num, by decide, by decide⟩
          · exact ⟨2459, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 50 ≤ x := by omega
          have _hhi : x ≤ 65 := by omega
          interval_cases x
          · exact ⟨2551, by norm_num, by decide, by decide⟩
          · exact ⟨2657, by norm_num, by decide, by decide⟩
          · exact ⟨2767, by norm_num, by decide, by decide⟩
          · exact ⟨2879, by norm_num, by decide, by decide⟩
          · exact ⟨2971, by norm_num, by decide, by decide⟩
          · exact ⟨3083, by norm_num, by decide, by decide⟩
          · exact ⟨3203, by norm_num, by decide, by decide⟩
          · exact ⟨3307, by norm_num, by decide, by decide⟩
          · exact ⟨3433, by norm_num, by decide, by decide⟩
          · exact ⟨3541, by norm_num, by decide, by decide⟩
          · exact ⟨3671, by norm_num, by decide, by decide⟩
          · exact ⟨3793, by norm_num, by decide, by decide⟩
          · exact ⟨3907, by norm_num, by decide, by decide⟩
          · exact ⟨4049, by norm_num, by decide, by decide⟩
          · exact ⟨4177, by norm_num, by decide, by decide⟩
          · exact ⟨4297, by norm_num, by decide, by decide⟩
    ·
      by_cases _hm_66_128 : x ≤ 97
      ·
        by_cases _hm_66_97 : x ≤ 81
        ·
          have _hlo : 66 ≤ x := by omega
          have _hhi : x ≤ 81 := by omega
          interval_cases x
          · exact ⟨4423, by norm_num, by decide, by decide⟩
          · exact ⟨4561, by norm_num, by decide, by decide⟩
          · exact ⟨4703, by norm_num, by decide, by decide⟩
          · exact ⟨4831, by norm_num, by decide, by decide⟩
          · exact ⟨4973, by norm_num, by decide, by decide⟩
          · exact ⟨5113, by norm_num, by decide, by decide⟩
          · exact ⟨5261, by norm_num, by decide, by decide⟩
          · exact ⟨5407, by norm_num, by decide, by decide⟩
          · exact ⟨5557, by norm_num, by decide, by decide⟩
          · exact ⟨5701, by norm_num, by decide, by decide⟩
          · exact ⟨5857, by norm_num, by decide, by decide⟩
          · exact ⟨6007, by norm_num, by decide, by decide⟩
          · exact ⟨6163, by norm_num, by decide, by decide⟩
          · exact ⟨6323, by norm_num, by decide, by decide⟩
          · exact ⟨6481, by norm_num, by decide, by decide⟩
          · exact ⟨6653, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 82 ≤ x := by omega
          have _hhi : x ≤ 97 := by omega
          interval_cases x
          · exact ⟨6823, by norm_num, by decide, by decide⟩
          · exact ⟨6977, by norm_num, by decide, by decide⟩
          · exact ⟨7151, by norm_num, by decide, by decide⟩
          · exact ⟨7321, by norm_num, by decide, by decide⟩
          · exact ⟨7487, by norm_num, by decide, by decide⟩
          · exact ⟨7669, by norm_num, by decide, by decide⟩
          · exact ⟨7841, by norm_num, by decide, by decide⟩
          · exact ⟨8011, by norm_num, by decide, by decide⟩
          · exact ⟨8191, by norm_num, by decide, by decide⟩
          · exact ⟨8377, by norm_num, by decide, by decide⟩
          · exact ⟨8563, by norm_num, by decide, by decide⟩
          · exact ⟨8747, by norm_num, by decide, by decide⟩
          · exact ⟨8933, by norm_num, by decide, by decide⟩
          · exact ⟨9127, by norm_num, by decide, by decide⟩
          · exact ⟨9319, by norm_num, by decide, by decide⟩
          · exact ⟨9511, by norm_num, by decide, by decide⟩
      ·
        by_cases _hm_98_128 : x ≤ 113
        ·
          have _hlo : 98 ≤ x := by omega
          have _hhi : x ≤ 113 := by omega
          interval_cases x
          · exact ⟨9719, by norm_num, by decide, by decide⟩
          · exact ⟨9901, by norm_num, by decide, by decide⟩
          · exact ⟨10103, by norm_num, by decide, by decide⟩
          · exact ⟨10303, by norm_num, by decide, by decide⟩
          · exact ⟨10513, by norm_num, by decide, by decide⟩
          · exact ⟨10723, by norm_num, by decide, by decide⟩
          · exact ⟨10937, by norm_num, by decide, by decide⟩
          · exact ⟨11131, by norm_num, by decide, by decide⟩
          · exact ⟨11351, by norm_num, by decide, by decide⟩
          · exact ⟨11579, by norm_num, by decide, by decide⟩
          · exact ⟨11777, by norm_num, by decide, by decide⟩
          · exact ⟨12007, by norm_num, by decide, by decide⟩
          · exact ⟨12211, by norm_num, by decide, by decide⟩
          · exact ⟨12433, by norm_num, by decide, by decide⟩
          · exact ⟨12659, by norm_num, by decide, by decide⟩
          · exact ⟨12889, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 114 ≤ x := by omega
          have _hhi : x ≤ 128 := by omega
          interval_cases x
          · exact ⟨13121, by norm_num, by decide, by decide⟩
          · exact ⟨13367, by norm_num, by decide, by decide⟩
          · exact ⟨13577, by norm_num, by decide, by decide⟩
          · exact ⟨13807, by norm_num, by decide, by decide⟩
          · exact ⟨14051, by norm_num, by decide, by decide⟩
          · exact ⟨14281, by norm_num, by decide, by decide⟩
          · exact ⟨14533, by norm_num, by decide, by decide⟩
          · exact ⟨14767, by norm_num, by decide, by decide⟩
          · exact ⟨15013, by norm_num, by decide, by decide⟩
          · exact ⟨15259, by norm_num, by decide, by decide⟩
          · exact ⟨15511, by norm_num, by decide, by decide⟩
          · exact ⟨15761, by norm_num, by decide, by decide⟩
          · exact ⟨16007, by norm_num, by decide, by decide⟩
          · exact ⟨16267, by norm_num, by decide, by decide⟩
          · exact ⟨16519, by norm_num, by decide, by decide⟩
  ·
    by_cases _hm_129_255 : x ≤ 192
    ·
      by_cases _hm_129_192 : x ≤ 160
      ·
        by_cases _hm_129_160 : x ≤ 144
        ·
          have _hlo : 129 ≤ x := by omega
          have _hhi : x ≤ 144 := by omega
          interval_cases x
          · exact ⟨16787, by norm_num, by decide, by decide⟩
          · exact ⟨17033, by norm_num, by decide, by decide⟩
          · exact ⟨17293, by norm_num, by decide, by decide⟩
          · exact ⟨17569, by norm_num, by decide, by decide⟩
          · exact ⟨17827, by norm_num, by decide, by decide⟩
          · exact ⟨18097, by norm_num, by decide, by decide⟩
          · exact ⟨18367, by norm_num, by decide, by decide⟩
          · exact ⟨18637, by norm_num, by decide, by decide⟩
          · exact ⟨18911, by norm_num, by decide, by decide⟩
          · exact ⟨19183, by norm_num, by decide, by decide⟩
          · exact ⟨19463, by norm_num, by decide, by decide⟩
          · exact ⟨19751, by norm_num, by decide, by decide⟩
          · exact ⟨20023, by norm_num, by decide, by decide⟩
          · exact ⟨20323, by norm_num, by decide, by decide⟩
          · exact ⟨20593, by norm_num, by decide, by decide⟩
          · exact ⟨20887, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 145 ≤ x := by omega
          have _hhi : x ≤ 160 := by omega
          interval_cases x
          · exact ⟨21179, by norm_num, by decide, by decide⟩
          · exact ⟨21467, by norm_num, by decide, by decide⟩
          · exact ⟨21757, by norm_num, by decide, by decide⟩
          · exact ⟨22063, by norm_num, by decide, by decide⟩
          · exact ⟨22367, by norm_num, by decide, by decide⟩
          · exact ⟨22651, by norm_num, by decide, by decide⟩
          · exact ⟨22961, by norm_num, by decide, by decide⟩
          · exact ⟨23269, by norm_num, by decide, by decide⟩
          · exact ⟨23563, by norm_num, by decide, by decide⟩
          · exact ⟨23873, by norm_num, by decide, by decide⟩
          · exact ⟨24181, by norm_num, by decide, by decide⟩
          · exact ⟨24499, by norm_num, by decide, by decide⟩
          · exact ⟨24809, by norm_num, by decide, by decide⟩
          · exact ⟨25127, by norm_num, by decide, by decide⟩
          · exact ⟨25447, by norm_num, by decide, by decide⟩
          · exact ⟨25763, by norm_num, by decide, by decide⟩
      ·
        by_cases _hm_161_192 : x ≤ 176
        ·
          have _hlo : 161 ≤ x := by omega
          have _hhi : x ≤ 176 := by omega
          interval_cases x
          · exact ⟨26083, by norm_num, by decide, by decide⟩
          · exact ⟨26407, by norm_num, by decide, by decide⟩
          · exact ⟨26737, by norm_num, by decide, by decide⟩
          · exact ⟨27061, by norm_num, by decide, by decide⟩
          · exact ⟨27397, by norm_num, by decide, by decide⟩
          · exact ⟨27733, by norm_num, by decide, by decide⟩
          · exact ⟨28057, by norm_num, by decide, by decide⟩
          · exact ⟨28393, by norm_num, by decide, by decide⟩
          · exact ⟨28751, by norm_num, by decide, by decide⟩
          · exact ⟨29077, by norm_num, by decide, by decide⟩
          · exact ⟨29423, by norm_num, by decide, by decide⟩
          · exact ⟨29759, by norm_num, by decide, by decide⟩
          · exact ⟨30103, by norm_num, by decide, by decide⟩
          · exact ⟨30467, by norm_num, by decide, by decide⟩
          · exact ⟨30803, by norm_num, by decide, by decide⟩
          · exact ⟨31153, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 177 ≤ x := by omega
          have _hhi : x ≤ 192 := by omega
          interval_cases x
          · exact ⟨31511, by norm_num, by decide, by decide⟩
          · exact ⟨31873, by norm_num, by decide, by decide⟩
          · exact ⟨32233, by norm_num, by decide, by decide⟩
          · exact ⟨32587, by norm_num, by decide, by decide⟩
          · exact ⟨32957, by norm_num, by decide, by decide⟩
          · exact ⟨33311, by norm_num, by decide, by decide⟩
          · exact ⟨33679, by norm_num, by decide, by decide⟩
          · exact ⟨34057, by norm_num, by decide, by decide⟩
          · exact ⟨34421, by norm_num, by decide, by decide⟩
          · exact ⟨34807, by norm_num, by decide, by decide⟩
          · exact ⟨35159, by norm_num, by decide, by decide⟩
          · exact ⟨35533, by norm_num, by decide, by decide⟩
          · exact ⟨35911, by norm_num, by decide, by decide⟩
          · exact ⟨36293, by norm_num, by decide, by decide⟩
          · exact ⟨36677, by norm_num, by decide, by decide⟩
          · exact ⟨37057, by norm_num, by decide, by decide⟩
    ·
      by_cases _hm_193_255 : x ≤ 224
      ·
        by_cases _hm_193_224 : x ≤ 208
        ·
          have _hlo : 193 ≤ x := by omega
          have _hhi : x ≤ 208 := by omega
          interval_cases x
          · exact ⟨37447, by norm_num, by decide, by decide⟩
          · exact ⟨37831, by norm_num, by decide, by decide⟩
          · exact ⟨38231, by norm_num, by decide, by decide⟩
          · exact ⟨38629, by norm_num, by decide, by decide⟩
          · exact ⟨39019, by norm_num, by decide, by decide⟩
          · exact ⟨39409, by norm_num, by decide, by decide⟩
          · exact ⟨39821, by norm_num, by decide, by decide⟩
          · exact ⟨40213, by norm_num, by decide, by decide⟩
          · exact ⟨40609, by norm_num, by decide, by decide⟩
          · exact ⟨41011, by norm_num, by decide, by decide⟩
          · exact ⟨41413, by norm_num, by decide, by decide⟩
          · exact ⟨41843, by norm_num, by decide, by decide⟩
          · exact ⟨42239, by norm_num, by decide, by decide⟩
          · exact ⟨42643, by norm_num, by decide, by decide⟩
          · exact ⟨43063, by norm_num, by decide, by decide⟩
          · exact ⟨43481, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 209 ≤ x := by omega
          have _hhi : x ≤ 224 := by omega
          interval_cases x
          · exact ⟨43891, by norm_num, by decide, by decide⟩
          · exact ⟨44351, by norm_num, by decide, by decide⟩
          · exact ⟨44741, by norm_num, by decide, by decide⟩
          · exact ⟨45161, by norm_num, by decide, by decide⟩
          · exact ⟨45587, by norm_num, by decide, by decide⟩
          · exact ⟨46021, by norm_num, by decide, by decide⟩
          · exact ⟨46441, by norm_num, by decide, by decide⟩
          · exact ⟨46877, by norm_num, by decide, by decide⟩
          · exact ⟨47309, by norm_num, by decide, by decide⟩
          · exact ⟨47743, by norm_num, by decide, by decide⟩
          · exact ⟨48187, by norm_num, by decide, by decide⟩
          · exact ⟨48623, by norm_num, by decide, by decide⟩
          · exact ⟨49069, by norm_num, by decide, by decide⟩
          · exact ⟨49523, by norm_num, by decide, by decide⟩
          · exact ⟨49957, by norm_num, by decide, by decide⟩
          · exact ⟨50411, by norm_num, by decide, by decide⟩
      ·
        by_cases _hm_225_255 : x ≤ 240
        ·
          have _hlo : 225 ≤ x := by omega
          have _hhi : x ≤ 240 := by omega
          interval_cases x
          · exact ⟨50857, by norm_num, by decide, by decide⟩
          · exact ⟨51307, by norm_num, by decide, by decide⟩
          · exact ⟨51767, by norm_num, by decide, by decide⟩
          · exact ⟨52223, by norm_num, by decide, by decide⟩
          · exact ⟨52673, by norm_num, by decide, by decide⟩
          · exact ⟨53147, by norm_num, by decide, by decide⟩
          · exact ⟨53593, by norm_num, by decide, by decide⟩
          · exact ⟨54059, by norm_num, by decide, by decide⟩
          · exact ⟨54539, by norm_num, by decide, by decide⟩
          · exact ⟨55001, by norm_num, by decide, by decide⟩
          · exact ⟨55469, by norm_num, by decide, by decide⟩
          · exact ⟨55933, by norm_num, by decide, by decide⟩
          · exact ⟨56417, by norm_num, by decide, by decide⟩
          · exact ⟨56891, by norm_num, by decide, by decide⟩
          · exact ⟨57367, by norm_num, by decide, by decide⟩
          · exact ⟨57847, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 241 ≤ x := by omega
          have _hhi : x ≤ 255 := by omega
          interval_cases x
          · exact ⟨58337, by norm_num, by decide, by decide⟩
          · exact ⟨58831, by norm_num, by decide, by decide⟩
          · exact ⟨59333, by norm_num, by decide, by decide⟩
          · exact ⟨59791, by norm_num, by decide, by decide⟩
          · exact ⟨60271, by norm_num, by decide, by decide⟩
          · exact ⟨60763, by norm_num, by decide, by decide⟩
          · exact ⟨61261, by norm_num, by decide, by decide⟩
          · exact ⟨61757, by norm_num, by decide, by decide⟩
          · exact ⟨62273, by norm_num, by decide, by decide⟩
          · exact ⟨62753, by norm_num, by decide, by decide⟩
          · exact ⟨63277, by norm_num, by decide, by decide⟩
          · exact ⟨63761, by norm_num, by decide, by decide⟩
          · exact ⟨64271, by norm_num, by decide, by decide⟩
          · exact ⟨64781, by norm_num, by decide, by decide⟩
          · exact ⟨65287, by norm_num, by decide, by decide⟩
