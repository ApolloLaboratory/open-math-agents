import OMAReductions.R_oeis_a205649_R1
import Mathlib.Tactic

set_option maxRecDepth 262144 in
private lemma hd_witness : OMA.S_oeis_a205649.hammingDist2 24159191039 24159191041 = 29 := by
  decide +kernel

set_option maxRecDepth 262144 in
theorem OMA.solution : OMA.R_oeis_a205649_R1.H1 := by
  intro B hB
  refine ⟨24159191039, by norm_num, by norm_num, ?_⟩
  rw [hd_witness]
  omega
