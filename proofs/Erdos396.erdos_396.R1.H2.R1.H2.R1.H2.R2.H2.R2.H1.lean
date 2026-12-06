import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib.Tactic

private lemma check_table :
    ∀ i : Fin 18,
      19 ≤ (2431 * Nat.factorial 18) / (i.val + 1) ∧
      ∀ q : Fin 18, q.val.Prime → q.val ∣ (2431 * Nat.factorial 18) / (i.val + 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro i hi
  obtain ⟨h19, hdiv⟩ := check_table ⟨i, hi⟩
  refine ⟨h19, ?_⟩
  intro q hqp hq17
  exact hdiv ⟨q, by omega⟩ hqp
