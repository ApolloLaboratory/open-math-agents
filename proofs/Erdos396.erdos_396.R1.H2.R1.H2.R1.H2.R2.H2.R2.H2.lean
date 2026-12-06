import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib.Tactic

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro c N p hc hp hrp hdvd hlo hhi
  dsimp only
  set r := N / p
  have hpr : p * r = N := Nat.mul_div_cancel' hdvd
  have hp_pos : 0 < p := hp.pos
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hlo' : (2 * c - 1) * r ≤ 2 * c * p := by
    have h1 : p * ((2 * c - 1) * r) ≤ p * (2 * c * p) := by
      nlinarith [hlo, hpr]
    exact Nat.le_of_mul_le_mul_left h1 hp_pos
  have hhi' : (2 * c + 1) * p ≤ 2 * c * r := by
    have h2 : p * ((2 * c + 1) * p) ≤ p * (2 * c * r) := by
      nlinarith [hhi, hpr]
    exact Nat.le_of_mul_le_mul_left h2 hp_pos
  have hlt : p < r := by
    by_contra hge
    have hle : r ≤ p := by omega
    nlinarith
  have hsub : c * (r - p) = c * r - c * p := Nat.mul_sub_left_distrib c r p
  have hassoc_p : 2 * c * p = 2 * (c * p) := by ring
  have hassoc_r : 2 * c * r = 2 * (c * r) := by ring
  have hhi_lin : 2 * (c * p) + p ≤ 2 * (c * r) := by linarith
  have hlo_exp : 2 * (c * r) - r ≤ 2 * (c * p) := by
    have heq : (2 * c - 1) * r = 2 * (c * r) - r := by
      rw [Nat.sub_mul, one_mul, hassoc_r]
    omega
  have hc_lt : c * (r - p) < p := by
    by_cases hc2 : c = 1
    · subst hc2
      have hr_le : r ≤ 2 * p := by omega
      have hne : r ≠ 2 * p := by
        intro heq
        have hd2 : 2 ∣ r := ⟨p, heq⟩
        rcases (Nat.dvd_prime hrp).mp hd2 with h | h <;> omega
      omega
    · have hc_ge2 : 2 ≤ c := by omega
      have hrd_pos : 1 ≤ r - p := by omega
      have h3 : (2 * c - 1) * (r - p) ≤ p := by
        rw [Nat.mul_sub_left_distrib]
        have h4 : (2 * c - 1) * r = 2 * (c * r) - r := by rw [Nat.sub_mul, one_mul, hassoc_r]
        have h5 : (2 * c - 1) * p = 2 * (c * p) - p := by rw [Nat.sub_mul, one_mul, hassoc_p]
        omega
      have hstrict : c * (r - p) < (2 * c - 1) * (r - p) := by
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
  refine ⟨hpr, hlt, hc_lt, ?_, ?_⟩
  · rw [hsub]; omega
  · rw [hsub]; omega
