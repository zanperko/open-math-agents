import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R4
-- Credit: ＠zanperko (Žan Perko)
-- Each Legendre term 2n / q - 2 (n / q) is 0 or 1, and it is 1 exactly when q ≤ 2 (n mod q).

lemma OMA.carry_term (q n : ℕ) (hq : 0 < q) :
    (if q ≤ 2 * (n % q) then 1 else 0) = 2 * n / q - 2 * (n / q) := by
  have hr := Nat.mod_lt n hq
  have h := Nat.div_add_mod n q
  have e : 2 * n = 2 * (n % q) + q * (2 * (n / q)) := by
    have h2 : q * (2 * (n / q)) = 2 * (q * (n / q)) := by ring
    omega
  rw [e, Nat.add_mul_div_left _ _ hq]
  split_ifs with hle
  · have h1 : 2 * (n % q) / q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega
  · have h0 : 2 * (n % q) / q = 0 := Nat.div_eq_of_lt (by omega)
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4.H1 := by
  intro n p hp
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  exact OMA.carry_term (p ^ j) n (pow_pos hp.pos j)
