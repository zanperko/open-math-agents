import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R4
-- Credit: ＠zanperko (Žan Perko)
-- Base-p digits: n mod p^(j+1) = n mod p^j + p^j * (digit j). If every digit d satisfies 2 d + 1 ≤ p then
-- 2 (n mod p^j) + 1 ≤ p^j for all j; conversely a digit with p < 2 d gives p^(r+1) ≤ 2 (n mod p^(r+1)).

lemma OMA.small_digits (n p : ℕ) (h : ∀ r : ℕ, 2 * ((n / p ^ r) % p) + 1 ≤ p) :
    ∀ j : ℕ, 2 * (n % p ^ j) + 1 ≤ p ^ j := by
  intro j
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    rw [Nat.mod_pow_succ, pow_succ]
    have hd := h j
    nlinarith [Nat.mul_le_mul_left (p ^ j) hd, ih]

lemma OMA.big_digit (n p r : ℕ) (h : p < 2 * ((n / p ^ r) % p)) :
    p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
  rw [Nat.mod_pow_succ, pow_succ]
  nlinarith [Nat.mul_le_mul_left (p ^ r) h.le, Nat.zero_le (n % p ^ r)]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4.H1 := by
  intro n p hp hp2 h0
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  constructor
  · rintro ⟨r, hr1, hr⟩
    exact ⟨r + 1, by omega, OMA.big_digit n p r (by omega)⟩
  · rintro ⟨j, hj2, hj⟩
    by_contra hne
    push_neg at hne
    have hall : ∀ r : ℕ, 2 * ((n / p ^ r) % p) + 1 ≤ p := by
      intro r
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simpa using h0
      · have := hne r hr
        omega
    have := OMA.small_digits n p hall j
    omega
