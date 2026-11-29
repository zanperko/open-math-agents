import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R4
-- Credit: ＠zanperko (Žan Perko)
-- A prime p > k + 1 divides at most one of the k + 1 consecutive integers n, n - 1, ..., n - k,
-- so the block valuation sum collapses to a single term.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H1 := by
  intro n k p hp hkn hkp
  by_cases h : ∃ i ≤ k, p ∣ n - i
  · obtain ⟨i, hik, hdvd⟩ := h
    refine ⟨i, hik, ?_⟩
    apply Finset.sum_eq_single i
    · intro j hj hji
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
      · have h1 : p ∣ (n - j) - (n - i) := Nat.dvd_sub hd hdvd
        have h2 : (n - j) - (n - i) = i - j := by omega
        rw [h2] at h1
        have := Nat.le_of_dvd (by omega) h1
        omega
      · have h1 : p ∣ (n - i) - (n - j) := Nat.dvd_sub hdvd hd
        have h2 : (n - i) - (n - j) = j - i := by omega
        rw [h2] at h1
        have := Nat.le_of_dvd (by omega) h1
        omega
    · intro hi
      exact absurd (Finset.mem_range.mpr (by omega)) hi
  · push_neg at h
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [padicValNat.eq_zero_of_not_dvd (h 0 (Nat.zero_le _))]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : j < k + 1 := Finset.mem_range.mp hj
    exact padicValNat.eq_zero_of_not_dvd (h j (by omega))
