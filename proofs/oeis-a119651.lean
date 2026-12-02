import OMAStatements.S_oeis_a119651

-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a119651 PowerSeries Finset

theorem M {n w : ℕ} : w ∈ coinValues n ↔ ∃ p k d q, p+k+d+q = n ∧ p+5*k+10*d+25*q = w := by
  simp [coinValues]; exact ⟨fun ⟨p,k,d,q,⟨_,h⟩,e⟩ => ⟨p,k,d,q,h,e⟩, fun ⟨p,k,d,q,h,e⟩ => ⟨p,k,d,q,⟨by omega,h⟩,e⟩⟩

theorem P (n) : (coinValues n).image (·+1) ⊆ coinValues (n+1) := by
  simp only [subset_iff, mem_image, M]
  rintro _ ⟨_, ⟨p,k,d,q,x,rfl⟩, rfl⟩
  exact ⟨p+1,k,d,q,by omega,by omega⟩

theorem H (n) (h : 7 ≤ n) : coinValues (n+1+1) \ (coinValues (n+1)).image (·+1) = (coinValues (n+1) \ (coinValues n).image (·+1)).image (·+25) := by
  ext w
  simp only [mem_sdiff, mem_image, M]
  constructor
  · rintro ⟨⟨p,k,d,q,e,rfl⟩,g⟩
    have : ∃ a b c e, a+b+c+e = n+1 ∧ a+5*b+10*c+25*e+25 = p+5*k+10*d+25*q := by
      rcases p with _|p
      obtain h|h|h : 0 < q ∨ 4 ≤ d ∨ 6 ≤ k := by omega
      exacts [⟨0,k,d,q-1,by omega,by omega⟩, ⟨0,k+3,d-4,q,by omega,by omega⟩, (g ⟨_, ⟨4,k-6,d,q+1,by omega,rfl⟩, by omega⟩).elim, (g ⟨_, ⟨p,k,d,q,by omega,rfl⟩, by omega⟩).elim]
    obtain ⟨a,b,c,e,x,y⟩ := this
    refine ⟨_, ⟨⟨a,b,c,e,x,rfl⟩, ?_⟩, y⟩
    rintro ⟨_, ⟨a,b,c,e,x,rfl⟩, z⟩
    exact g ⟨_, ⟨a,b,c,e+1,by omega,rfl⟩, by omega⟩
  · rintro ⟨_, ⟨⟨p,k,d,q,x,rfl⟩, g⟩, rfl⟩
    refine ⟨⟨p,k,d,q+1,by omega,by omega⟩, ?_⟩
    rintro ⟨_, ⟨a,b,c,e,y,rfl⟩, z⟩
    apply g
    obtain h|h|h|h : 0 < e ∨ 6 ≤ b ∨ 4 ≤ c ∨ 0 < p := by omega
    exacts [⟨_, ⟨a,b,c,e-1,by omega,rfl⟩, by omega⟩, ⟨_, ⟨a+5,b-6,c,e,by omega,rfl⟩, by omega⟩, ⟨_,⟨a,b+3,c-4,e,by omega,rfl⟩, by omega⟩, ⟨_,⟨p-1,k,d,q,by omega,rfl⟩,by omega⟩]

theorem C (n) (h : 7 ≤ n) : a (n+1+1) + a n = 2 * a (n+1) := by
  have := congrArg card (H n h)
  have := card_sdiff_add_card_eq_card (P (n+1))
  have := card_sdiff_add_card_eq_card (P n)
  simp only [card_image_of_injective _ (add_left_injective 1), card_image_of_injective _ (add_left_injective 25)] at *
  unfold a; omega

theorem L (n) (h : 7 ≤ n) : a n = 24*(n-3) ∧ a (n+1) = 24*(n-2) := by
  induction n, h using Nat.le_induction with
  | base => decide +kernel
  | succ n h ih => exact ⟨ih.2, by have := C n h; omega⟩

theorem V : a 1 = 4 ∧ a 2 = 10 ∧ a 3 = 20 ∧ a 4 = 34 ∧ a 5 = 52 ∧ a 6 = 73 ∧ a 7 = 96 ∧ a 8 = 120 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a119651.main := by
  refine ⟨?_, fun n h => ?_, fun n h => (L n h).1⟩
  · have := V
    have h : ∀ m, a (m+9) + a (m+7) = 2 * a (m+8) := fun m => C (m+7) (by omega)
    generalize a = g at *
    ext m
    rw [sq, ← mul_assoc]
    rcases m with _|_|_|_|_|_|_|_|_|m <;> simp [mul_sub, sub_mul, coeff_X_pow, coeff_C, coeff_C_mul, ← map_ofNat C]
    all_goals try norm_num [this]
    have := h m
    qify at this
    linear_combination this
  · have := (L n (by omega)).1; have := (L (n-1) (by omega)).1; have := (L (n-2) (by omega)).1; omega
