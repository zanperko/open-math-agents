import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4
-- Credit: ＠zanperko (Žan Perko)
-- The map (x, y) ↦ (x + t y, y + t x) is a linear equivalence for t ≠ ±1, and it separates both
-- coordinates of every pair of distinct points of S as soon as t avoids finitely many slopes.

namespace OMA

/-- The symmetric shear `(x, y) ↦ (x + t y, y + t x)`. -/
noncomputable def shearMap (t : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0 + t * x 1, x 1 + t * x 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

lemma shearMap_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : (shearMap t x) 0 = x 0 + t * x 1 := by
  simp [shearMap]

lemma shearMap_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : (shearMap t x) 1 = x 1 + t * x 0 := by
  simp [shearMap]

lemma shearMap_injective (t : ℝ) (h1 : t ≠ 1) (h2 : t ≠ -1) : Function.Injective (shearMap t) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have e0 : x 0 + t * x 1 = 0 := by rw [← shearMap_zero, hx]; rfl
  have e1 : x 1 + t * x 0 = 0 := by rw [← shearMap_one, hx]; rfl
  have hne : (1 - t) * (1 + t) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm h1)) (by
    intro h; apply h2; linarith)
  have hx0 : x 0 = 0 := by
    have : (1 - t) * (1 + t) * x 0 = 0 := by linear_combination e0 - t * e1
    exact (mul_eq_zero.mp this).resolve_left hne
  have hx1 : x 1 = 0 := by
    have : (1 - t) * (1 + t) * x 1 = 0 := by linear_combination e1 - t * e0
    exact (mul_eq_zero.mp this).resolve_left hne
  ext i
  fin_cases i
  · simpa using hx0
  · simpa using hx1


end OMA

open OMA

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H1 := by
  classical
  intro S
  let bad : Finset ℝ := ({1, -1} : Finset ℝ) ∪
    ((S ×ˢ S).image fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)) ∪
    ((S ×ˢ S).image fun pq => -(pq.1 1 - pq.2 1) / (pq.1 0 - pq.2 0))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact ht (by simp [bad])
  have ht2 : t ≠ -1 := by
    rintro rfl
    exact ht (by simp [bad])
  have hA : ∀ p ∈ S, ∀ q ∈ S, p 1 - q 1 ≠ 0 → t ≠ -(p 0 - q 0) / (p 1 - q 1) := by
    intro p hp q hq _ h
    apply ht
    simp only [bad, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    exact Or.inl (Or.inr ⟨(p, q), ⟨hp, hq⟩, h.symm⟩)
  have hB : ∀ p ∈ S, ∀ q ∈ S, p 0 - q 0 ≠ 0 → t ≠ -(p 1 - q 1) / (p 0 - q 0) := by
    intro p hp q hq _ h
    apply ht
    simp only [bad, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    exact Or.inr ⟨(p, q), ⟨hp, hq⟩, h.symm⟩
  have hinj := shearMap_injective t ht1 ht2
  have he : ∀ x, (LinearEquiv.ofInjectiveEndo (shearMap t) hinj) x = shearMap t x := fun x => by
    simp [LinearEquiv.coe_ofInjectiveEndo]
  refine ⟨LinearEquiv.ofInjectiveEndo (shearMap t) hinj, ?_⟩
  intro p hp q hq hpq
  have hne : ¬ (p 0 = q 0 ∧ p 1 = q 1) := by
    rintro ⟨h0, h1⟩
    apply hpq
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  rw [he, he, shearMap_zero, shearMap_zero, shearMap_one, shearMap_one]
  constructor
  · intro h
    by_cases h1 : p 1 - q 1 = 0
    · exact hne ⟨by have : p 1 = q 1 := sub_eq_zero.mp h1
                    rw [this] at h; linarith, sub_eq_zero.mp h1⟩
    · apply hA p hp q hq h1
      field_simp
      linear_combination h
  · intro h
    by_cases h0 : p 0 - q 0 = 0
    · exact hne ⟨sub_eq_zero.mp h0, by have : p 0 = q 0 := sub_eq_zero.mp h0
                                       rw [this] at h; linarith⟩
    · apply hB p hp q hq h0
      field_simp
      linear_combination h
