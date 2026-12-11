import Target

private def productWeights (a b : ℝ) : Fin 4 → ℝ :=
  ![a * b, a * (1 - b), (1 - a) * b, (1 - a) * (1 - b)]

private theorem product_at_permuted_index (σ : Equiv.Perm (Fin 4)) (a b : ℝ) (i : Fin 4) :
    a * b * fvert (σ 0) (σ i) + a * (1 - b) * fvert (σ 1) (σ i) +
      (1 - a) * b * fvert (σ 2) (σ i) + (1 - a) * (1 - b) * fvert (σ 3) (σ i) =
        (1 - productWeights a b i) / 3 := by
  fin_cases i <;> simp [fvert, productWeights] <;> ring

private theorem permuted_weights_sum (q : Fin 4 → ℝ) (hq : ∑ i, q i = 1)
    (σ : Equiv.Perm (Fin 4)) :
    q (σ 0) + q (σ 1) + q (σ 2) + q (σ 3) = 1 := by
  have h : ∑ i, q (σ i) = 1 := (Equiv.sum_comp σ q).trans hq
  rw [Fin.sum_univ_four] at h
  linarith

private theorem product_iff_determinant (p : Fin 4 → ℝ)
    (hp : ∀ i, 0 ≤ 1 - 3 * p i) (hSum : ∑ i, (1 - 3 * p i) = 1)
    (σ : Equiv.Perm (Fin 4)) :
    let q := fun i => 1 - 3 * p i
    ProductForm σ p ↔ Matrix.det !![q (σ 0), q (σ 1); q (σ 2), q (σ 3)] = 0 := by
  dsimp only
  rw [Matrix.det_fin_two_of]
  let q := fun i => 1 - 3 * p i
  change ProductForm σ p ↔ q (σ 0) * q (σ 3) - q (σ 1) * q (σ 2) = 0
  constructor
  · rintro ⟨a, b, _, _, h⟩
    have hweights (i : Fin 4) : q (σ i) = productWeights a b i := by
      have he := h (σ i)
      rw [product_at_permuted_index] at he
      dsimp [q]
      linarith
    rw [hweights 0, hweights 1, hweights 2, hweights 3]
    simp [productWeights]
    ring
  · intro hdet
    let u := q (σ 0)
    let v := q (σ 1)
    let w := q (σ 2)
    let z := q (σ 3)
    let a := u + v
    let b := u + w
    have hzsum : u + v + w + z = 1 := permuted_weights_sum q hSum σ
    have hu : 0 ≤ u := hp _
    have hv : 0 ≤ v := hp _
    have hw : 0 ≤ w := hp _
    have hz : 0 ≤ z := hp _
    change u * z - v * w = 0 at hdet
    have hab : a * b = u := by
      calc
        a * b = u * (u + v + w + z) - (u * z - v * w) := by dsimp [a, b]; ring
        _ = u := by rw [hzsum, hdet, mul_one, sub_zero]
    have hv' : a * (1 - b) = v := by
      calc
        a * (1 - b) = a - a * b := by ring
        _ = v := by rw [hab]; dsimp [a]; ring
    have hw' : (1 - a) * b = w := by
      calc
        (1 - a) * b = b - a * b := by ring
        _ = w := by rw [hab]; dsimp [b]; ring
    have hz' : (1 - a) * (1 - b) = z := by
      calc
        (1 - a) * (1 - b) = 1 - a - b + a * b := by ring
        _ = z := by rw [hab]; dsimp [a, b]; linarith
    refine ⟨a, b, ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩,
      ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩, ?_⟩
    intro k
    obtain ⟨i, rfl⟩ := σ.surjective k
    rw [product_at_permuted_index]
    have hq : q (σ i) = productWeights a b i := by
      fin_cases i <;> simp only [productWeights] <;> first
      | exact hab.symm
      | exact hv'.symm
      | exact hw'.symm
      | exact hz'.symm
    dsimp [q] at hq
    linarith

private theorem pairing_indices :
    ∀ (i j k l : Fin 4), i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      let A : Finset (Fin 4) := {i, l}
      let B : Finset (Fin 4) := {j, k}
      (A = {0, 1} ∧ B = {2, 3}) ∨ (B = {0, 1} ∧ A = {2, 3}) ∨
        (A = {0, 2} ∧ B = {1, 3}) ∨ (B = {0, 2} ∧ A = {1, 3}) ∨
        (A = {0, 3} ∧ B = {1, 2}) ∨ (B = {0, 3} ∧ A = {1, 2}) := by
  decide

private theorem product_of_pair (q : Fin 4 → ℝ) (i j : Fin 4) (h : i ≠ j) :
    ∏ k ∈ ({i, j} : Finset (Fin 4)), q k = q i * q j := by
  rw [Finset.prod_insert (by simpa using h), Finset.prod_singleton]

private theorem pairing_forward (q : Fin 4 → ℝ) (i j k l : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (h : q i * q l - q j * q k = 0) :
    q 0 * q 1 - q 2 * q 3 = 0 ∨ q 0 * q 2 - q 1 * q 3 = 0 ∨
      q 0 * q 3 - q 1 * q 2 = 0 := by
  have he := sub_eq_zero.mp h
  rw [← product_of_pair q i l hil, ← product_of_pair q j k hjk] at he
  rcases pairing_indices i j k l hij hik hil hjk hjl hkl with
    ⟨hA, hB⟩ | ⟨hB, hA⟩ | ⟨hA, hB⟩ | ⟨hB, hA⟩ | ⟨hA, hB⟩ | ⟨hB, hA⟩
  · left
    rw [hA, hB, product_of_pair q 0 1 (by decide), product_of_pair q 2 3 (by decide)] at he
    exact sub_eq_zero.mpr he
  · left
    rw [hA, hB, product_of_pair q 0 1 (by decide), product_of_pair q 2 3 (by decide)] at he
    exact sub_eq_zero.mpr he.symm
  · right; left
    rw [hA, hB, product_of_pair q 0 2 (by decide), product_of_pair q 1 3 (by decide)] at he
    exact sub_eq_zero.mpr he
  · right; left
    rw [hA, hB, product_of_pair q 0 2 (by decide), product_of_pair q 1 3 (by decide)] at he
    exact sub_eq_zero.mpr he.symm
  · right; right
    rw [hA, hB, product_of_pair q 0 3 (by decide), product_of_pair q 1 2 (by decide)] at he
    exact sub_eq_zero.mpr he
  · right; right
    rw [hA, hB, product_of_pair q 0 3 (by decide), product_of_pair q 1 2 (by decide)] at he
    exact sub_eq_zero.mpr he.symm

theorem wishpool_solution : wishpool_target_prop := by
  intro p hp hsum
  let q : Fin 4 → ℝ := fun i => 1 - 3 * p i
  change (∀ σ, ProductForm σ p ↔ Matrix.det !![q (σ 0), q (σ 1); q (σ 2), q (σ 3)] = 0) ∧ _
  have he (σ : Equiv.Perm (Fin 4)) :
      ProductForm σ p ↔ Matrix.det !![q (σ 0), q (σ 1); q (σ 2), q (σ 3)] = 0 := by
    apply product_iff_determinant p _ _ σ
    · intro i
      linarith [(hp i).2]
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
      norm_num
  refine ⟨he, ?_⟩
  constructor
  · rintro ⟨σ, hσ⟩
    have hd := (he σ).mp hσ
    rw [Matrix.det_fin_two_of] at hd
    exact pairing_forward q (σ 0) (σ 1) (σ 2) (σ 3)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) hd
  · rintro (h | h | h)
    · refine ⟨Equiv.swap 1 3, (he _).mpr ?_⟩
      rw [Matrix.det_fin_two_of]
      change q 0 * q 1 - q 3 * q 2 = 0
      rw [mul_comm (q 3) (q 2)]
      exact h
    · refine ⟨Equiv.swap 2 3, (he _).mpr ?_⟩
      simpa [Matrix.det_fin_two_of, Equiv.swap_apply_def] using h
    · refine ⟨Equiv.refl _, (he _).mpr ?_⟩
      simpa [Matrix.det_fin_two_of] using h
