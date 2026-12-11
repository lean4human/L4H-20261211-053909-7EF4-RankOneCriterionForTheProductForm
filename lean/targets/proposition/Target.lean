import Mathlib

-- Source (note.tex, Sec. 1): vertices $f^j_k=(1-\delta_{jk})/3$.
noncomputable def fvert (j k : Fin 4) : ℝ := if j = k then 0 else 1 / 3

-- Source (note.tex, Eq. (ansatz)): the conjectured product form for a fixed ordering σ.
def ProductForm (σ : Equiv.Perm (Fin 4)) (p : Fin 4 → ℝ) : Prop :=
  ∃ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ k,
    p k = a * b * fvert (σ 0) k + a * (1 - b) * fvert (σ 1) k
      + (1 - a) * b * fvert (σ 2) k + (1 - a) * (1 - b) * fvert (σ 3) k

-- Proposition 2 (rank-one criterion), with residual weights $q_k=1-3p_k$.
def wishpool_target_prop : Prop :=
  ∀ p : Fin 4 → ℝ, (∀ k, 0 ≤ p k ∧ p k ≤ 1 / 3) → ∑ k, p k = 1 →
    let q : Fin 4 → ℝ := fun k => 1 - 3 * p k
    (∀ σ : Equiv.Perm (Fin 4),
      (ProductForm σ p ↔
        Matrix.det !![q (σ 0), q (σ 1); q (σ 2), q (σ 3)] = 0)) ∧
    ((∃ σ : Equiv.Perm (Fin 4), ProductForm σ p) ↔
      (q 0 * q 1 - q 2 * q 3 = 0 ∨ q 0 * q 2 - q 1 * q 3 = 0 ∨
        q 0 * q 3 - q 1 * q 2 = 0))
