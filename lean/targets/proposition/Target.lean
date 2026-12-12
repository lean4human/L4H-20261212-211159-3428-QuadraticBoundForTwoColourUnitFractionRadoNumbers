import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  let interval (n : ℕ) : Type := {x : ℕ // 1 ≤ x ∧ x ≤ n}
  ∃ C cutoff : ℕ, 0 < C ∧ 2 ≤ cutoff ∧
    ∀ k : ℕ, cutoff ≤ k →
      ∀ color : interval (C * k ^ 2) → Bool,
        ∃ (x : Fin k → interval (C * k ^ 2)) (y : interval (C * k ^ 2)),
          (∀ i, color (x i) = color y) ∧
          (∑ i, (1 : ℚ) / ((x i).val : ℚ)) = (1 : ℚ) / (y.val : ℚ)
