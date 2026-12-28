import Target
namespace UnitRado
def Rep (c : ℕ → Bool) (N : ℕ) (v : Bool) (n : ℕ) (q : ℚ) : Prop :=
  ∃ f : Fin n → ℕ, (∀ i, 0 < f i ∧ f i ≤ N ∧ c (f i) = v) ∧
    ∑ i, (1 : ℚ) / (f i : ℚ) = q

variable {c : ℕ → Bool} {N k : ℕ} {v : Bool}
theorem repeatTerm {m : ℕ} (n : ℕ) (h : 0 < m) (u : m ≤ N) (e : c m = v) :
    Rep c N v n (n / (m : ℚ)) := by
  refine ⟨fun _ => m,fun _ => ⟨h,u,e⟩,?_⟩
  simp [div_eq_mul_inv]

theorem join {n m : ℕ} {q r : ℚ} (a : Rep c N v n q) (b : Rep c N v m r) :
    Rep c N v (n+m) (q+r) := by
  obtain ⟨f,hf,ef⟩ := a
  obtain ⟨g,hg,eg⟩ := b
  refine ⟨Fin.append f g,?_,?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using hf i
    | right i => simpa using hg i
  · rw [Fin.sum_univ_add]
    rw [← ef,← eg]; simp

def Avoid (c : ℕ → Bool) (N k : ℕ) : Prop :=
  ∀ y : ℕ, 0 < y → y ≤ N → ¬ Rep c N (c y) k (1 / (y : ℚ))

theorem flip (h : Avoid c N k) (hk : 4 ≤ k) {m : ℕ} (p : 0 < m)
    (u : m*k ≤ N) : c (m*k) ≠ c m := by
  intro e
  have kp : 0 < k := by omega
  apply h m p (le_trans (Nat.le_mul_of_pos_right m kp) u)
  have z := repeatTerm k (Nat.mul_pos p kp) u e
  have eq : (k : ℚ) / ↑(m*k) = 1 / (m : ℚ) := by push_cast; field_simp
  rwa [eq] at z
end UnitRado
