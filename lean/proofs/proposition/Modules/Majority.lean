import Sums
import Patterns
namespace UnitRado
variable {c : ℕ → Bool} {N k : ℕ}

theorem chain : ∀ a b d : Bool, a ≠ b → b ≠ d → a = d := by decide

theorem localBan (h : Avoid c N k) (hk : 4 ≤ k) {t : ℕ} (ht : 0 < t)
    (lim : 24*t*k ≤ N) (Y A B D r m : ℕ)
    (bounds : 0 < Y ∧ Y ≤ 24 ∧ 0 < A ∧ A ≤ 24 ∧ 0 < B ∧ B ≤ 24 ∧ 0 < D ∧ D ≤ 24 ∧ r+m ≤ 4)
    (eq : A*B = Y*(A+r*B)) (ed : m*B = (m+r)*D) :
    Ban (c (Y*t)) (c (A*t)) (c (B*t)) (c (D*t)) := by
  obtain ⟨py,uy,pa,ua,pb,ub,pd,ud,um⟩ := bounds
  have kp : 0 < k := by omega
  have E : ∀ i : ℕ, i ≤ 24 → i*t*k ≤ N := fun i u =>
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ u)) lim
  have F : ∀ i : ℕ, i ≤ 24 → i*t ≤ N :=
    fun i u => le_trans (Nat.le_mul_of_pos_right _ kp) (E i u)
  intro ey eb ed'
  apply h _ (Nat.mul_pos py ht) (F Y uy)
  have fb := flip h hk (Nat.mul_pos pb ht) (E B ub)
  have fd := flip h hk (Nat.mul_pos pd ht) (E D ud)
  have cb : c (B*t*k) = c (Y*t) := chain _ _ _ fb eb
  have cd : c (D*t*k) = c (Y*t) := chain _ _ _ fd ed'
  let n := k-r-m
  have nk : r+(n+m)=k := by unfold n; omega
  have H := join (repeatTerm r (Nat.mul_pos pa ht) (F A ua) ey.symm)
    (join (repeatTerm n (Nat.mul_pos (Nat.mul_pos pb ht) kp) (E B ub) cb)
      (repeatTerm m (Nat.mul_pos (Nat.mul_pos pd ht) kp) (E D ud) cd))
  rw [nk] at H
  have e1 : (r:ℚ) / ↑(A*t) + 1 / ↑(B*t) = 1 / ↑(Y*t) := by
    have e : (A:ℚ)*B = Y*(A+r*B:ℚ) := by exact_mod_cast eq
    push_cast
    field_simp
    linear_combination -e
  have e2 : (m:ℚ) / ↑(D*t*k) = (m+r:ℚ) / ↑(B*t*k) := by
    have e : (m:ℚ)*B = (m+r:ℚ)*D := by exact_mod_cast ed
    push_cast
    field_simp
    exact e.trans (mul_comm _ _)
  have e3 : (n:ℚ) / ↑(B*t*k) + (m+r:ℚ) / ↑(B*t*k) = 1 / ↑(B*t) := by
    rw [← add_div,show (n:ℚ)+(m+r:ℚ)=k by exact_mod_cast (show n+(m+r)=k by omega)]
    push_cast
    field_simp
  rw [e2,e3,e1] at H
  exact H

def Rich (c : ℕ → Bool) (v : Bool) (t : ℕ) : Prop :=
  Dense v (c (3*t)) (c (6*t)) (c (12*t)) (c (24*t))

theorem rich (h : Avoid c N k) (hk : 4 ≤ k) {t : ℕ} (ht : 0 < t)
    (lim : 24*t*k ≤ N) : ∃ v, Rich c v t := by
  have H := force (c (2*t)) (c (3*t)) (c (4*t)) (c (6*t)) (c (8*t)) (c (12*t)) (c (24*t))
    (localBan h hk ht lim 2 3 6 4 1 2 (by decide) rfl rfl)
    (localBan h hk ht lim 3 4 12 6 1 1 (by decide) rfl rfl)
    (localBan h hk ht lim 3 4 12 8 1 2 (by decide) rfl rfl)
    (localBan h hk ht lim 3 12 4 2 1 1 (by decide) rfl rfl)
    (localBan h hk ht lim 3 24 4 2 2 2 (by decide) rfl rfl)
    (localBan h hk ht lim 4 12 6 3 1 1 (by decide) rfl rfl)
    (localBan h hk ht lim 6 8 24 12 1 1 (by decide) rfl rfl)
    (localBan h hk ht lim 6 24 12 4 2 1 (by decide) rfl rfl)
  exact H.elim (fun e => ⟨true,e⟩) (fun e => ⟨false,e⟩)

theorem propagate {v w : Bool} {t : ℕ} (a : Rich c v t) (b : Rich c w (2*t)) : v = w := by
  unfold Rich Dense at a b
  simp only [← Nat.mul_assoc,show 3*2=6 by rfl,show 6*2=12 by rfl,
    show 12*2=24 by rfl] at b
  grind

theorem triple {v : Bool} {t : ℕ} (a : Rich c v 1) (b : Rich c v t)
    (d : Rich c v (2*t)) :
    ∃ y : ℕ, 0 < y ∧ y ≤ 24 ∧ c y = v ∧ c (y*t) = v ∧ c (y*(2*t)) = v := by
  unfold Rich Dense at a b d
  simp only [mul_one] at a
  by_contra! h
  have h1 := h 24 (by decide) (by decide)
  have h2 := h 12 (by decide) (by decide)
  have h3 := h 6 (by decide) (by decide)
  have h4 := h 3 (by decide) (by decide)
  grind
end UnitRado
