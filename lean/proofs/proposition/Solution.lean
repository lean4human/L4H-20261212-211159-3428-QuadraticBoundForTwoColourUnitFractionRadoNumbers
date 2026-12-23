import Target
import RadoBound

open Rado

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨B,hB,ap⟩ := progression
  let A := 16*B
  let D := A.factorial
  have hd : 0 < D := Nat.factorial_pos A
  refine ⟨D,6,hd,by decide,?_⟩
  intro k hk c
  change wins k c
  by_contra bad
  have key (m : ℕ) (hm : 1 ≤ m) (h : m ≤ A) :
      ∃ z : I (D*k^2), (1:ℚ)/z.val = (m:ℚ)/D := by
    obtain ⟨d,h1,h2,h3⟩ := scale hm h (D:=D) rfl 1 (by decide)
    exact ⟨⟨d,h1,h2.trans (Nat.mul_le_mul_left _ (show 0 < k^2 by positivity))⟩,by simpa using h3⟩
  classical
  let f (m : ℕ) := if h : 1 ≤ m ∧ m ≤ A then c (key m h.1 h.2).choose else false
  obtain ⟨a,d,ha,hd',hab,hap⟩ := ap f
  let x := (d:ℚ)/D
  have seedap (j : ℕ) (hj : j ≤ 16) : has c (f a) ((a:ℚ)/D+j*x) := by
    have h : 1 ≤ a+j*d ∧ a+j*d ≤ A := by
      unfold A
      constructor
      · omega
      · nlinarith
    refine ⟨(key _ h.1 h.2).choose,?_,?_⟩
    · rw [← hap j hj]
      unfold f
      rw [dite_eq_left h]
    · rw [(key _ h.1 h.2).choose_spec]
      unfold x
      push_cast
      ring
  have R (p : ℕ) (hp : 1 ≤ p) (hpk : p ≤ k) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 16)
      (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ k) : room c (f a) (j*(x/p/t)) := by
    have hm : 1 ≤ j*d := by exact Nat.mul_pos hj hd'
    have h : j*d ≤ A := Nat.mul_le_mul hj' (by omega)
    obtain ⟨v,hv,hu,he⟩ := scale hm h (D:=D) rfl (p*t) (Nat.mul_pos hp ht)
    have hv' : v ≤ D*k^2 := hu.trans (Nat.mul_le_mul_left _ (by rw [sq];exact Nat.mul_le_mul hpk ht'))
    have e : j*(x/p/t) = (1:ℚ)/v := by
      rw [he]
      unfold x
      push_cast
      ring
    rw [e]
    exact available c v hv hv' _
  exact finish bad hk (seed bad hk _ seedap (by simpa using R 1 le_rfl (by omega))) R
