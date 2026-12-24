import Majority
namespace UnitRado
variable {c : ℕ → Bool} {k : ℕ}

theorem grow (h : Avoid c (48*k^2) k) (hk : 4 ≤ k) {v : Bool} (base : Rich c v 1) :
    ∀ n : ℕ, 2^n ≤ 2*k → Rich c v (2^n) := by
  intro n
  induction n with
  | zero => exact fun _ => base
  | succ n ih =>
    rw [pow_succ']
    intro u
    have a := ih (by omega)
    obtain ⟨w,b⟩ := rich h hk (show 0 < 2*2^n by positivity)
      (by nlinarith [Nat.mul_le_mul_right k u])
    rwa [propagate a b]

theorem finish (h : Avoid c (48*k^2) k) (hk : 4 ≤ k) : False := by
  obtain ⟨v,base⟩ := rich h hk (show 0 < 1 by decide) (by nlinarith)
  let n := Nat.log 2 k
  have hn : 2^n ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hu : k < 2^n.succ := Nat.lt_pow_succ_log_self (by decide) k
  rw [pow_succ'] at hu
  obtain ⟨y,py,uy,cy,ca,cb⟩ := triple base (grow h hk base n (by omega))
    (by rw [← pow_succ']; apply grow h hk base; rw [pow_succ']; omega)
  have p : 0 < 2^n := by positivity
  have z : y*(2*2^n) ≤ 48*k^2 := by nlinarith [Nat.mul_le_mul_right (2*2^n) uy]
  have a := repeatTerm (2*2^n-k) (Nat.mul_pos py p) (show y*2^n ≤ 48*k^2 by nlinarith) ca
  have b := repeatTerm (2*(k-2^n)) (Nat.mul_pos py (Nat.mul_pos (by decide) p)) z cb
  have H := join a b
  rw [show 2*2^n-k+2*(k-2^n)=k by omega] at H
  apply h y py (by nlinarith)
  rw [cy]
  have e : ((↑(2*2^n-k : ℕ) : ℚ) / ↑(y*2^n) +
      (↑(2*(k-2^n) : ℕ) : ℚ) / ↑(y*(2*2^n))) = 1 / ↑y := by
    rw [Nat.cast_sub (by omega : k ≤ 2*2^n), Nat.cast_mul (α:=ℚ) 2 (k-2^n),Nat.cast_sub hn]
    push_cast
    field_simp
    ring
  rwa [e] at H
end UnitRado
