import Majority
namespace UnitRado
variable {c : ℕ → Bool} {k : ℕ}

theorem grow (h : Avoid c (12*k^2) k) (hk : 4 ≤ k) {v : Bool} (base : Rich c v 1) :
    ∀ n : ℕ, 2^n ≤ k/2 → Rich c v (2^n) := by
  intro n
  induction n with
  | zero => exact fun _ => base
  | succ n ih =>
    rw [pow_succ']
    intro u
    have a := ih (by omega)
    obtain ⟨w,b⟩ := rich h hk (show 0 < 2*2^n by positivity)
      (by nlinarith [Nat.mul_le_mul_right k (show 2*(2*2^n) ≤ k by omega)])
    rwa [propagate a b]

theorem mix {s : ℕ} (h : Avoid c (12*k^2) k) (hk : 4 ≤ k) (p : 0 < s) (u : s ≤ k/2)
    (y A B D : ℕ) (bounds : 0 < y ∧ y ≤ 6 ∧ 0 < A ∧ A ≤ 24 ∧ 0 < B ∧ B ≤ 24 ∧ 0 < D ∧ D ≤ 24)
    {v : Bool} (cy : c y = v) (ca : c (A*s) = v) (cb : c (B*s) = v) (cd : c (D*s) = v)
    (a b d : ℕ) (nk : a+(b+d)=k)
    (eq : y*(a*B*D+b*A*D+d*A*B) = A*B*D*s) : False := by
  obtain ⟨py,uy,pa,ua,pb,ub,pd,ud⟩ := bounds
  have E : ∀ i : ℕ, i ≤ 24 → i*s ≤ 12*k^2 := by
    intro i hi
    nlinarith [show 2*s ≤ k by omega]
  have H := join (repeatTerm a (Nat.mul_pos pa p) (E _ ua) ca)
    (join (repeatTerm b (Nat.mul_pos pb p) (E _ ub) cb)
      (repeatTerm d (Nat.mul_pos pd p) (E _ ud) cd))
  rw [nk] at H
  apply h y py (by nlinarith)
  rw [cy]
  have e : (a:ℚ) / ↑(A*s) + ((b:ℚ) / ↑(B*s) + (d:ℚ) / ↑(D*s)) = 1 / ↑y := by
    have eq' : (y:ℚ)*(a*B*D+b*A*D+d*A*B:ℚ) = A*B*D*(s:ℚ) := by exact_mod_cast eq
    push_cast
    field_simp
    linear_combination eq'
  rwa [e] at H

theorem casesEnd {s : ℕ} (h : Avoid c (12*k^2) k) (hk : 4 ≤ k)
    (u : s ≤ k/2) (l : k/2 < 2*s)
    {v : Bool} (base : Rich c v 1) (top : Rich c v s) : False := by
  have p : 0 < s := by omega
  have M := mix h hk p u
  unfold Rich Dense at base top
  simp only [mul_one] at base
  obtain ⟨ab,_,_,_,_,_,_,_,_,_,_,al,_,_⟩ := base
  obtain ⟨_,_,_,dd,_,ff,_,hh,ii,jj,kk,_,mm,nn⟩ := top
  by_cases cy : c 3 = v
  · by_cases e : c (6*s) = v
    · by_cases f : c (12*s) = v
      · exact M 3 6 12 12 (by decide) cy e f f (4*s-k) (2*k-4*s) 0 (by omega) (by omega)
      · have g : c (8*s) = v := kk.resolve_left f
        have j : c (24*s) = v := ff.resolve_left f
        let a := (4*k-8*s)/3
        let b := 4*k-8*s-3*a
        exact M 3 24 8 6 (by decide) cy j g e a b (k-a-b) (by unfold b a; omega) (by unfold b a; omega)
    · have f : c (12*s) = v := dd.resolve_left e
      have g : c (8*s) = v := jj.resolve_left e
      have j : c (4*s) = v := hh.resolve_left e
      let a := (8*s-2*k)/4
      let b := 8*s-2*k-4*a
      exact M 3 4 8 12 (by decide) cy j g f a b (k-a-b) (by unfold b a; omega) (by unfold b a; omega)
  · by_cases e : c (12*s) = v ∧ c (24*s) = v
    · have y : c 6 = v := ab.resolve_left cy
      exact M 6 12 24 24 (by decide) y e.1 e.2 e.2 (4*s-k) (2*k-4*s) 0 (by omega) (by omega)
    · have y : c 2 = v := al.resolve_left cy
      have a : c (4*s) = v := Or.elim ii (fun h1 => mm.resolve_left (fun h2 => e ⟨h1,h2⟩)) id
      have b : c (8*s) = v := Or.elim kk (fun h1 => nn.resolve_left (fun h2 => e ⟨h1,h2⟩)) id
      exact M 2 4 8 8 (by decide) y a b b (4*s-k) (2*k-4*s) 0 (by omega) (by omega)

theorem finish (h : Avoid c (12*k^2) k) (hk : 4 ≤ k) : False := by
  obtain ⟨v,base⟩ := rich h hk (show 0 < 1 by decide) (by nlinarith)
  let n := Nat.log 2 (k/2)
  have hn : 2^n ≤ k/2 := Nat.pow_log_le_self 2 (by omega)
  have hu : k/2 < 2^n.succ := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ'] at hu
  exact casesEnd h hk hn hu base (grow h hk base n hn)
end UnitRado
