import Mathlib

/-!
An eventual quadratic bound for two-colour reciprocal Rado numbers.
The question is from Gaiser and Zavhorodko, arXiv:2612.02949v1, page 2.
The propagation argument was motivated by Gaiser and Ramezanpour,
arXiv:2607.04373v1, Theorem 3.3, Case 3.

Use frequencies 1/d. Hales-Jewett supplies a progression of length 17 on a
fixed integer grid. A difference of same-colour frequencies forces its
quotient by k-1 into the other colour. Interpolation then produces a block
of frequencies with coefficients 3 through 16. To halve that block, remove
one or two equal summands to leave an even count, and interpolate again.
At the final dyadic scale two frequencies suffice. A fixed factorial
clears all grid indices, and each of the two variable factors is at most k.
-/

open Finset
namespace Rado
abbrev I (N : ℕ) := {x : ℕ // 1 ≤ x ∧ x ≤ N}
def has {N : ℕ} (c : I N → Bool) (b : Bool) (x : ℚ) :=
  ∃ z, c z = b ∧ (1 : ℚ) / z.val = x
def wins {N : ℕ} (k : ℕ) (c : I N → Bool) :=
  ∃ (x : Fin k → I N) (y : I N), (∀ i, c (x i) = c y) ∧
          (∑ i, (1 : ℚ) / ((x i).val : ℚ)) = (1 : ℚ) / (y.val : ℚ)

variable {N k : ℕ} {c : I N → Bool} {b : Bool} {x y z : ℚ}
theorem combo (bad : ¬ wins k c) (hx : has c b x) (hy : has c b y)
    (hz : has c b z) (m n : ℕ) (e : m+n=k)
    (s : (m:ℚ)*x+n*y=z) : False := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  obtain ⟨w,hw,rfl⟩ := hz
  subst k
  apply bad
  let f : Fin (m+n) → I N := Fin.append (fun _ : Fin m => u) (fun _ : Fin n => v)
  refine ⟨f,w,?_,?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [f,hu,hv,hw]
  · rw [Fin.sum_univ_add]
    simpa [f] using s

theorem available (c : I N → Bool) (d : ℕ) (hd : 1 ≤ d) (hn : d ≤ N) (b : Bool) :
    has c b (1 / (d:ℚ)) ∨ has c (!b) (1 / (d:ℚ)) := by
  let v : I N := ⟨d,hd,hn⟩
  by_cases h : c v = b
  · exact Or.inl ⟨v,h,rfl⟩
  · exact Or.inr ⟨v,by cases b <;> cases e : c v <;> simp_all,rfl⟩

def room (c : I N → Bool) (b : Bool) (x : ℚ) := has c b x ∨ has c (!b) x

/-- Use two consecutive coefficients with multiplicities selected by division. -/
theorem interpolate (bad : ¬ wins k c) (hk : 0 < k) (D M : ℕ)
    (P : ∀ j : ℕ, 1 ≤ j → j ≤ M → has c (!b) (j*x))
    (lo : k ≤ D) (hi : D ≤ M*k) (h : room c b (D*x)) : has c b (D*x) := by
  rcases h with h|h
  · exact h
  exfalso
  let a := D / k
  let r := D % k
  have ha : 1 ≤ a := (Nat.le_div_iff_mul_le hk).mpr (by simpa)
  have hr : r < k := Nat.mod_lt _ hk
  have E : r + k*a = D := Nat.mod_add_div _ _
  by_cases h0 : r = 0
  · have hm : a ≤ M := Nat.le_of_mul_le_mul_left (by nlinarith) hk
    refine combo bad (P a ha hm) (P a ha hm) h k 0 (by omega) ?_
    rw [← E,h0]
    push_cast
    ring
  have hm : a+1 ≤ M := by
    by_contra! ht
    have := Nat.mul_le_mul_left k (show M ≤ a by omega)
    nlinarith [show 0 < r by omega]
  refine combo bad (P a ha (by omega)) (P (a+1) (by omega) hm) h (k-r) r (by omega) ?_
  rw [← E,Nat.cast_sub hr.le]
  push_cast
  ring
end Rado

namespace Rado
open Finset Combinatorics
/-- The dimension and the resulting upper bound precede the choice of colouring. -/
theorem progression :
    ∃ B : ℕ, 0 < B ∧ ∀ c : ℕ → Bool,
      ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a + 16*d ≤ B ∧
        ∀ j : ℕ, j ≤ 16 → c (a+j*d) = c a := by
  classical
  obtain ⟨ι,fi,hι⟩ := Line.exists_mono_in_high_dimension (Fin 17) Bool
  refine ⟨1+Fintype.card ι*16,by omega,?_⟩
  intro c
  obtain ⟨l,b,h⟩ := hι (fun v => c (1+∑ i,(v i).val))
  let s := univ.filter (fun i => l.idxFun i = none)
  let t := ∑ i ∈ sᶜ, (l 0 i).val
  have e (j : Fin 17) : 1 + ∑ i,(l j i).val = 1+t+j.val*s.card := by
    rw [← sum_add_sum_compl s]
    have e1 : ∑ i ∈ s, (l j i).val = s.card*j.val := by
      calc
        _ = ∑ _i ∈ s,j.val := sum_congr rfl (fun i hi => by
          rw [l.apply_none _ _ (mem_filter.mp hi).2])
        _ = _ := by simp
    have e2 : ∑ i ∈ sᶜ,(l j i).val = t := by
      apply sum_congr rfl
      intro i hi
      have hx : l.idxFun i ≠ none := by simpa [s] using hi
      obtain ⟨y,hy⟩ := Option.ne_none_iff_exists.mp hx
      rw [l.apply_some hy.symm,l.apply_some hy.symm]
    rw [e1,e2,mul_comm]
    omega
  refine ⟨1+t,s.card,by omega,card_pos.mpr ⟨l.proper.choose,mem_filter.mpr
    ⟨mem_univ _,l.proper.choose_spec⟩⟩,?_,?_⟩
  · have hx := e 16
    change 1 + ∑ i,(l 16 i).val = 1+t+16*s.card at hx
    rw [← hx]
    have hi := sum_le_sum (s:=univ) (fun i _ => show (l 16 i).val ≤ 16 by omega)
    simpa using hi
  · intro j hj
    have hj' := h (⟨j,by omega⟩ : Fin 17)
    have h0 := h 0
    simp only [e] at hj' h0
    simpa using hj'.trans h0.symm
end Rado

namespace Rado
open Finset
variable {N k : ℕ} {c : I N → Bool} {b : Bool} {x : ℚ}

def block (c : I N → Bool) (b : Bool) (x : ℚ) :=
  ∀ j : ℕ, 3 ≤ j → j ≤ 16 → has c b (j*x)

theorem seed (bad : ¬wins k c) (hk : 6 ≤ k) (u : ℚ)
    (ap : ∀ j : ℕ, j ≤ 16 → has c b (u+j*x))
    (R : ∀ j : ℕ, 1 ≤ j → j ≤ 16 → ∀ t : ℕ, 1 ≤ t → t ≤ k → room c b (j*(x/t))) :
    block c b x := by
  have S : ∀ j : ℕ, 1 ≤ j → j ≤ 16 → has c (!b) (j*(x/((k-1:ℕ):ℚ))) := by
    intro j hj h
    rcases R j hj h (k-1) (by omega) (by omega) with e|e
    · exfalso
      refine combo bad (ap 0 (by decide)) e (ap j h) 1 (k-1) (by omega) ?_
      have hn : ((k-1:ℕ):ℚ) ≠ 0 := by exact_mod_cast (show k-1 ≠ 0 by omega)
      push_cast
      field_simp
      ring
    · exact e
  intro j hj h
  have E : (j:ℚ)*x = ((j*(k-1):ℕ):ℚ)*(x/((k-1:ℕ):ℚ)) := by
    have hn : ((k-1:ℕ):ℚ) ≠ 0 := by exact_mod_cast (show k-1 ≠ 0 by omega)
    rw [Nat.cast_mul]
    field_simp
  have r := R j (by omega) h 1 (by omega) (by omega)
  simp only [Nat.cast_one,div_one] at r
  rw [E] at r ⊢
  exact interpolate bad (by omega) _ _ S
    (by have := Nat.mul_le_mul_right (k-1) hj; omega) (Nat.mul_le_mul h (by omega)) r

/-- The even remainder allows interpolation at every half-integer. -/
theorem halve (bad : ¬wins k c) (hk : 6 ≤ k) (hB : block c b x)
    (R : ∀ j : ℕ, 1 ≤ j → j ≤ 16 → ∀ t : ℕ, 1 ≤ t → t ≤ k → room c b (j*(x/t))) :
    block c b (x/2) := by
  obtain ⟨r,m,hr,hr',he⟩ : ∃ r m : ℕ, 1 ≤ r ∧ r ≤ 2 ∧ r+2*m=k :=
    ⟨k-2*((k-1)/2),(k-1)/2,by omega,by omega,by omega⟩
  have hm : 0 < m := by omega
  have S : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → has c (!b) (j*(x/((2*m:ℕ):ℚ))) := by
    intro j hj h
    rcases R j hj (by omega) (2*m) (by omega) (by omega) with e|e
    · exfalso
      refine combo bad (hB 3 (by decide) (by decide)) e
        (hB (3*r+j) (by omega) (by omega)) r (2*m) he ?_
      push_cast
      field_simp
    · exact e
  intro j hj h
  have E : (j:ℚ)*(x/2) = ((j*m:ℕ):ℚ)*(x/((2*m:ℕ):ℚ)) := by
    push_cast
    field_simp
  have r' := R j (by omega) h 2 (by omega) (by omega)
  norm_num at r'
  rw [E] at r' ⊢
  exact interpolate bad (by omega) _ _ S
    (by nlinarith [Nat.mul_le_mul_right m hj]) (by nlinarith [Nat.mul_le_mul_right m h]) r'
end Rado

namespace Rado
variable {N k : ℕ} {c : I N → Bool} {b : Bool} {x : ℚ}

theorem finish (bad : ¬wins k c) (hk : 6 ≤ k) (hB : block c b x)
    (R : ∀ p : ℕ, 1 ≤ p → p ≤ k → ∀ j : ℕ, 1 ≤ j → j ≤ 16 →
      ∀ t : ℕ, 1 ≤ t → t ≤ k → room c b (j*(x/p/t))) : False := by
  have H (i : ℕ) (hi : 2^i ≤ k) : block c b (x/((2^i:ℕ):ℚ)) := by
    induction i with
    | zero => simpa using hB
    | succ i ih =>
      rw [pow_succ] at hi ⊢
      rw [Nat.cast_mul,Nat.cast_ofNat,← div_div]
      exact halve bad hk (ih (by omega)) (R (2^i) (show 0 < (2:ℕ)^i by positivity) (by omega))
  let p := 2^(Nat.log 2 k)
  have hp : 0 < p := by unfold p; positivity
  have pl : p ≤ k := Nat.pow_log_le_self _ (by omega)
  have pu : k < p * 2 := by simpa [p,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have F := H (Nat.log 2 k) pl
  change block c b (x/p) at F
  refine combo bad (F 6 (by decide) (by decide)) (F 3 (by decide) (by decide))
    (hB 6 (by decide) (by decide)) (2*p-k) (2*k-2*p) (by omega) ?_
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  field_simp
  ring
end Rado

namespace Rado

/-- Represent a rational frequency by an allowed unit fraction. -/
theorem scale {A D m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ A)
    (hD : D = A.factorial) (t : ℕ) (ht : 1 ≤ t) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ D*t ∧ (1 : ℚ)/d = (m:ℚ)/D/t := by
  subst D
  obtain ⟨z,hz⟩ := Nat.dvd_factorial hm hm'
  have hf := Nat.factorial_pos A
  rw [hz] at hf
  have h : 0 < z := Nat.pos_of_mul_pos_left hf
  refine ⟨z*t,show 0 < z*t by positivity,Nat.mul_le_mul_right _ (by rw [hz];nlinarith),?_⟩
  rw [hz]
  push_cast
  field_simp
end Rado
