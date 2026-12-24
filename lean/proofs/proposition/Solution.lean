import Target
import Dyadic
open UnitRado

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨12,4,by decide,by decide,?_⟩
  intro k hk color
  let c (m : ℕ) : Bool := if h : 1 ≤ m ∧ m ≤ 12*k^2 then color ⟨m,h⟩ else false
  have ev (m : ℕ) (p : 1 ≤ m ∧ m ≤ 12*k^2) : c m = color ⟨m,p⟩ := dite_eq_left p
  by_contra bad
  apply finish (c:=c) _ hk
  intro y py uy rep
  obtain ⟨f,hf,e⟩ := rep
  apply bad
  refine ⟨fun i => ⟨f i,(hf i).1,(hf i).2.1⟩,⟨y,py,uy⟩,?_,e⟩
  intro i
  exact (ev _ ⟨(hf i).1,(hf i).2.1⟩).symm.trans ((hf i).2.2.trans (ev y ⟨py,uy⟩))
