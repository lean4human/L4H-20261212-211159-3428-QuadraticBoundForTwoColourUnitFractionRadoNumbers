import Target
namespace UnitRado
def Ban (x y z w : Bool) : Prop := x = y → z ≠ x → w ≠ x → False
def Dense (v x3 x6 x12 x24 x4 x8 x2 : Bool) : Prop :=
  (x3 = v ∨ x6 = v) ∧
  (x3 = v ∨ x12 = v) ∧
  (x3 = v ∨ x24 = v) ∧
  (x6 = v ∨ x12 = v) ∧
  (x6 = v ∨ x24 = v) ∧
  (x12 = v ∨ x24 = v) ∧
  (x3 = v ∨ x4 = v) ∧ (x6 = v ∨ x4 = v) ∧ (x12 = v ∨ x4 = v) ∧
  (x6 = v ∨ x8 = v) ∧ (x12 = v ∨ x8 = v) ∧
  (x3 = v ∨ x2 = v) ∧ (x24 = v ∨ x4 = v) ∧ (x24 = v ∨ x8 = v)
def Valid (x2 x3 x4 x6 x8 x12 x24 : Bool) : Prop :=
    Ban x4 x24 x6 x2 →
    Ban x8 x24 x12 x6 →
    Ban x2 x3 x6 x4 →
    Ban x3 x4 x12 x6 →
    Ban x3 x4 x12 x8 →
    Ban x3 x12 x4 x2 →
    Ban x3 x24 x4 x2 →
    Ban x4 x12 x6 x3 →
    Ban x6 x8 x24 x12 →
    Ban x6 x24 x12 x4 →
    Dense true x3 x6 x12 x24 x4 x8 x2 ∨ Dense false x3 x6 x12 x24 x4 x8 x2
theorem check0 : ∀ a b c d : Bool, Valid false false false a b c d := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Valid, Ban, Dense]
theorem check1 : ∀ a b c d : Bool, Valid false false true a b c d := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Valid, Ban, Dense]
theorem check2 : ∀ a b c d : Bool, Valid false true false a b c d := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Valid, Ban, Dense]
theorem check3 : ∀ a b c d : Bool, Valid false true true a b c d := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Valid, Ban, Dense]
theorem check4 : ∀ a b c d : Bool, Valid true false false a b c d := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Valid, Ban, Dense]
theorem check5 : ∀ a b c d : Bool, Valid true false true a b c d := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Valid, Ban, Dense]
theorem check6 : ∀ a b c d : Bool, Valid true true false a b c d := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Valid, Ban, Dense]
theorem check7 : ∀ a b c d : Bool, Valid true true true a b c d := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Valid, Ban, Dense]
theorem force : ∀ (x2 x3 x4 x6 x8 x12 x24 : Bool),
    Ban x4 x24 x6 x2 →
    Ban x8 x24 x12 x6 →
    Ban x2 x3 x6 x4 →
    Ban x3 x4 x12 x6 →
    Ban x3 x4 x12 x8 →
    Ban x3 x12 x4 x2 →
    Ban x3 x24 x4 x2 →
    Ban x4 x12 x6 x3 →
    Ban x6 x8 x24 x12 →
    Ban x6 x24 x12 x4 →
    Dense true x3 x6 x12 x24 x4 x8 x2 ∨ Dense false x3 x6 x12 x24 x4 x8 x2 := by
  intro x2 x3 x4
  cases x2 <;> cases x3 <;> cases x4
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
end UnitRado
