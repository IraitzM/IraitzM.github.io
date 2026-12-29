-- First steps in Lean, with Bell correlations
-- Lean 4.37.1, no imports needed.

def alwaysFalse (_ : Bool) : Bool := false

#check alwaysFalse    -- alwaysFalse : Bool → Bool
#eval alwaysFalse true    -- false

abbrev wins (alice bob : Bool → Bool) (x y : Bool) : Prop :=
  (alice x != bob y) = (x && y)

#check wins alwaysFalse alwaysFalse false false

#eval (decide (wins alwaysFalse alwaysFalse false false),
       decide (wins alwaysFalse alwaysFalse false true),
       decide (wins alwaysFalse alwaysFalse true false),
       decide (wins alwaysFalse alwaysFalse true true))
-- (true, true, true, false)

theorem firstWin : wins alwaysFalse alwaysFalse false false := by
  rfl

#check firstWin

theorem threeWins :
    wins alwaysFalse alwaysFalse false false ∧
    wins alwaysFalse alwaysFalse false true ∧
    wins alwaysFalse alwaysFalse true false :=
  ⟨firstWin, rfl, rfl⟩

theorem and_commutative (p q : Prop) : p ∧ q → q ∧ p :=
  fun h => ⟨h.right, h.left⟩

def prBox (s x y : Bool) : Bool × Bool :=
  (s, s != (x && y))

#eval prBox false true true    -- (false, true)
#eval prBox true true true     -- (true, false)

theorem cancelBit (s t : Bool) : (s != (s != t)) = t := by
  cases s
  · cases t <;> rfl
  · cases t <;> rfl

theorem prBox_wins (s x y : Bool) :
    ((prBox s x y).1 != (prBox s x y).2) = (x && y) := by
  exact cancelBit s (x && y)

theorem no_local_deterministic_strategy_wins_all
    (alice bob : Bool → Bool) :
    ¬ (wins alice bob false false ∧
       wins alice bob false true ∧
       wins alice bob true false ∧
       wins alice bob true true) := by
  intro h
  obtain ⟨h00, h01, h10, h11⟩ := h
  simp [wins] at h00 h01 h10 h11
  apply h11
  rw [h10, ← h00, h01]

example : ∃ u0 u1 v0 v1 : Rat,
    u0 * v0 = 1 ∧ u0 * v1 = 0 ∧ u1 * v0 = 0 ∧ u1 * v1 = 0 := by
  exact ⟨1, 0, 1, 0, by simp⟩

#check Rat.mul_eq_zero
-- Rat.mul_eq_zero {a b : Rat} : a * b = 0 ↔ a = 0 ∨ b = 0

theorem bell_amplitudes_not_product :
    ¬ ∃ u0 u1 v0 v1 : Rat,
      u0 * v0 = 1 ∧ u0 * v1 = 0 ∧ u1 * v0 = 0 ∧ u1 * v1 = 1 := by
  intro h
  obtain ⟨u0, u1, v0, v1, h00, h01, _h10, h11⟩ := h

  have hu0 : u0 ≠ 0 := by
    intro hz
    rw [hz] at h00
    simp at h00

  have eitherZero : u0 = 0 ∨ v1 = 0 := Rat.mul_eq_zero.mp h01
  have hv1 : v1 = 0 := eitherZero.resolve_left hu0
  rw [hv1] at h11
  simp at h11
