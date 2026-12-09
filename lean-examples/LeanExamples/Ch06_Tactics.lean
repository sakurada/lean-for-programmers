-- Verification module for Chapter 6: Interactive Proofs with Tactics
namespace Ch06

-- Section 6.1: bullets for subgoals created by constructor
theorem example_bullet (P Q : Prop) :
    (P → P) ∧ (Q → Q) := by
  constructor
  · intro hp
    exact hp
  · intro hq
    exact hq

theorem and_or_distrib_tactic (P Q R : Prop) :
    P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := by
  intro h
  cases h with
  | intro hp hqr =>
    cases hqr with
    | inl hq =>
      left
      constructor
      · exact hp
      · exact hq
    | inr hr =>
      right
      exact And.intro hp hr

theorem imp_trans_tactic (P Q R : Prop) : (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  apply hqr
  apply hpq
  exact hp

theorem imp_trans_forward (P Q R : Prop) : (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  have hq : Q := hpq hp
  have hr : R := hqr hq
  exact hr

-- Exercise 6.1 solution
theorem or_comm_tactic (P Q : Prop) : P ∨ Q → Q ∨ P := by
  intro h
  cases h with
  | inl hp =>
    right
    exact hp
  | inr hq =>
    left
    exact hq

-- Exercise 6.2 solution
theorem contrapositive_tactic (P Q : Prop) : (P → Q) → (¬Q → ¬P) := by
  intro hpq hnq hp
  apply hnq
  apply hpq
  exact hp

-- Exercise 6.3 solution
theorem de_morgan_1 (P Q : Prop) : ¬(P ∨ Q) → ¬P ∧ ¬Q := by
  intro h
  constructor
  · intro hp
    apply h
    left
    exact hp
  · intro hq
    apply h
    right
    exact hq

end Ch06
