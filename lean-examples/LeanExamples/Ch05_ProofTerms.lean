-- Verification module for Chapter 5: Propositional Proof Terms
namespace Ch05

theorem imp_self_demo (P : Prop) : P → P :=
  fun hp => hp

theorem imp_trans (P Q R : Prop) : (P → Q) → (Q → R) → (P → R) :=
  fun hpq hqr hp => hqr (hpq hp)

theorem and_comm_demo (P Q : Prop) : P ∧ Q → Q ∧ P :=
  fun h => And.intro h.right h.left

theorem or_comm_demo (P Q : Prop) : P ∨ Q → Q ∨ P :=
  fun h =>
    match h with
    | Or.inl hp => Or.inr hp
    | Or.inr hq => Or.inl hq

theorem contrapositive (P Q : Prop) : (P → Q) → (¬Q → ¬P) :=
  fun hpq hnq hp => hnq (hpq hp)

theorem from_contradiction (P Q : Prop) : P ∧ ¬P → Q :=
  fun h => False.elim (h.right h.left)

theorem and_or_distrib (P Q R : Prop) : P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) :=
  fun h =>
    match h.right with
    | Or.inl hq => Or.inl (And.intro h.left hq)
    | Or.inr hr => Or.inr (And.intro h.left hr)

-- Exercise 5.1 solution
theorem curry_prop (P Q R : Prop) : (P ∧ Q → R) → (P → Q → R) :=
  fun h hp hq => h (And.intro hp hq)

-- Exercise 5.2 solution
theorem or_elim_demo (P Q R : Prop) : (P → R) → (Q → R) → (P ∨ Q → R) :=
  fun hpr hqr hpq =>
    match hpq with
    | Or.inl hp => hpr hp
    | Or.inr hq => hqr hq

-- Exercise 5.3 solution
theorem double_neg_intro (P : Prop) : P → ¬¬P :=
  fun hp hnp => hnp hp

end Ch05
