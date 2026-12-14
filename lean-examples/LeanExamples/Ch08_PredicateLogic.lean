-- Verification module for Chapter 8: Predicate Logic & Equality
import LeanExamples.Ch02_DataTypes

namespace Ch08

open Ch02

def IsZero (n : MyNat) : Prop :=
  n = .zero

-- = vs == examples (Section 8.1)
example : (1 == 1) = true := rfl
example : (1 == 2) = false := rfl
example : decide (1 = 1) = true := rfl
example : decide (1 = 2) = false := rfl

theorem forall_demo (α : Type) (P Q : α → Prop) :
    (∀ x, P x → Q x) → (∀ x, P x) → (∀ x, Q x) :=
  fun hpq hp x => hpq x (hp x)

theorem forall_demo_tactic (α : Type) (P Q : α → Prop) :
    (∀ x, P x → Q x) → (∀ x, P x) → (∀ x, Q x) := by
  intro hpq hp x
  apply hpq x
  exact hp x

-- Quantifying over values vs types (Section 8.2)
theorem self_eq_nat : ∀ (x : Nat), x = x :=
  fun _ => rfl

theorem self_eq_any : ∀ (α : Type), ∀ (x : α), x = x :=
  fun _ _ => rfl

theorem exists_zero : ∃ (n : MyNat), n = .zero :=
  Exists.intro .zero rfl

theorem exists_zero_tactic : ∃ (n : MyNat), n = .zero := by
  exists .zero

theorem exists_and_left_demo (α : Type) (P Q : α → Prop) :
    (∃ x, P x ∧ Q x) → (∃ x, P x) :=
  fun h =>
    match h with
    | Exists.intro w hw => Exists.intro w hw.left

theorem exists_and_left_demo_tactic (α : Type) (P Q : α → Prop) :
    (∃ x, P x ∧ Q x) → (∃ x, P x) := by
  intro h
  cases h with
  | intro w hw =>
    exists w
    exact hw.left

theorem one_plus_one :
    MyNat.add (.succ .zero) (.succ .zero) = .succ (.succ .zero) := by
  rfl

theorem add_zero_left (n : MyNat) : MyNat.add .zero n = n := by
  rfl

theorem eq_symm_demo (α : Type) (a b : α) (h : a = b) : b = a := by
  rw [h]

theorem eq_trans_demo (α : Type) (a b c : α) (h1 : a = b) (h2 : b = c) : a = c := by
  rw [h1]
  rw [h2]

theorem eq_rw_rev (α : Type) (f : α → α) (a b : α) (h : a = b) : f b = f a := by
  rw [← h]

-- Exercise 8.1 solution
theorem exists_or_demo (α : Type) (P Q : α → Prop) :
    (∃ x, P x ∨ Q x) → (∃ x, P x) ∨ (∃ x, Q x) := by
  intro h
  cases h with
  | intro w hw =>
    cases hw with
    | inl hp =>
      left
      exists w
    | inr hq =>
      right
      exists w

-- Exercise 8.2 solution
theorem exists_list_len_two :
    ∃ (xs : MyList Nat), MyList.length xs = .succ (.succ .zero) := by
  exists .cons 1 (.cons 2 .nil)

-- Exercise 8.3 solution
theorem rw_practice (α β : Type) (f : α → β) (a b : α) (c : β)
    (h1 : a = b) (h2 : f b = c) : f a = c := by
  rw [h1]
  exact h2

end Ch08
