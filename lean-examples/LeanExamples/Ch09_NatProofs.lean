-- Verification module for Chapter 9: Natural Number Proofs & Induction
import LeanExamples.Ch02_DataTypes

namespace Ch09

open Ch02

theorem add_zero_left (n : MyNat) : MyNat.add .zero n = n := by
  rfl

theorem MyNat.add_zero (n : MyNat) : MyNat.add n .zero = n := by
  induction n with
  | zero =>
    rfl
  | succ k ih =>
    dsimp [MyNat.add]
    rw [ih]

theorem MyNat.add_zero_rec : (n : MyNat) → MyNat.add n .zero = n
  | .zero   => rfl
  | .succ k => congrArg MyNat.succ (MyNat.add_zero_rec k)

-- congrArg example (Section 9.3)
example (a b : Nat) (h : a = b) :
    Nat.succ a = Nat.succ b :=
  congrArg Nat.succ h

theorem MyNat.add_succ (n m : MyNat) :
    MyNat.add n (.succ m) = .succ (MyNat.add n m) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [MyNat.add]
    rw [ih]

theorem MyNat.add_comm (n m : MyNat) :
    MyNat.add n m = MyNat.add m n := by
  induction n with
  | zero =>
    dsimp [MyNat.add]
    rw [MyNat.add_zero]
  | succ k ih =>
    dsimp [MyNat.add]
    rw [ih]
    rw [MyNat.add_succ]

-- Exercise 9.1 solution
theorem MyNat.add_assoc (a b c : MyNat) :
    MyNat.add (MyNat.add a b) c = MyNat.add a (MyNat.add b c) := by
  induction a with
  | zero =>
    rfl
  | succ k ih =>
    dsimp [MyNat.add]
    rw [ih]

-- Exercise 9.2 solution
theorem MyNat.double_eq_add (n : MyNat) :
    MyNat.double n = MyNat.add n n := by
  induction n with
  | zero =>
    rfl
  | succ k ih =>
    dsimp [MyNat.double, MyNat.add]
    rw [MyNat.add_succ]
    rw [ih]

end Ch09
