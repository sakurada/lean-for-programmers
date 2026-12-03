-- Verification module for Chapter 10: List Program Proofs
import LeanExamples.Ch02_DataTypes
import LeanExamples.Ch09_NatProofs

namespace Ch10

open Ch02

theorem MyList.append_nil {α : Type} (xs : MyList α) :
    MyList.append xs .nil = xs := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    dsimp [MyList.append]
    rw [ih]

theorem MyList.append_assoc {α : Type} (xs ys zs : MyList α) :
    MyList.append (MyList.append xs ys) zs = MyList.append xs (MyList.append ys zs) := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    dsimp [MyList.append]
    rw [ih]

theorem MyList.reverse_append {α : Type} (xs ys : MyList α) :
    MyList.reverse (MyList.append xs ys) =
      MyList.append (MyList.reverse ys) (MyList.reverse xs) := by
  induction xs with
  | nil =>
    dsimp [MyList.append, MyList.reverse]
    rw [MyList.append_nil]
  | cons x xs ih =>
    dsimp [MyList.append, MyList.reverse]
    rw [ih]
    rw [MyList.append_assoc]

theorem MyList.reverse_reverse {α : Type} (xs : MyList α) :
    MyList.reverse (MyList.reverse xs) = xs := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    dsimp [MyList.reverse]
    rw [MyList.reverse_append]
    rw [ih]
    rfl

-- Exercise 10.1 solution
theorem MyList.length_append {α : Type} (xs ys : MyList α) :
    MyList.length (MyList.append xs ys) =
      MyNat.add (MyList.length xs) (MyList.length ys) := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    dsimp [MyList.append, MyList.length, MyNat.add]
    rw [ih]

-- Exercise 10.2 solution
theorem MyList.length_reverse {α : Type} (xs : MyList α) :
    MyList.length (MyList.reverse xs) = MyList.length xs := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    dsimp [MyList.reverse]
    rw [MyList.length_append]
    dsimp [MyList.length]
    rw [ih]
    rw [Ch09.MyNat.add_succ]
    rw [Ch09.MyNat.add_zero]

end Ch10
