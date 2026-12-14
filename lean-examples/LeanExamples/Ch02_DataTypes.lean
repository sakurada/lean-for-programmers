-- Verification module for Chapter 2: Algebraic Data Types & Recursion
namespace Ch02

inductive Weekday where
  | sunday    : Weekday
  | monday    : Weekday
  | tuesday   : Weekday
  | wednesday : Weekday
  | thursday  : Weekday
  | friday    : Weekday
  | saturday  : Weekday
  deriving Repr, BEq

def isWeekend (d : Weekday) : Bool :=
  match d with
  | Weekday.sunday   => true
  | Weekday.saturday => true
  | _                => false

inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat
  deriving Repr, BEq

def MyNat.toNat : MyNat → Nat
  | .zero   => 0
  | .succ n => 1 + MyNat.toNat n

def MyNat.add : MyNat → MyNat → MyNat
  | .zero, m   => m
  | .succ n, m => .succ (MyNat.add n m)

def MyNat.mul : MyNat → MyNat → MyNat
  | .zero, _   => .zero
  | .succ n, m => MyNat.add m (MyNat.mul n m)

def two   : MyNat := .succ (.succ .zero)
def three : MyNat := .succ two

-- Leading dot notation examples (Section 2.2)
def leadingDotMyNat : MyNat := .zero
def leadingDotNat   : Nat   := .zero
def isZero (n : MyNat) : Bool := n == .zero

example : isZero .zero = true := rfl
example : isZero (.succ .zero) = false := rfl
example : (.zero : MyNat) = MyNat.zero := rfl

inductive MyList (α : Type) where
  | nil  : MyList α
  | cons : α → MyList α → MyList α
  deriving Repr, BEq

def MyList.toList {α : Type} : MyList α → List α
  | .nil       => []
  | .cons x xs => x :: MyList.toList xs

def MyList.length {α : Type} : MyList α → MyNat
  | .nil       => .zero
  | .cons _ xs => .succ (MyList.length xs)

def MyList.append {α : Type} : MyList α → MyList α → MyList α
  | .nil, ys       => ys
  | .cons x xs, ys => .cons x (MyList.append xs ys)

def MyList.reverse {α : Type} : MyList α → MyList α
  | .nil       => .nil
  | .cons x xs => MyList.append (MyList.reverse xs) (.cons x .nil)

def countDown : Nat → Nat
  | 0     => 0
  | n + 1 => countDown n

-- Exercise 2.1 solution
def MyNat.double : MyNat → MyNat
  | .zero   => .zero
  | .succ n => .succ (.succ (MyNat.double n))

def MyNat.pred : MyNat → MyNat
  | .zero   => .zero
  | .succ n => n

-- Exercise 2.2 solution
def MyList.map {α β : Type} (f : α → β) : MyList α → MyList β
  | .nil       => .nil
  | .cons x xs => .cons (f x) (MyList.map f xs)

def xs : MyList Nat := .cons 1 (.cons 2 (.cons 3 .nil))
def ys : MyList Nat := .cons 4 (.cons 5 .nil)

example : (MyNat.add two three).toNat = 5 := rfl
example : (MyNat.mul two three).toNat = 6 := rfl
example : (MyNat.double two).toNat = 4 := rfl
example : (MyNat.pred two).toNat = 1 := rfl
example : (MyList.append xs ys).toList = [1, 2, 3, 4, 5] := rfl
example : (MyList.reverse xs).toList = [3, 2, 1] := rfl
example : (MyList.reverse (MyList.reverse xs)).toList = [1, 2, 3] := rfl
example : (MyList.map (fun x => x * 10) xs).toList = [10, 20, 30] := rfl

end Ch02
