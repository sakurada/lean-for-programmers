-- Verification module for Chapter 1: Basics & Type System
namespace Ch01

def greeting : String := "Hello"

def double (n : Nat) : Nat :=
  n * 2

def add (x : Nat) (y : Nat) : Nat :=
  x + y

def triple (n : Nat) := n * 3
def addOne n := n + 1

def add10 : Nat → Nat := add 10

def applyTwice (f : Nat → Nat) (x : Nat) : Nat :=
  f (f x)

def composeNat (g : Nat → Nat) (f : Nat → Nat) : Nat → Nat :=
  fun x => g (f x)

def doubleThenAdd1 := composeNat (fun x => x + 1) (fun x => x * 2)

def squareSum (a b : Nat) : Nat :=
  let a2 := a * a
  let b2 := b * b
  a2 + b2

def pair : Nat × String := (42, "answer")

def swap (p : Nat × String) : String × Nat :=
  (p.2, p.1)

-- Exercise 1.1 solution
def applyThrice (f : Nat → Nat) (x : Nat) : Nat :=
  f (f (f x))

-- Exercise 1.2 solution
def uncurryNat (f : Nat → Nat → Nat) : (Nat × Nat) → Nat :=
  fun p => f p.1 p.2

example : double 21 = 42 := rfl
example : add10 32 = 42 := rfl
example : applyTwice (fun x => x + 3) 10 = 16 := rfl
example : doubleThenAdd1 10 = 21 := rfl
example : squareSum 3 4 = 25 := rfl
example : applyThrice (fun x => x + 2) 10 = 16 := rfl
example : uncurryNat (fun x y => x * 10 + y) (3, 7) = 37 := rfl

end Ch01
