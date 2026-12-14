-- Verification module for Chapter 7: Dependent Types
import LeanExamples.Ch02_DataTypes

namespace Ch07

open Ch02

def myId (α : Type) (x : α) : α :=
  x

abbrev NatOrString : Bool → Type
  | true  => Nat
  | false => String

def defaultValue (b : Bool) : NatOrString b :=
  match b with
  | true  => 0
  | false => "empty"

inductive MyVec (α : Type) : MyNat → Type where
  | nil  : MyVec α .zero
  | cons : {n : MyNat} → α → MyVec α n → MyVec α (.succ n)
  deriving Repr

def MyVec.head {α : Type} {n : MyNat} : MyVec α (.succ n) → α
  | .cons x _ => x

def MyVec.append {α : Type} {n m : MyNat} :
    MyVec α n → MyVec α m → MyVec α (MyNat.add n m)
  | .nil, ys       => ys
  | .cons x xs, ys => .cons x (MyVec.append xs ys)

def someVec : (n : MyNat) × MyVec Nat n :=
  ⟨.succ (.succ .zero), .cons 1 (.cons 2 .nil)⟩

-- Exercise 7.1 solution
def MyVec.tail {α : Type} {n : MyNat} : MyVec α (.succ n) → MyVec α n
  | .cons _ xs => xs

-- Exercise 7.2 solution
def MyVec.map {α β : Type} {n : MyNat} (f : α → β) : MyVec α n → MyVec β n
  | .nil       => .nil
  | .cons x xs => .cons (f x) (MyVec.map f xs)

def sv0 : MyVec String .zero                 := .nil
def sv1 : MyVec String (.succ .zero)         := .cons "Lean" .nil
def sv2 : MyVec String (.succ (.succ .zero)) := .cons "Hello" (.cons "Lean" .nil)

def v1 : MyVec Nat (.succ .zero) := .cons 10 .nil
def v2 : MyVec Nat (.succ (.succ .zero)) := .cons 20 (.cons 30 .nil)

example : defaultValue true = 0 := rfl
example : defaultValue false = "empty" := rfl
example : MyVec.head sv2 = "Hello" := rfl
example : MyVec.tail sv2 = sv1 := rfl
example : MyVec.tail sv1 = sv0 := rfl
example : MyVec.head v2 = 20 := rfl
example : MyVec.head (MyVec.tail v2) = 30 := rfl
example : MyVec.head (MyVec.map (fun x => x * 10) v2) = 200 := rfl

end Ch07
