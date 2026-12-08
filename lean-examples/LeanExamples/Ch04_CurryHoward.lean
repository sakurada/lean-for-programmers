-- Verification module for Chapter 4: Curry-Howard Correspondence
namespace Ch04

def answer : Nat := 42
def addOne (n : Nat) : Nat := n + 1

theorem true_holds : True := True.intro

example : True := True.intro

example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q :=
  And.intro hp hq

-- Exercise 4.1 solution
section Exercise4_1
variable (P Q : Prop) (hp : P) (hq : Q)

example : P ∧ Q :=
  And.intro hp hq

example : P ∨ Q :=
  Or.inl hp

example : (P ∨ Q) ∧ (Q ∧ True) :=
  And.intro (Or.inl hp) (And.intro hq True.intro)
end Exercise4_1

end Ch04
