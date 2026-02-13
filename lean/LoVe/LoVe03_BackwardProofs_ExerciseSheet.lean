/- Copyright © 2018–2023 Anne Baanen, Alexander Bentkamp, Jasmin Blanchette,
Johannes Hölzl, and Jannis Limperg. See `LICENSE.txt`. -/

import LoVe.LoVe03_BackwardProofs_Demo


/- # LoVe Exercise 3: Backward Proofs

Replace the placeholders (e.g., `:= sorry`) with your solutions. -/


set_option autoImplicit false
set_option tactic.hygienic false

namespace LoVe

namespace BackwardProofs


/- ## Question 1: Connectives and Quantifiers

1.1. Carry out the following proofs using basic tactics.

Hint: Some strategies for carrying out such proofs are described at the end of
Section 3.3 in the Hitchhiker's Guide. -/

theorem I (a : Prop) :
  a → a := by
  intro ha
  exact ha

theorem K (a b : Prop) :
  a → b → b := by
  intro ha hb
  exact hb

theorem C (a b c : Prop) :
  (a → b → c) → b → a → c := by
  intro habc hb ha
  apply habc
  apply ha
  apply hb

theorem proj_fst (a : Prop) :
  a → a → a := by
  intro ha hha
  apply ha

/- Please give a different answer than for `proj_fst`: -/

theorem proj_snd (a : Prop) :
  a → a → a := by
  intro ha hha
  apply hha

theorem some_nonsense (a b c : Prop) :
  (a → b → c) → a → (a → c) → b → c := by
  intro habc ha hac hb
  apply hac
  apply ha

/- 1.2. Prove the contraposition rule using basic tactics. -/

theorem contrapositive (a b : Prop) :
  (a → b) → ¬ b → ¬ a := by
  intro hab
  rw [Not]
  intro hbf
  rw [Not]
  intro ha
  apply hbf
  apply hab
  apply ha

/- 1.3. Prove the distributivity of `∀` over `∧` using basic tactics.

Hint: This exercise is tricky, especially the right-to-left direction. Some
forward reasoning, like in the proof of `and_swap_braces` in the lecture, might
be necessary. -/

theorem forall_and {α : Type} (p q : α → Prop) :
  (∀x, p x ∧ q x) ↔ (∀x, p x) ∧ (∀x, q x) := by
  apply Iff.intro
  {
    intro hpxqx
    apply And.intro
    · intro x
      exact (hpxqx x).left
    · intro x
      exact (hpxqx x).right
  }
  {
    intro hpxqx
    intro x
    apply And.intro
    · exact hpxqx.left x
    · exact hpxqx.right x
  }


/- ## Question 2: Natural Numbers

2.1. Prove the following recursive equations on the first argument of the
`mul` operator defined in lecture 1. -/

#check mul

theorem mul_zero (n : ℕ) :
  mul 0 n = 0 := by
  induction n with
  | zero       => rfl
  | succ n' ih => simp [mul, ih]

theorem succ_add (m n : ℕ) :
  add m (Nat.succ n) = Nat.succ (add m n) := by rw [← add]

#check add_succ
theorem mul_succ (m n : ℕ) :
  mul (Nat.succ m) n = add (mul m n) n := by
  induction n with
  | zero       => rfl
  | succ n' ih =>
    rw [mul]
    rw [ih]
    rw [mul]
    rw [add_succ]
    rw [succ_add]
    ac_rfl


/- 2.2. Prove commutativity and associativity of multiplication using the
`induction` tactic. Choose the induction variable carefully. -/

theorem mul_comm (m n : ℕ) :
  mul m n = mul n m := by
  induction n with
  | zero       => simp [mul, mul_zero]
  | succ n' ih => simp [mul, mul_succ, ih, add_comm]

theorem mul_assoc (l m n : ℕ) :
  mul (mul l m) n = mul l (mul m n) := by
  induction n with
  | zero       => rfl
  | succ n' ih => simp [mul, mul_add, ih]

/- 2.3. Prove the symmetric variant of `mul_add` using `rw`. To apply
commutativity at a specific position, instantiate the rule by passing some
arguments (e.g., `mul_comm _ l`). -/

theorem add_mul (l m n : ℕ) :
  mul (add l m) n = add (mul n l) (mul n m) := by
  induction n with
  | zero       =>
    simp [mul_zero]
    rfl
  | succ n' ih =>
    rw [mul]
    rw [ih]
    rw [mul_comm (Nat.succ n') _, mul_comm (Nat.succ n') _]
    rw [mul, mul]
    rw [add_assoc, add_assoc]
    rw [mul_comm n' l, mul_comm n' m]
    ac_rfl

/- ## Question 3 (**optional**): Intuitionistic Logic

Intuitionistic logic is extended to classical logic by assuming a classical
axiom. There are several possibilities for the choice of axiom. In this
question, we are concerned with the logical equivalence of three different
axioms: -/

def ExcludedMiddle : Prop :=
  ∀a : Prop, a ∨ ¬ a

def Peirce : Prop :=
  ∀a b : Prop, ((a → b) → a) → a

def DoubleNegation : Prop :=
  ∀a : Prop, (¬¬ a) → a

/- For the proofs below, avoid using theorems from Lean's `Classical` namespace.

3.1 (**optional**). Prove the following implication using tactics.

Hint: You will need `Or.elim` and `False.elim`. You can use
`rw [ExcludedMiddle]` to unfold the definition of `ExcludedMiddle`,
and similarly for `Peirce`. -/

theorem Peirce_of_EM :
  ExcludedMiddle → Peirce := by
  rw [ExcludedMiddle, Peirce]
  intro hem a b
  apply Or.elim (hem a)
  · intro ha
    intro haba
    exact ha
  · intro hna
    intro haba
    apply haba
    intro ha
    apply False.elim (hna ha)

/- 3.2 (**optional**). Prove the following implication using tactics. -/

theorem DN_of_Peirce :
  Peirce → DoubleNegation := by
  rw [Peirce, DoubleNegation]
  intro hp a hnna
  apply hp a False
  intro hna
  apply False.elim (hnna hna)

/- We leave the remaining implication for the homework: -/

namespace SorryTheorems

theorem EM_of_DN :
  DoubleNegation → ExcludedMiddle := by
  rw [DoubleNegation, ExcludedMiddle]
  intro hdn a
  apply (hdn (a ∨ ¬a))
  intro hnem
  have hna : ¬a := by
    intro ha
    apply hnem
    apply Or.inl
    exact ha
  apply hnem
  apply Or.inr
  exact hna

end SorryTheorems

end BackwardProofs

end LoVe
