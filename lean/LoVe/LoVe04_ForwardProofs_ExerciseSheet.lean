/- Copyright © 2018–2023 Anne Baanen, Alexander Bentkamp, Jasmin Blanchette,
Johannes Hölzl, and Jannis Limperg. See `LICENSE.txt`. -/

import LoVe.LoVelib


/- # LoVe Exercise 4: Forward Proofs -/


set_option autoImplicit false
set_option tactic.hygienic false

namespace LoVe


/- ## Question 1: Connectives and Quantifiers

1.1. Supply structured proofs of the following theorems. -/

theorem I (a : Prop) :
  a → a :=
  assume ha : a
  show a from
    ha

theorem K (a b : Prop) :
  a → b → b :=
  assume ha : a
  assume hb : b
  show b from
    hb

theorem C (a b c : Prop) :
  (a → b → c) → b → a → c :=
  assume habc : a → b → c
  assume hb : b
  assume ha : a
  show c from
    by
      apply habc
      apply ha
      apply hb


theorem proj_fst (a : Prop) :
  a → a → a :=
  assume ha : a
  assume ha_ : a
  show a from ha

/- Please give a different answer than for `proj_fst`. -/

theorem proj_snd (a : Prop) :
  a → a → a :=
  assume ha : a
  assume ha_ : a
  show a from ha_

theorem some_nonsense (a b c : Prop) :
  (a → b → c) → a → (a → c) → b → c :=
  assume habc : a → b → c
  assume ha : a
  assume hac : a → c
  assume hb : b
  show c from
    by
      apply hac
      exact ha

/- 1.2. Supply a structured proof of the contraposition rule. -/

theorem contrapositive (a b : Prop) :
  (a → b) → ¬ b → ¬ a :=
  assume hab : a → b
  assume hnb : ¬b
  assume ha : a
  show False from
    by
      have hb : b := by
        apply hab ha
      apply hnb hb

/- 1.3. Supply a structured proof of the distributivity of `∀` over `∧`. -/

theorem forall_and {α : Type} (p q : α → Prop) :
  (∀x, p x ∧ q x) ↔ (∀x, p x) ∧ (∀x, q x) :=
  Iff.intro
    (
      assume hfa : (∀x, p x ∧ q x)
      have hal : (∀x, p x) :=
        fix x : α
        (hfa x).left
      have har : (∀x, q x) :=
        fix x : α
        (hfa x).right
      show (∀x, p x) ∧ (∀x, q x) from And.intro hal har
    )
    (
      assume haf : (∀x, p x) ∧ (∀x, q x)
      show (∀x, p x ∧ q x) from
        fix x : α
        And.intro (haf.left x) (haf.right x)
    )

/- 1.4 (**optional**). Supply a structured proof of the following property,
which can be used to pull a `∀` quantifier past an `∃` quantifier. -/

theorem forall_exists_of_exists_forall {α : Type} (p : α → α → Prop) :
  (∃x, ∀y, p x y) → (∀y, ∃x, p x y) :=
  assume hef : (∃x, ∀y, p x y)
  fix y' : α
  Exists.elim hef (
    assume x' : α
    assume hfp : (∀y, p x' y)
    show (∃x, p x y') from
      Exists.intro x' (hfp y')
  )

-- gemini's great solution below
theorem forall_exists_of_exists_forall_tactic' {α : Type} (p : α → α → Prop) :
  (∃ x, ∀ y, p x y) → (∀ y, ∃ x, p x y) := by
  -- 1. Unpack the existential and the universal proof simultaneously
  intro h
  rcases h with ⟨x_witness, h_universal⟩

  -- 2. Handle the universal quantifier in the goal
  intro y_target

  -- 3. Provide the witness and the proof
  use x_witness
  exact h_universal y_target

/- ## Question 2: Chain of Equalities

2.1. Write the following proof using `calc`.

      (a + b) * (a + b)
    = a * (a + b) + b * (a + b)
    = a * a + a * b + b * a + b * b
    = a * a + a * b + a * b + b * b
    = a * a + 2 * a * b + b * b

Hint: This is a difficult question. You might need the tactics `simp` and
`ac_rfl` and some of the theorems `mul_add`, `add_mul`, `add_comm`, `add_assoc`,
`mul_comm`, `mul_assoc`, , and `Nat.two_mul`. -/

#check mul_add
#check add_mul
#check add_comm
#check add_assoc
#check mul_comm
#check mul_assoc
#check Nat.two_mul

theorem binomial_square (a b : ℕ) :
  (a + b) * (a + b) = a * a + 2 * a * b + b * b :=
  calc
    (a + b) * (a + b) = (a + b) * a + (a + b) * b :=
      by rw[mul_add]
    _ = a * a + b * a + (a + b) * b :=
      by rw[add_mul]
    _ = a * a + b * a + a * b + b * b :=
      by
        simp[add_mul]
        ac_rfl
    _ = a * a + a * b + a * b + b * b :=
      by simp[mul_comm] -- Q: neden rw calismadi?
    _ = a * a + 2 * (a * b) + b * b :=
      by
        simp[Nat.two_mul]
        ac_rfl
    _ = a * a + 2 * a * b + b * b :=
      by ac_rfl

/- 2.2 (**optional**). Prove the same argument again, this time as a structured
proof, with `have` steps corresponding to the `calc` equations. Try to reuse as
much of the above proof idea as possible, proceeding mechanically. -/

theorem binomial_square₂ (a b : ℕ) :
  (a + b) * (a + b) = a * a + 2 * a * b + b * b :=
  sorry


/- ## Question 3 (**optional**): One-Point Rules

3.1 (**optional**). Prove that the following wrong formulation of the one-point
rule for `∀` is inconsistent, using a structured proof. -/

axiom All.one_point_wrong {α : Type} (t : α) (P : α → Prop) :
  (∀x : α, x = t ∧ P x) ↔ P t

theorem All.proof_of_False :
  False :=
  sorry

/- 3.2 (**optional**). Prove that the following wrong formulation of the
one-point rule for `∃` is inconsistent, using a structured proof. -/

axiom Exists.one_point_wrong {α : Type} (t : α) (P : α → Prop) :
  (∃x : α, x = t → P x) ↔ P t

theorem Exists.proof_of_False :
  False :=
  sorry

end LoVe
