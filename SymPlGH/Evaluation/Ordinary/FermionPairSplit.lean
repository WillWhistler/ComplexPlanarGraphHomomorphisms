module

public import SymPlGH.Evaluation.Ordinary.FermionicFibre

/-!
# A fixed-point-free involution splits a type into pairs

Lemma 17.16: `f` moves every label, so `J` is the disjoint union of the pairs `{b, f ⊗ b}`, and `J_0`
contains one label of each pair. For an involution `σ` of a type without fixed points, the
classes `{x, σ x}` form the quotient `PairQuot σ` (`pairSetoid`), and choosing one representative in each class
identifies the type with `PairQuot σ × Bool` (`pairSplit`): the representative of a class is `(c, false)`, its
partner `(c, true)`, and `σ` exchanges the two (`pairSplit_flip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

variable {α : Type} (σ : α → α) (hσ : ∀ x, σ (σ x) = x)

/-- **The pairs of an involution**: `x` and `y` are related when `y = x` or `y = σ x`. -/
def pairSetoid : Setoid α where
  r x y := y = x ∨ y = σ x
  iseqv :=
    { refl := fun x => Or.inl rfl
      symm := by
        intro x y h
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, hσ])
      trans := by
        intro x y z hxy hyz
        rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
        · exact Or.inl (hyz.trans hxy)
        · exact Or.inr (by rw [hyz, hxy])
        · exact Or.inr (hyz.trans hxy)
        · exact Or.inl (by rw [hyz, hxy, hσ]) }

/-- **The classes of the pairs of an involution.** -/
abbrev PairQuot : Type := Quotient (pairSetoid σ hσ)

/-- `PairQuot σ hσ` is finite. -/
instance pairQuot_fintype [Fintype α] : Fintype (PairQuot σ hσ) := by
  classical
  exact Quotient.fintype _

/-- Equality on `PairQuot σ hσ` is decidable. -/
instance pairQuot_decEq : DecidableEq (PairQuot σ hσ) := Classical.decEq _

/-- Two points have the same pair class iff they are equal or swapped by the involution. -/
theorem pairQuot_eq_iff {x y : α} :
    (Quotient.mk (pairSetoid σ hσ) x = Quotient.mk (pairSetoid σ hσ) y) ↔ (y = x ∨ y = σ x) :=
  Quotient.eq

/-- A point and its image under the involution have the same pair class. -/
theorem pairQuot_mk_flip (x : α) :
    Quotient.mk (pairSetoid σ hσ) (σ x) = Quotient.mk (pairSetoid σ hσ) x :=
  (pairQuot_eq_iff σ hσ).mpr (Or.inr (hσ x).symm)

/-- The representative of a class. -/
def pairRep (c : PairQuot σ hσ) : α := Quotient.out c

/-- The representative of the pair class of `x` is `x` or its image under the involution. -/
theorem pairRep_mk (x : α) : pairRep σ hσ (Quotient.mk (pairSetoid σ hσ) x) = x ∨
    pairRep σ hσ (Quotient.mk (pairSetoid σ hσ) x) = σ x :=
  (pairQuot_eq_iff σ hσ).mp (Quotient.out_eq (Quotient.mk (pairSetoid σ hσ) x)).symm

/-- The representative of a pair class lies in that class. -/
theorem pairRep_class (c : PairQuot σ hσ) : Quotient.mk (pairSetoid σ hσ) (pairRep σ hσ c) = c :=
  Quotient.out_eq c

variable (hfree : ∀ x, σ x ≠ x)

open Classical in
/-- **The split of a type into pairs**: a class and whether the element is the partner of the representative. -/
def pairSplit : α ≃ PairQuot σ hσ × Bool where
  toFun x := (Quotient.mk (pairSetoid σ hσ) x, decide (x ≠ pairRep σ hσ (Quotient.mk (pairSetoid σ hσ) x)))
  invFun c := if c.2 then σ (pairRep σ hσ c.1) else pairRep σ hσ c.1
  left_inv x := by
    rcases pairRep_mk σ hσ x with h | h
    · simp [h]
    · have hne : x ≠ σ x := fun e => hfree x e.symm
      simp only [h, ne_eq, hne, not_false_eq_true, decide_true, ite_true, hσ]
  right_inv c := by
    obtain ⟨c, b⟩ := c
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false, pairRep_class, ne_eq, not_true_eq_false, decide_false]
    | true =>
      have hc : Quotient.mk (pairSetoid σ hσ) (σ (pairRep σ hσ c)) = c := by
        rw [pairQuot_mk_flip, pairRep_class]
      simp only [ite_true, hc, ne_eq, hfree, not_false_eq_true, decide_true]

/-- **The involution exchanges the two elements of a pair**: it flips the second coordinate of the split. -/
theorem pairSplit_flip (x : α) :
    pairSplit σ hσ hfree (σ x) = flipLabel (pairSplit σ hσ hfree x) := by
  classical
  change (Quotient.mk (pairSetoid σ hσ) (σ x),
      decide (σ x ≠ pairRep σ hσ (Quotient.mk (pairSetoid σ hσ) (σ x)))) =
    (Quotient.mk (pairSetoid σ hσ) x, !decide (x ≠ pairRep σ hσ (Quotient.mk (pairSetoid σ hσ) x)))
  rw [pairQuot_mk_flip]
  rcases pairRep_mk σ hσ x with h | h
  · rw [h]
    simp [hfree x]
  · rw [h]
    have hne : x ≠ σ x := fun e => hfree x e.symm
    simp [hne]

end SymPlGH.Evaluation.Ordinary
