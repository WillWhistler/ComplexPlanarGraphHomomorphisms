module

public import SymPlGH.Evaluation.Frames.FusedCode

/-!
# Fusing the copies of a code over the points (Sections 15 and 13)

Lemma 15.17
and Section 13 (a family of codes read as one code on the disjoint union of the physical
bases, `Frames/FusedCode`). The copies `(s, α)` of a code `s` at the points `α` of the reference
fuse into one code `s` whose points are the points of all its copies; a point of a copy `(s, α)`
passes a point of a copy `(t, β)` by the crossing of the two copies.

* `blockCross C`: the block crossing of a family of crossings `C p q` of codes `X p` through codes
  `Y q`, on the disjoint unions. The laws of the crossings pass to the block crossing sort by sort:
  magic array (`blockCross_magic`), unit flip, opposite crossings, half-braids and the fixed copy
  map.
* `CodeFamily.fuseFibres F`: for a family on the sorts `σ × Pt`, the family on `σ` whose code `s`
  is the disjoint union of the copies `(s, α)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Matrix

section Block

variable {P Q R : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype R]
  [DecidableEq R] {X : P → Type} {Y : Q → Type} {Z : R → Type} [∀ p, Fintype (X p)]
  [∀ p, DecidableEq (X p)] [∀ q, Fintype (Y q)] [∀ q, DecidableEq (Y q)] [∀ r, Fintype (Z r)]
  [∀ r, DecidableEq (Z r)]

/-- The blocks of the block crossing: a point `b` of the sort of `a` passes every code by the
block of its crossing, block diagonally over the sort of the carrier. -/
def blockOf (C : ∀ p q, Matrix (Y q × X p) (X p × Y q) ℂ) (a b : Σ p, X p) :
    Matrix (Σ q, Y q) (Σ q, Y q) ℂ :=
  if h : b.1 = a.1 then
    blockDiagonal' fun q => passageBlock (C a.1 q) a.2 (cast (congrArg X h) b.2)
  else 0

variable (C : ∀ p q, Matrix (Y q × X p) (X p × Y q) ℂ)

end Block

section Copy

variable {P : Type} [Fintype P] [DecidableEq P] {X : P → Type} [∀ p, Fintype (X p)]
  [∀ p, DecidableEq (X p)]

end Copy

namespace CodeFamily

variable {σ Pt : Type} [Fintype σ] [DecidableEq σ] [Fintype Pt] [DecidableEq Pt]
  (F : CodeFamily (σ × Pt))

end CodeFamily

end SymPlGH.Evaluation.Odd.Codes
