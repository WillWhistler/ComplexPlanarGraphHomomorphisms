module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.ProbeHalfBraidRestriction
public import SymPlGH.Evaluation.Frames.Point

/-!
# A finite family of codes with their passages (Lemma 13.19)

See Lemma 13.19 for a carrier passed by the codes.

In coordinates each code is the COPY algebra of a finite set `X s` (its physical basis); the passage
of the code `s` through the code `t` is a matrix `cross s t : (X t × X s) ← (X s × X t)`, in the
convention of `passageBlock` (output carrier first). The self-passage `cross s s` need not be the
literal exchange. Naturality for both COPY operations and their adjoints is the magic array of
blocks (Section 13, the diagonal lemma), the unit flips are stated on blocks, opposite passages are
inverse (`cross t s = (cross s t)ᴴ`, which for `s = t` says that a self-passage is self-adjoint),
the braid relations are half-braids (Lemma 13.9), and `R Δ = Δ`.

* `CodeFamily σ`: the codes and their crossings with these laws.
* `CodeFamily.Carrier F Y`: a carrier `Y` passed by every code, unitary and magic, with the braid of
  every pair of codes through it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped Matrix Classical

/-- **A finite family of codes** (for Lemma 14.24): physical COPY bases `X s` and the passage
`cross s t` of the code `s` through the code `t`. -/
structure CodeFamily (σ : Type) [Fintype σ] [DecidableEq σ] where
  /-- The physical basis of the code `s`. -/
  X : σ → Type
  [fintype : ∀ s, Fintype (X s)]
  [decEq : ∀ s, DecidableEq (X s)]
  /-- The passage of the code `s` through the code `t`. -/
  cross : ∀ s t, Matrix (X t × X s) (X s × X t) ℂ
  /-- The passages are unitary. -/
  unitary : ∀ s t, (cross s t)ᴴ * cross s t = 1 ∧ cross s t * (cross s t)ᴴ = 1
  /-- Naturality for the COPY of both codes and their adjoints: the blocks form a magic array. -/
  magic : ∀ s t, CheckerboardBlockProjections (cross s t)
  /-- The unit of the passed-through code flips: every block fixes or kills the constant vector. -/
  unitFlip : ∀ s t (a b : X s), passageBlock (cross s t) a b *ᵥ (fun _ : X t => (1 : ℂ)) =
    if a = b then (fun _ : X t => (1 : ℂ)) else 0
  /-- Opposite passages are inverse; for `s = t` the self-passage is self-adjoint. -/
  opposite : ∀ s t, cross t s = (cross s t)ᴴ
  /-- The braid relations of three codes (for Lemma 14.24), repeated codes included. -/
  braid : ∀ s t u, ProbeHalfBraid (cross s t) (cross s u) (cross t u)
  /-- Each self-passage fixes the copy map: `R Δ = Δ`. -/
  fixesCopy : ∀ s, cross s s * copyMatrix (X s) = copyMatrix (X s)

attribute [instance] CodeFamily.fintype CodeFamily.decEq

/-- **A carrier passed by the codes** (Lemma 13.19): unitary magic passages of every code through `Y`
with the braid of every pair of codes through it. -/
structure CodeFamily.Carrier {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (Y : Type)
    [Fintype Y] [DecidableEq Y] where
  /-- The passage of the code `s` through `Y`. -/
  pass : ∀ s, Matrix (Y × F.X s) (F.X s × Y) ℂ
  unitary : ∀ s, (pass s)ᴴ * pass s = 1 ∧ pass s * (pass s)ᴴ = 1
  magic : ∀ s, CheckerboardBlockProjections (pass s)
  /-- The crossing of two codes followed by their passages through `Y` (Lemma 13.9). -/
  braid : ∀ s t, ProbeHalfBraid (F.cross s t) (pass s) (pass t)

end SymPlGH.Evaluation.Frames
