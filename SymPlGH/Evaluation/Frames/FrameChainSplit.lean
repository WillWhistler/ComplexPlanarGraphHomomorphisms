module

public import SymPlGH.Evaluation.Frames.FrameChain

/-!
# The frame with new slots as the product of its new and its old slots (Lemma 13.19)

See Section 29.

A tuple of the frame on `extSort w M new` has its labels at the new slots (`newPart`) and at the old
slots (`oldPart`), and is determined by them (`tup_ext_parts`). The elements constant in the old slots
are `tailConst u = u ∘ newPart`; the elements constant in the new slots are `headChain v = v ∘ oldPart`
(`headChain_mulVec`). Their frame product, the element constant in the old slots on the left, is the
tensor product (`frameProd_tailConst_headChain`): the second factor passes the new slots of the first
only through its unit, which the crossings fix. So the frame is spanned by such products.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix Finset

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ} (w : Fin (n + 2) → σ)

/-- The labels of the new slots. -/
abbrev NewTup (M : ℕ) (new : Fin M → σ) : Type := (j : Fin M) → F.X (new j)

/-- **The labels at the new slots.** -/
def newPart : ∀ (M : ℕ) (new : Fin M → σ), F.Tup (extSort w M new) → F.NewTup M new
  | 0, _, _ => fun j => j.elim0
  | M + 1, new, z => Fin.cons (z 0) (newPart M (Fin.tail new) (Fin.tail z))

/-- **The labels at the old slots.** -/
def oldPart : ∀ (M : ℕ) (new : Fin M → σ), F.Tup (extSort w M new) → F.Tup w
  | 0, _, z => z
  | M + 1, new, z => oldPart M (Fin.tail new) (Fin.tail z)

/-- The tensor product of an element of the new slots and an element of the old slots. -/
def tensorVec (M : ℕ) (new : Fin M → σ) (u : F.NewTup M new → ℂ) (v : F.Tup w → ℂ) :
    F.Tup (extSort w M new) → ℂ :=
  fun z => u (F.newPart w M new z) * v (F.oldPart w M new z)

/-- **The elements constant in the new slots** are `v ∘ oldPart`. -/
theorem headChain_mulVec : ∀ (M : ℕ) (new : Fin M → σ) (v : F.Tup w → ℂ),
    F.headChain w M new *ᵥ v = fun z => v (F.oldPart w M new z)
  | 0, _, v => by
    change (1 : Matrix (F.Tup w) (F.Tup w) ℂ) *ᵥ v = _
    rw [Matrix.one_mulVec]
    rfl
  | M + 1, new, v => by
    rw [headChain_succ, ← Matrix.mulVec_mulVec, headChain_mulVec M (Fin.tail new) v, headStep_mulVec]
    rfl

end SymPlGH.Evaluation.Frames.CodeFamily
