module

public import SymPlGH.Paper.Section14PlusStringSel

/-!
# The selected word of a node read along a homomorphism of the groups of bijections (proof of Lemma 14.36)

When a homomorphism `f` of the groups of the bijections is compatible with their actions on the names and carries the
bijections of the slots of one family of lists to those of another, the selected word of a node at `f a` for the
second family is that at `a` for the first (`selOf_hom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Finite H]
  {T : LiftedLetters R n H} (D : RibbonDiagram) {Z G G' Nm : Type*} [Group G] [SMul G Nm] [Group G'] [SMul G' Nm]
  (lv : Z → ℕ → G) (lv' : Z → ℕ → G') (nu : ℕ → Z → Nm) (letterOf : ℕ → Fin n)
  (slotOf : ∀ Y, Nm → ∀ l, Fin (R.readerCount (T.lo l (letterOf Y))))
  (hrc : ∀ x, R.readerCount (R.dual x) = R.readerCount x) (f : G →* G') (hsmul : ∀ (a : G) (x : Nm), f a • x = a • x)
  (z : Z) (hb : ∀ Y c ch, D.bSlot (lv' z) Y c ch = f (D.bSlot (lv z) Y c ch))
include hsmul hb

/-- **The selected word of a node along a homomorphism of the groups of bijections.** -/
theorem selOf_hom : ∀ (Y : ℕ) (a : G) (l : H),
    stringSelOf (T := T) D lv' nu letterOf slotOf hrc Y (f a) z l = stringSelOf (T := T) D lv nu letterOf slotOf hrc Y a z l := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
    intro a l
    rw [selOf_eq, selOf_eq]
    split
    · rw [hsmul]
    · split
      · rename_i h
        rw [hb, hb, ← map_mul, ← map_mul, ih _ h.1, ih _ h.2]
      · split
        · rename_i h
          rw [hb, ← map_mul, ih _ h.1]
        · rfl
    · split
      · rename_i h
        rw [hb, ← map_mul, ih _ h]
      · rfl
    · rfl

end SymPlGH.Paper.Section14Record
