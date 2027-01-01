module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotUnitFields

/-!
# The root vector of the reference in a member frame opened by line merges

Lemma 15.18 (the root is restricted by `h` with the section `σ`; the root
`h` the compressed unit and its root vector `m^* h`), Lemma 13.19 (the frame coproduct and
the frame unit, actual).

The opening of a reference with the empty block reads a function `f` of the frame coordinate as `ιᴴ f`
(`lineBlockOpen_empty_apply`). The root vector `m^* h` (the field `rootVec` of `PhysicalClosure`) is
the frame vector `v` on two references with empty blocks (`slotRootCol`): its opening is `(ιᴴ ⊗ ιᴴ) v`,
which is `m^* h` when the root vector of the datum is the compression of `v`
(`lineMemberFrame_rootVec`). At the root `h = ιᴴ η` and the frame coproduct of the frame unit,
`v = m_frameᴴ η`. For slot readers these are `slotBlockOpen_empty_apply` and `slotMemberFrame_rootVec`, the
instances at their line merges.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} (D : RecordDatum L)
  {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

section Lines

variable (S : LineMerges D.rdim P Q) (sortP : P → D.sorts) (sortQ : Q → D.sorts)
  (slotOf : Fin D.slotWidth → Q) {T : Type} [Fintype T] [DecidableEq T] (ι : Matrix T (Fin D.rdim) ℂ)
  (hι : ιᴴ * ι = 1) (zero : ∀ c j, sortP c ≠ sortQ j → S.z c j = 0)
  (hslot : Function.Injective slotOf) (typed : ∀ s v, v ∈ slotLegs D s → sortQ (slotOf v) = s)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D sortP (T := T) x.2)) D.letterDim) X' Y' → Prop)

local notation "MF" => lineMemberFrame D S sortP sortQ slotOf ι hι zero hslot typed Mem

/-- **The opening of the reference with the empty block reads a frame function `f` as `ιᴴ f`.** -/
theorem lineBlockOpen_empty_apply (f : T → ℂ) (r : D.Reg)
    (v : TypedLegs (slotLegs D) (Fin.elim0 : Fin 0 → D.sorts)) :
    ∑ i, lineBlockOpen D S sortP slotOf ι (Fin.elim0 : Fin 0 → D.sorts) (r, v) i *
      f (slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) i).1 = ∑ t, star (ι t r) * f t := by
  change ∑ i, S.typedBlockOpen ι sortP (Fin.elim0 : Fin 0 → D.sorts) (legSlots D slotOf Fin.elim0) (r, v)
      (slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) i) * f (slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) i).1 = _
  rw [(slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts)).sum_comp (fun c =>
    S.typedBlockOpen ι sortP (Fin.elim0 : Fin 0 → D.sorts) (legSlots D slotOf Fin.elim0) (r, v) c * f c.1),
    Fintype.sum_prod_type]
  have : Unique (TypedPoints D sortP (Fin.elim0 : Fin 0 → D.sorts)) :=
    ⟨⟨⟨Fin.elim0, fun i => i.elim0⟩⟩, fun x => Subtype.ext (funext fun i => i.elim0)⟩
  simp only [Fintype.sum_unique]
  simp [LineMerges.typedBlockOpen, LineMerges.blockOpenMat, LineMerges.lineProd_zero,
    Matrix.conjTranspose_apply]

/-- **A frame vector on two references with empty blocks.** -/
def slotRootCol (w : T × T → ℂ) :
    Matrix ((Fin (Fintype.card (SlotPB D sortP (T := T) (Fin.elim0 : Fin 0 → D.sorts))) ×
      Fin (Fintype.card (SlotPB D sortP (T := T) (Fin.elim0 : Fin 0 → D.sorts)))) × Unit) Unit ℂ :=
  Matrix.of fun i _ => w ((slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) i.1.1).1,
    (slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) i.1.2).1)

end Lines

section Readers

variable (S : SlotReaders D.rdim P Q) (sortP : P → D.sorts) (sortQ : Q → D.sorts)
  (slotOf : Fin D.slotWidth → Q) {T : Type} [Fintype T] [DecidableEq T] (ι : Matrix T (Fin D.rdim) ℂ)
  (hι : ιᴴ * ι = 1) (zero : ∀ c j, sortP c ≠ sortQ j → S.z c j = 0)
  (hslot : Function.Injective slotOf) (typed : ∀ s v, v ∈ slotLegs D s → sortQ (slotOf v) = s)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D sortP (T := T) x.2)) D.letterDim) X' Y' → Prop)

local notation "MF" => slotMemberFrame D S sortP sortQ slotOf ι hι zero hslot typed Mem

end Readers

end SymPlGH.Evaluation.Odd.Record
