module

public import SymPlGH.Evaluation.Odd.Record.PhysicalMemberFrame
public import SymPlGH.Evaluation.Odd.Record.PhysicalSlots
public import SymPlGH.Evaluation.Frames.BlockOpening

/-!
# The member frame of a record datum opened by line merges

Theorem 13.16 (a special dagger Frobenius algebra as a code), Lemma 13.19 (opened points: the merges
`β_i = m(I ⊗ γ_i)` identify `F(D_s)` unitarily with `n_s` copies of `K`), Lemma 13.28 (one physical
frame at the palette), Lemma 15.19.

For a record datum `D` with the code legs on its slots (leg values the global slot numbers,
`slotLegSet`), the physical coordinates of a reference with a block of code lines of sorts `τ` are a
frame coordinate `t : T` and a coordinate of the code of the sort `τ l` on each line `l`. Given line merges `M`
on the regular coordinates of `D` (the merges of a code line into a slot, Lemma 13.19), the slot `slotOf v` of the
frame carrying each global slot number `v`, and the regular coordinates `ι : T → Reg` of the frame, the opening of
the block (`lineBlockOpen`) merges every line into the slot of its leg value and compresses the frame by `ιᴴ`; it
is a coisometry (`lineBlockOpen_coiso`, from `LineMerges.typedBlockOpen_coiso`). With a membership predicate for
the actual maps this is a member frame (`lineMemberFrame`). The codes need not be commutative.

For the slot readers `S` of a COPY family (the line coordinates are the points) these are `slotBlockOpen`,
`slotBlockOpen_coiso` and `slotMemberFrame`, the line forms at `S.toLineMerges` (`slotBlockOpen_eq`,
`slotMemberFrame_eq`, by `rfl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} (D : RecordDatum L)

/-- The leg values of the sort `s`: the global numbers of its slots. -/
abbrev slotLegs : D.sorts → Finset (Fin D.slotWidth) := D.slotLegSet (le_refl _)

variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

section Lines

variable (M : LineMerges D.rdim P Q) (sortP : P → D.sorts) (sortQ : Q → D.sorts)
  (slotOf : Fin D.slotWidth → Q) {T : Type} [Fintype T] [DecidableEq T] (ι : Matrix T (Fin D.rdim) ℂ)

/-- The slots of the legs of a block. -/
def legSlots {p : ℕ} (τ : Fin p → D.sorts) (v : TypedLegs (slotLegs D) τ) : Fin p → Q :=
  fun l => slotOf (v.1 l)

/-- For injective slot maps, the leg slot map is injective. -/
theorem legSlots_injective (hslot : Function.Injective slotOf) {p : ℕ} (τ : Fin p → D.sorts) :
    Function.Injective (legSlots D slotOf τ) := by
  intro v v' h
  exact Subtype.ext (funext fun l => hslot (congrFun h l))

/-- The typed line coordinates of a block of sorts `τ` (the points, for COPY codes). -/
abbrev TypedPoints {p : ℕ} (τ : Fin p → D.sorts) : Type := {x : Fin p → P // ∀ l, sortP (x l) = τ l}

/-- The physical coordinates of a reference with a block of code lines of sorts `τ`: a frame
coordinate and a typed line coordinate on each line. -/
abbrev SlotPB {p : ℕ} (τ : Fin p → D.sorts) : Type := T × TypedPoints D sortP τ

/-- The numbering of the physical coordinates of a block. -/
abbrev slotPB {p : ℕ} (τ : Fin p → D.sorts) :
    Fin (Fintype.card (SlotPB D sortP (T := T) τ)) ≃ SlotPB D sortP (T := T) τ :=
  (Fintype.equivFin _).symm

/-- **The opening of a reference with a block of code lines** (Lemma 13.19): the merges of the lines
into the slots of their legs, the frame compressed by `ιᴴ`. -/
def lineBlockOpen {p : ℕ} (τ : Fin p → D.sorts) :
    Matrix (D.Reg × TypedLegs (slotLegs D) τ) (Fin (Fintype.card (SlotPB D sortP (T := T) τ))) ℂ :=
  (M.typedBlockOpen ι sortP τ (legSlots D slotOf τ)).submatrix id (slotPB D sortP τ)

/-- **The opening of a block is a coisometry**, when the leg values go injectively to slots of their
sorts and the merge of a line into a slot of another sort vanishes. -/
theorem lineBlockOpen_coiso (hι : ιᴴ * ι = 1) (zero : ∀ c j, sortP c ≠ sortQ j → M.z c j = 0)
    (hslot : Function.Injective slotOf) (typed : ∀ s v, v ∈ slotLegs D s → sortQ (slotOf v) = s)
    {p : ℕ} (τ : Fin p → D.sorts) :
    lineBlockOpen D M sortP slotOf ι τ * (lineBlockOpen D M sortP slotOf ι τ)ᴴ = 1 := by
  unfold lineBlockOpen
  rw [conjTranspose_submatrix, submatrix_mul_equiv _ _ id (slotPB D sortP τ) id, submatrix_id_id]
  exact M.typedBlockOpen_coiso ι hι sortP sortQ zero τ (legSlots D slotOf τ)
    (legSlots_injective D slotOf hslot τ) (fun v l => typed _ _ (v.2 l))

/-- **The member frame of a record datum opened by line merges**: the code legs on the slots, the
blocks opened by the merges, the members given by `Mem`. -/
abbrev lineMemberFrame (hι : ιᴴ * ι = 1) (zero : ∀ c j, sortP c ≠ sortQ j → M.z c j = 0)
    (hslot : Function.Injective slotOf) (typed : ∀ s v, v ∈ slotLegs D s → sortQ (slotOf v) = s)
    (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
      Mat (blockLetterDim (fun x => Fintype.card (SlotPB D sortP (T := T) x.2)) D.letterDim) X' Y' → Prop) :
    MemberFrame D D.slotWidth where
  LegSort := D.sorts
  legSet := slotLegs D
  legSet_disjoint := D.slotLegSet_disjoint (le_refl _)
  blockDim x := Fintype.card (SlotPB D sortP (T := T) x.2)
  blockOpen τ := lineBlockOpen D M sortP slotOf ι τ
  blockOpen_coiso τ := lineBlockOpen_coiso D M sortP sortQ slotOf ι hι zero hslot typed τ
  Mem := Mem

end Lines

section Readers

variable (S : SlotReaders D.rdim P Q) (sortP : P → D.sorts) (sortQ : Q → D.sorts)
  (slotOf : Fin D.slotWidth → Q) {T : Type} [Fintype T] [DecidableEq T] (ι : Matrix T (Fin D.rdim) ℂ)

/-- **The opening of a reference with a block of code lines by slot readers** (Lemma 13.19): the merges of the
points into the slots of their legs, the frame compressed by `ιᴴ`. It is the line form `lineBlockOpen` at
`S.toLineMerges` (`slotBlockOpen_eq`, by `rfl`). -/
def slotBlockOpen {p : ℕ} (τ : Fin p → D.sorts) :
    Matrix (D.Reg × TypedLegs (slotLegs D) τ) (Fin (Fintype.card (SlotPB D sortP (T := T) τ))) ℂ :=
  (S.typedBlockOpen ι sortP τ (legSlots D slotOf τ)).submatrix id (slotPB D sortP τ)

/-- **The opening of a block is a coisometry**, when the leg values go injectively to slots of their
sorts and the image of a point at a slot of another sort vanishes. -/
theorem slotBlockOpen_coiso (hι : ιᴴ * ι = 1) (zero : ∀ c j, sortP c ≠ sortQ j → S.z c j = 0)
    (hslot : Function.Injective slotOf) (typed : ∀ s v, v ∈ slotLegs D s → sortQ (slotOf v) = s)
    {p : ℕ} (τ : Fin p → D.sorts) :
    slotBlockOpen D S sortP slotOf ι τ * (slotBlockOpen D S sortP slotOf ι τ)ᴴ = 1 :=
  lineBlockOpen_coiso D S.toLineMerges sortP sortQ slotOf ι hι zero hslot typed τ

/-- **The member frame of a record datum opened by slot readers**: the code legs on the slots, the
blocks opened by the merges, the members given by `Mem`. It is the line form `lineMemberFrame` at
`S.toLineMerges` (`slotMemberFrame_eq`, by `rfl`). -/
abbrev slotMemberFrame (hι : ιᴴ * ι = 1) (zero : ∀ c j, sortP c ≠ sortQ j → S.z c j = 0)
    (hslot : Function.Injective slotOf) (typed : ∀ s v, v ∈ slotLegs D s → sortQ (slotOf v) = s)
    (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
      Mat (blockLetterDim (fun x => Fintype.card (SlotPB D sortP (T := T) x.2)) D.letterDim) X' Y' → Prop) :
    MemberFrame D D.slotWidth where
  LegSort := D.sorts
  legSet := slotLegs D
  legSet_disjoint := D.slotLegSet_disjoint (le_refl _)
  blockDim x := Fintype.card (SlotPB D sortP (T := T) x.2)
  blockOpen τ := slotBlockOpen D S sortP slotOf ι τ
  blockOpen_coiso τ := slotBlockOpen_coiso D S sortP sortQ slotOf ι hι zero hslot typed τ
  Mem := Mem

end Readers

end SymPlGH.Evaluation.Odd.Record
