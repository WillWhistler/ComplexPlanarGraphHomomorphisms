module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLegOps
public import SymPlGH.Evaluation.Odd.Record.Member.MemberCoupons

/-!
# The unit vector of the reference in a member frame opened by line merges

Theorem 13.16 (the frame unit `η = Σ e_i`, actual), Lemma 15.19.

The unit vector of the reference (the field `unitVec` of `PhysicalClosure`) is the frame unit `η` on the
reference with the empty block (`slotUnitCol`): its opening is `ιᴴ η`, the unit of the regular summand
(`lineMemberFrame_unitVec`), when the unit of the datum is the compressed frame unit. For slot readers this is
`slotMemberFrame_unitVec`, the instance at their line merges.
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

/-- **The frame unit on the reference with the empty block.** -/
def slotUnitCol (η : T → ℂ) :
    Matrix (Fin (Fintype.card (SlotPB D sortP (T := T) (Fin.elim0 : Fin 0 → D.sorts)))) Unit ℂ :=
  Matrix.of fun i _ => η (slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) i).1

/-- **The unit vector of the reference** (the field `unitVec`): the frame unit, when it is a member and
the unit of the datum is the compressed frame unit. -/
theorem lineMemberFrame_unitVec (η : T → ℂ)
    (hunit : ∀ r, L.complexEmbedding (D.unit r) = (ιᴴ *ᵥ η) r)
    (mem : Mem .empty (.letter (.inl ⟨0, Fin.elim0⟩)) (slotUnitCol D sortP η)) :
    PhysHolds (MF).toPhysical (m := 0) (s := .word []) (t := .ref)
      fun _ => Matrix.of fun i (_ : Unit) => D.unit i := by
  refine (MF).physHolds_const_of_mem fun a => ⟨⟨0, Fin.elim0⟩, rfl, slotUnitCol D sortP η, 1, mem, one_ne_zero,
    fun i => i.elim0, ?_⟩
  ext ⟨r, v⟩ ⟨⟩
  rw [one_smul]
  change ∑ i, S.typedBlockOpen ι sortP (Fin.elim0 : Fin 0 → D.sorts) (legSlots D slotOf Fin.elim0) (r, v)
      (slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) i) * η (slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) i).1 = _
  rw [(slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts)).sum_comp (fun c =>
    S.typedBlockOpen ι sortP (Fin.elim0 : Fin 0 → D.sorts) (legSlots D slotOf Fin.elim0) (r, v) c * η c.1)]
  rw [Fintype.sum_prod_type]
  have : Unique (TypedPoints D sortP (Fin.elim0 : Fin 0 → D.sorts)) :=
    ⟨⟨⟨Fin.elim0, fun i => i.elim0⟩⟩, fun x => Subtype.ext (funext fun i => i.elim0)⟩
  have hx : ∀ t : T, ∑ x : TypedPoints D sortP (Fin.elim0 : Fin 0 → D.sorts),
      S.typedBlockOpen ι sortP (Fin.elim0 : Fin 0 → D.sorts) (legSlots D slotOf Fin.elim0) (r, v) (t, x) * η t =
      star (ι t r) * η t := by
    intro t
    rw [Fintype.sum_unique]
    simp [LineMerges.typedBlockOpen, LineMerges.blockOpenMat, LineMerges.lineProd_zero, Matrix.conjTranspose_apply]
  simp only [hx]
  conv_rhs => erw [Matrix.mul_apply]
  rw [Finset.sum_eq_single ((), TypedLegs.nil _ _) (fun y _ hy => absurd (Prod.ext (Subsingleton.elim _ _)
    (Subtype.ext (funext fun i => i.elim0))) hy) (by simp)]
  simp only [PhysicalFrame.withSpectators, PhysicalFrame.opening, PhysicalFrame.lettersChart, Matrix.of_apply,
    Matrix.map_apply]
  split_ifs with h
  · rw [hunit]
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    exact (mul_one _).symm
  · exact absurd (funext fun i => i.elim0) h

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
