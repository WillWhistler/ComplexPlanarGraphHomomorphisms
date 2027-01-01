module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlots
public import SymPlGH.Paper.Section14RecordPlusRunInv
public import SymPlGH.Paper.Section14RecordPlusReadoutsSplit

/-!
# The occurrences of the ports of the contents at the sides of the readings (Lemmas 14.39 and 14.40)

`FaceCover Cat K r`: at every face of the record whose content has no source items, the occurrences of the nodes of
the program in the ports of the target of the content stand at sides of the reading of the face, or at occurrences
of the diagram at the letters of the target (`Record.SlotOcc`, `Section14RecordPlusRunsMoveWBMergeSlots`). It is carried through the moves together with the
invariant of the expansion and the split nodes of the readout leaves (`Record.ReadoutsSplit`,
`Section14RecordPlusReadoutsSplit`): `MoveSpecPlusCover kind op` says that a move keeps
`PlusInv ∧ FaceCover ∧ Record.ReadoutsSplit`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **The ports of the contents of the faces covered by the sides of their readings**: at every face whose content
has the items `([], t)`, every occurrence of a node of the program (with a nonempty string) in a port of `t` stands,
letter by letter, at an occurrence of the node at one side of the reading of the face, or at an occurrence of the
node in the diagram whose letters are the letters of the target of the content there. -/
def FaceCover (r : Record) : Prop :=
  ∀ f < r.faces.length, ∀ t : List Item, r.exprLegs K (Record.faceContent r f) = some ([], t) →
    Record.SlotOcc Cat K r (Cat.ports r.program t) (Record.readingSlots Cat r f)
      ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).map (WPos.content f))

section Specs

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A move keeps the invariant of the expansion, the cover of the faces and the split readout leaves**: at a record
of the run that keeps `PlusInv`, `FaceCover` and `Record.ReadoutsSplit`, whose expressions have the shape for their
targets and whose maps of rotations read sides of rotations, where the configuration of the move applies, the record
that the move produces keeps all three. -/
def MoveSpecPlusCover (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    PlusInv Cat K r ∧ FaceCover Cat K r ∧ r.ReadoutsSplit → ExprsTgtShape r.exprs → r.RotSides →
      ∀ r', op r d = some r' →
        PlusInv Cat K r' ∧ FaceCover Cat K r' ∧ r'.ReadoutsSplit

/-- **A move keeps the split readout leaves**: at a record of the run that keeps `PlusInv`, `FaceCover` and
`Record.ReadoutsSplit`, where the configuration of the move applies, the record that the move produces keeps
`Record.ReadoutsSplit`. -/
def MoveSpecReadouts (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    PlusInv Cat K r → FaceCover Cat K r → r.ReadoutsSplit → ∀ r', op r d = some r' → r'.ReadoutsSplit

/-- **A move keeps the cover of the faces**: at a record of the run that keeps `PlusInv` and `FaceCover` and whose
expressions have the shape for their targets, where the configuration of the move applies, a record that the move
produces and that keeps `PlusInv` keeps `FaceCover`. -/
def MoveSpecCover (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    PlusInv Cat K r → FaceCover Cat K r → ExprsTgtShape r.exprs → r.RotSides → ∀ r', op r d = some r' →
      PlusInv Cat K r' → FaceCover Cat K r'

/-- A move keeping `PlusInv` (unconditionally), `FaceCover` (given `PlusInv` on both sides) and the split readout
leaves keeps the conjunction. -/
theorem moveSpecPlusCover_of {kind : MoveKind} {op : Record → ℕ → Option Record}
    (hp : MoveSpecPlus Cat K D Kt letters decs PM kind op)
    (hc : MoveSpecCover Cat K D Kt letters decs PM kind op)
    (hr : MoveSpecReadouts Cat K D Kt letters decs PM kind op) :
    MoveSpecPlusCover Cat K D Kt letters decs PM kind op := by
  intro x r d hH hA hI hT hrs r' hop
  have h' := hp x r d hH hA hI.1 hT r' hop
  exact ⟨h', hc x r d hH hA hI.1 hI.2.1 hT hrs r' hop h', hr x r d hH hA hI.1 hI.2.1 hI.2.2 r' hop⟩

/-- The conjunction forgets to `PlusInv`. -/
theorem MoveSpecPlusCover.plus {kind : MoveKind} {op : Record → ℕ → Option Record}
    (h : MoveSpecPlusCover Cat K D Kt letters decs PM kind op) :
    ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
      PlusInv Cat K r ∧ FaceCover Cat K r ∧ r.ReadoutsSplit → ExprsTgtShape r.exprs → r.RotSides →
        ∀ r', op r d = some r' → PlusInv Cat K r' :=
  fun x r d hH hA hI hT hR r' hop => (h x r d hH hA hI hT hR r' hop).1

end Specs

end SymPlGH.Paper.Section14Record
