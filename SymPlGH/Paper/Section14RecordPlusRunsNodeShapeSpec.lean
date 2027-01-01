module

public import SymPlGH.Paper.Section14RecordPlusRunsFaceCover
public import SymPlGH.Paper.Section14RecordPlusReadoutNodeShapeRecord

/-!
# Moves keeping the node shape of the readout leaves (Lemma 14.23, Lemma 14.40)

`MoveSpecNodeShape kind op`: at a record of the run that keeps `PlusInv`, `FaceCover`, `Record.ReadoutsSplit` and
`Record.ReadoutsNodeShape`, where the configuration of the move applies, the record that the move produces keeps
`Record.ReadoutsNodeShape`. `MoveSpecPlusCoverN kind op` carries the four together: a move keeping the first three
from the first three (`MoveSpecPlusCover`) and the node shape keeps all four (`moveSpecPlusCoverN_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

section Specs

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A move keeps the node shape of the readout leaves**: at a record of the run that keeps `PlusInv`, `FaceCover`,
split readout leaves and the node shape, where the configuration of the move applies, the record that the move
produces keeps the node shape. -/
def MoveSpecNodeShape (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    PlusInv Cat K r → FaceCover Cat K r → r.ReadoutsSplit → r.ReadoutsNodeShape →
      ∀ r', op r d = some r' → r'.ReadoutsNodeShape

/-- **A move keeps the invariant of the expansion, the cover of the faces, the split readout leaves and their node
shape.** -/
def MoveSpecPlusCoverN (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    PlusInv Cat K r ∧ FaceCover Cat K r ∧ r.ReadoutsSplit ∧ r.ReadoutsNodeShape → ExprsTgtShape r.exprs →
      r.RotSides → ∀ r', op r d = some r' →
        PlusInv Cat K r' ∧ FaceCover Cat K r' ∧ r'.ReadoutsSplit ∧ r'.ReadoutsNodeShape

/-- A move keeping `PlusInv`, `FaceCover` and the split readout leaves, and keeping the node shape, keeps the four. -/
theorem moveSpecPlusCoverN_of {kind : MoveKind} {op : Record → ℕ → Option Record}
    (hp : MoveSpecPlusCover Cat K D Kt letters decs PM kind op)
    (hn : MoveSpecNodeShape Cat K D Kt letters decs PM kind op) :
    MoveSpecPlusCoverN Cat K D Kt letters decs PM kind op := by
  intro x r d hH hA hI hT hrs r' hop
  have h := hp x r d hH hA ⟨hI.1, hI.2.1, hI.2.2.1⟩ hT hrs r' hop
  exact ⟨h.1, h.2.1, h.2.2, hn x r d hH hA hI.1 hI.2.1 hI.2.2.1 hI.2.2.2 r' hop⟩

/-- The four forget to the first three. -/
theorem MoveSpecPlusCoverN.plusCover {kind : MoveKind} {op : Record → ℕ → Option Record}
    (h : MoveSpecPlusCoverN Cat K D Kt letters decs PM kind op) (x : Input D) (r : Record) (d : ℕ)
    (hH : Holds D K Kt letters decs PM x r) (hA : Applies r kind d)
    (hI : PlusInv Cat K r ∧ FaceCover Cat K r ∧ r.ReadoutsSplit ∧ r.ReadoutsNodeShape)
    (hT : ExprsTgtShape r.exprs) (hrs : r.RotSides) (r' : Record) (hop : op r d = some r') :
    PlusInv Cat K r' ∧ FaceCover Cat K r' ∧ r'.ReadoutsSplit :=
  let h' := h x r d hH hA hI hT hrs r' hop
  ⟨h'.1, h'.2.1, h'.2.2.1⟩

end Specs

end SymPlGH.Paper.Section14Record
