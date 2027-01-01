module

public import SymPlGH.Paper.Section14RecordProgramOpsGuard
public import SymPlGH.Paper.Section14RecordRotSidesRun
public import SymPlGH.Paper.Section14RecordTgtShapeRun

/-!
# The sides of the maps of the rotations under the guarded moves (proof of Lemma 14.23)

On a record of the run the guarded move is the move, so it keeps the sides of the maps of the rotations when the move
does (`moveSpecRotSides_shapedOp`), and so it keeps the shape of the expressions for their targets
(`moveSpecTgtShape_shapedOp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The guarded move keeps the sides of the maps of the rotations** when the move does. -/
theorem moveSpecRotSides_shapedOp {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
    (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
    (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (kind : MoveKind) (op : Record → ℕ → Option Record)
    (h : MoveSpecRotSides D K Kt letters decs PM kind op) :
    MoveSpecRotSides D K Kt letters decs PM kind (shapedOp op) := by
  intro x r d hr ha hs r' h'
  rw [hr.shapedOp op d] at h'
  exact h x r d hr ha hs r' h'

/-- **The guarded move keeps the shape of the expressions for their targets** when the move does. -/
theorem moveSpecTgtShape_shapedOp {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
    (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
    (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (kind : MoveKind) (op : Record → ℕ → Option Record)
    (h : MoveSpecTgtShape D K Kt letters decs PM kind op) :
    MoveSpecTgtShape D K Kt letters decs PM kind (shapedOp op) := by
  intro x r d hr ha hs r' h'
  rw [hr.shapedOp op d] at h'
  exact h x r d hr ha hs r' h'

end SymPlGH.Paper.Section14Record
