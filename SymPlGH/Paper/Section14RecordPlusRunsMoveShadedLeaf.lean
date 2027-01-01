module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafSpec
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDenotes
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverGrow
public import SymPlGH.Paper.Section14RecordPlusRunsNodeShapeSpec

/-!
# The shaded doubled leaf keeps the invariant of the expansion (Lemma 14.9(b), Lemma 14.22, Lemma 14.23)

The shaded doubled leaf on records (`shadedLeafOp`) first writes the program of the normal forms of the two trees of
the bigon (`Record.slProgram`); the record with that program (`Record.slGrow`) keeps the invariant of the expansion
and the cover of the faces (`plusInvCover_slGrow`, by `plusInvCover_extend`). From there the record after the move
keeps, field by field, the record covered (`SLCoveredPlus`, which reads the split readout leaves of the boxed
trees), the runs of the diagram (`SLRunsPlus`) and the runs of the stored forms (`SLFormsPlus`), and the cover of
its faces (`SLCoverPlus`); with them, the split readout leaves and their node shape the move keeps the invariant of
the expansion, the cover of the faces, the split readout leaves and their node shape
(`shadedLeafOp_moveSpecPlusCoverN_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The record with the program of the normal forms** of the two trees of the shaded doubled leaf at `d`. -/
def Record.slGrow (r : Record) (d : ℕ) : Record := { r with program := r.slProgram d }

theorem Record.slGrow_progGrow {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) :
    Record.ProgGrow r (r.slGrow d) := by
  obtain ⟨more, hm⟩ := Record.slProgram_extends hI d
  exact ⟨⟨more, hm⟩, rfl, rfl, rfl, rfl, rfl⟩

section Grow

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **The program of the normal forms keeps the invariant of the expansion and the cover of the faces.** -/
theorem plusInvCover_slGrow (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) {r : Record}
    (hI : RunInv K r) (d : ℕ) (hr : PlusInv Cat K r ∧ FaceCover Cat K r) :
    PlusInv Cat K (r.slGrow d) ∧ FaceCover Cat K (r.slGrow d) :=
  plusInvCover_extend hCat hNew hK hI.growInv (Record.slGrow_progGrow hI d) hr

end Grow

/-! ## The statements for the record after the move -/

section Stages

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The record after the move is covered by the catalogue**, at a record of the run where the shaded doubled leaf
applies, from the record with the program of the normal forms at the dart where the move is read (`slDart`) and
split readout leaves. -/
def SLCoveredPlus : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow (r.graph.slDart d)) → r.ReadoutsSplit → ∀ r', shadedLeafOp ops test scale r d = some r' →
      Record.Covered Cat K r'

/-- **The record after the move keeps the runs of the diagram.** -/
def SLRunsPlus : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow (r.graph.slDart d)) → r.ReadoutsSplit → r.ReadoutsNodeShape →
      FaceCover Cat K (r.slGrow (r.graph.slDart d)) →
      ∀ r', shadedLeafOp ops test scale r d = some r' → Record.Covered Cat K r' → PlusRunInvW Cat K r'

/-- **The record after the move keeps the runs of the stored forms**, when it keeps the runs of the diagram. -/
def SLFormsPlus : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow (r.graph.slDart d)) → r.ReadoutsSplit → ExprsTgtShape r.exprs → r.RotSides →
      ∀ r', shadedLeafOp ops test scale r d = some r' → Record.Covered Cat K r' → PlusRunInvW Cat K r' →
        Record.FormsRun Cat K r'

/-- **The record after the move keeps the cover of its faces.** -/
def SLCoverPlus : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow (r.graph.slDart d)) → FaceCover Cat K (r.slGrow (r.graph.slDart d)) →
      ∀ r', shadedLeafOp ops test scale r d = some r' → PlusInv Cat K r' → FaceCover Cat K r'

end Stages

/-! ## The move -/

section Move

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The shaded doubled leaf keeps the cover of the faces** (Lemma 14.23), from the record with the program of the
normal forms. -/
theorem shadedLeafOp_moveSpecCover_of (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hCover : SLCoverPlus D Cat K Kt letters decs PM ops test scale) :
    MoveSpecCover Cat K D Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale) := by
  intro x r d hH hA hP hC _ _ r' hop hP'
  have hG := plusInvCover_slGrow Cat K hCat hNew hK hH.1 (r.graph.slDart d) ⟨hP, hC⟩
  exact hCover x r d hH hA hG.1 hG.2 r' hop hP'

/-- **The shaded doubled leaf keeps the invariant of the expansion, the cover of the faces, the split readout
leaves and their node shape** (Lemma 14.9(b) with Lemmas 14.22 and 14.23): from the record with the program of the
normal forms, the record after the move is covered, keeps the runs of the diagram and of the stored forms and the
cover of its faces, and keeps the readout leaves split and of the node shape. -/
theorem shadedLeafOp_moveSpecPlusCoverN_of (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hCov : SLCoveredPlus D Cat K Kt letters decs PM ops test scale)
    (hRuns : SLRunsPlus D Cat K Kt letters decs PM ops test scale)
    (hForms : SLFormsPlus D Cat K Kt letters decs PM ops test scale)
    (hCover : SLCoverPlus D Cat K Kt letters decs PM ops test scale)
    (hRS : MoveSpecReadouts Cat K D Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale))
    (hNS : MoveSpecNodeShape Cat K D Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale)) :
    MoveSpecPlusCoverN Cat K D Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale) := by
  intro x r d hH hA hI hs hrs r' hop
  obtain ⟨hP, hC, hR, hN⟩ := hI
  have hG := plusInvCover_slGrow Cat K hCat hNew hK hH.1 (r.graph.slDart d) ⟨hP, hC⟩
  have hc := hCov x r d hH hA hG.1 hR r' hop
  have hW := hRuns x r d hH hA hG.1 hR hN hG.2 r' hop hc
  have hP' : PlusInv Cat K r' := ⟨hW, hc, hForms x r d hH hA hG.1 hR hs hrs r' hop hc hW⟩
  exact ⟨hP', hCover x r d hH hA hG.1 hG.2 r' hop hP', hRS x r d hH hA hP hC hR r' hop,
    hNS x r d hH hA hP hC hR hN r' hop⟩

end Move

end SymPlGH.Paper.Section14Record
