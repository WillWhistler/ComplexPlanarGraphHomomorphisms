module

public import SymPlGH.Problem.BlackFace.BlackFacePhysicalShapePlane
public import SymPlGH.Problem.BlackFace.BlackFaceExteriorCouponTables

/-!
# Exact wire assignments of the emitted checkerboard shape

A signed edge has one wire at each original shore. Every black
corner has a separate wire, with its centre end housed in the
selected boundary or in its unopened face. The assignments below
name the actual emitted paired flags.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
abbrev BlackFacePhysicalWireAssignments.map := publicBlockFaceMap input
open BlackFacePhysicalWireAssignments
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
variable (seed : PublicBlackDart input)

theorem BlackFacePhysicalWireAssignments.oldPlane : (map input).IsPlanar :=
  let graph := input.toOrdinaryInput
  graph.val.computedMap_isPlanar (Classical.choose graph.property) (Classical.choose_spec graph.property)

abbrev BlackFacePhysicalWireAssignments.oldWell := (oldPlane input).1
abbrev BlackFacePhysicalWireAssignments.oldFace := (map input).facePermutation (oldWell input)
abbrev BlackFacePhysicalWireAssignments.contourLength (s : PublicBlackDart input) :=
  (MapCode.orbitPortList (oldFace input) s.val).length

/-- The unopened faces, in the numerical order of the writer. -/
abbrev PublicCheckerboardTrace :=
  Fin (otherBlackFaceRoots (map input) (oldWell input) seed.val).length

/-- Number of physical occurrence wires in this unopened face. -/
abbrev publicCheckerboardTraceWidth (f : PublicCheckerboardTrace input seed) : ℕ :=
  contourLength input (publicCheckerboardUnopenedSeed input seed f)

abbrev BlackFacePhysicalWireAssignments.shape := publicCheckerboardShape input success seed
abbrev BlackFacePhysicalWireAssignments.valid := publicCheckerboardShape_wellFormed input success seed
abbrev BlackFacePhysicalWireAssignments.number := publicCheckerboardRawFlag input success seed

/-- Boundary indices of the literal written open shape. -/
abbrev PublicCheckerboardBoundary := Fin (shape input success seed).boundaryCount

/-- All nonexposed wires of the actual checkerboard exterior. -/
abbrev PublicCheckerboardInteriorWire :=
  CheckerboardExteriorWires (PublicNegativeEdge input success) (PublicCheckerboardTrace input seed)
    (publicCheckerboardTraceWidth input seed)

abbrev namedWire := PublicCheckerboardInteriorWire input success seed ⊕ PublicCheckerboardBoundary input success seed
abbrev oldWire := PublicCheckerboardWire input success
abbrev BlackFacePhysicalWireAssignments.signed := PublicNegativeEdge input success
abbrev traceWire := Σ f : PublicCheckerboardTrace input seed, Fin (publicCheckerboardTraceWidth input seed f)
abbrev BlackFacePhysicalWireAssignments.boundary := PublicCheckerboardBoundary input success seed

attribute [local irreducible] publicExteriorRawShapeProgram MapCode.orbitPortList otherBlackFaceRoots numberedCheckerboardProgram

variable {K : Type} {d : ℕ}

/-- Attach signatures to the certified shape of the actual writer. -/
@[reducible]
def publicCheckerboardDiagram
    (table : ∀ v : Fin (shape input success seed).vertexCount, Signature K d ((shape input success seed).arity v)) :
    HalfEdge K d (PublicCheckerboardBoundary input success seed) :=
  (shape input success seed).denote (valid input success seed) table

def armName {E : Type} : E ⊕ E ≃ E × Bool where
  toFun := Sum.elim (fun e => (e,true)) (fun e => (e,false))
  invFun p := if p.2 then .inl p.1 else .inr p.1
  left_inv r := by cases r <;> rfl
  right_inv := by rintro ⟨e,left⟩; cases left <;> rfl

theorem boundaryLength : (shape input success seed).boundaryCount = contourLength input seed := by
  change ((publicCheckerboardCentreWord input success seed).map (number input success seed)).length = _
  rw [List.length_map]
  exact List.length_ofFn

/-- Locate an exposed slot in the selected original contour. -/
def publicCheckerboardBoundaryIndex :
    PublicCheckerboardBoundary input success seed ≃ Fin (contourLength input seed) :=
  finCongr (boundaryLength input success seed)

def contourWireNaming :
    boundary input success seed ⊕ traceWire input seed ≃ Fin input.val.edges.length :=
  (Equiv.sumCongr (publicCheckerboardBoundaryIndex input success seed)
    (Equiv.refl (traceWire input seed))).trans
      ((publicCheckerboardContourSlots input success seed).trans (publicBlackDartEquiv input success))

def wireNaming : namedWire input success seed ≃ oldWire input success :=
  (Equiv.sumAssoc (signed input success ⊕ signed input success) (traceWire input seed)
    (boundary input success seed)).trans
    (Equiv.sumCongr (armName (E := signed input success))
      ((Equiv.sumComm (traceWire input seed) (boundary input success seed)).trans (contourWireNaming input success seed)))

/-- Name each emitted flag by its ordered internal or exposed
wire and by its literal endpoint bit. -/
def publicCheckerboardFlagNaming :
    Fin (shape input success seed).flag_count ≃ namedWire input success seed × Bool :=
  (number input success seed).symm.trans <|
    (publicCheckerboardWireChart input success).symm.trans <|
      (wireNaming input success seed).symm.prodCongr (Equiv.refl Bool)

private theorem pairing_of_writtenTable {A : Type} (code : ShapeCode)
    (write : RawShapeCode) (names : A ≃ Fin code.flag_count) (pair : A → A)
    (equation : write = RawShapeCode.ofShapeCode code)
    (cell : ∀ f, write.pairing[(names f).val]? = some (names (pair f)).val)
    (f : A) : code.pairing (names f) = names (pair f) := by
  have row := congrArg (fun r : RawShapeCode => r.pairing[(names f).val]?) equation
  have value := cell f
  change _ = ((List.ofFn code.pairing).map Fin.val)[(names f).val]? at row
  rw [List.getElem?_map,List.getElem?_ofFn,dite_eq_left (names f).isLt,Option.map_some] at row
  exact Fin.ext (Option.some.inj (row.symm.trans value))

attribute [local irreducible] publicCheckerboardRawFlag publicCheckerboardPair

theorem shapePairing_equiv (f : PublicCheckerboardDart input success) :
    (shape input success seed).pairing (number input success seed f) =
      number input success seed (publicCheckerboardPair input success f) := by
  let code := shape input success seed
  let write := publicExteriorRawShapeProgram.run (input.toOrdinaryInput,seed.val.val)
  let names : PublicCheckerboardDart input success ≃ Fin code.flag_count := number input success seed
  let pair := publicCheckerboardPair input success
  have written : write = RawShapeCode.ofShapeCode code := publicExteriorRaw_eq_checkerboardShape input success seed
  have read (dart : PublicCheckerboardDart input success) :
      write.pairing[(names dart).val]? = some (names (pair dart)).val :=
    publicExteriorRaw_pairing_at input success seed dart
  exact pairing_of_writtenTable code write names pair written read f

private theorem name_of_pair {A B : Type} (name : A ≃ B × Bool) (pair : A → A)
    (reads : ∀ (w : B) (side : Bool), pair (name.symm (w,side)) = name.symm (w,!side))
    (f : A) : name (pair f) = ((name f).1,!(name f).2) := by
  have raw := reads (name f).1 (name f).2
  have earlier := congrArg name raw
  simpa only [Prod.eta,Equiv.symm_apply_apply,Equiv.apply_symm_apply] using earlier

theorem transport_matchedWires {A B C D : Type}
    (wire : A ≃ B) (ends : B × Bool ≃ C) (number : C ≃ D)
    (oldPair : C → C) (newPair : D → D)
    (paired : ∀ w side, oldPair (ends (w,side)) = ends (w,!side))
    (pairedName : ∀ c, newPair (number c) = number (oldPair c)) :
    let labels := number.symm.trans (ends.symm.trans (wire.symm.prodCongr (Equiv.refl Bool)))
    ∀ f, labels (newPair f) = ((labels f).1,!(labels f).2) := by
  intro labels
  apply name_of_pair labels newPair
  intro w side
  exact (pairedName (ends (wire w,side))).trans (congrArg number (paired (wire w) side))

private theorem get_mappedBoundary {A B : Type} {n : ℕ} (p : Fin n → A) (f : A → B)
    (i : Fin ((List.ofFn p).map f).length) :
    ((List.ofFn p).map f).get i = f (p (Fin.cast ((List.length_map f).trans List.length_ofFn) i)) := by
  simp only [List.get_eq_getElem,List.getElem_map,List.getElem_ofFn]
  rfl

private theorem shapeBoundary_read (b : PublicCheckerboardBoundary input success seed) :
    (shape input success seed).boundaryFlag b =
      number input success seed (publicCheckerboardCentreFlag input success
        (publicCheckerboardContourAt input success seed (publicCheckerboardBoundaryIndex input success seed b))) :=
  get_mappedBoundary (publicCheckerboardCentreFlag input success ∘ publicCheckerboardContourAt input success seed)
    (number input success seed) b

theorem flagNaming_boundary_reverse (b : PublicCheckerboardBoundary input success seed) :
    (publicCheckerboardFlagNaming input success seed).symm (.inr b,true) = (shape input success seed).boundaryFlag b := by
  let old := publicCheckerboardContourAt input success seed (publicCheckerboardBoundaryIndex input success seed b)
  have read := publicCheckerboardWireChart_spoke input success old true
  change number input success seed ((publicCheckerboardWireChart input success)
    (.inr (publicBlackDartEquiv input success old),true)) = _
  exact (congrArg (number input success seed) read).trans (shapeBoundary_read input success seed b).symm

/-- The generic half-edge contraction can sum precisely the
literal free wires of the emitted shape. -/
def publicCheckerboardPairedWires
    (table : ∀ v : Fin (shape input success seed).vertexCount, Signature K d ((shape input success seed).arity v)) :
    (publicCheckerboardDiagram input success seed table).PairedWireNumbering
      (PublicCheckerboardInteriorWire input success seed) where
  flags := publicCheckerboardFlagNaming input success seed
  mate := transport_matchedWires (wireNaming input success seed)
    (publicCheckerboardWireChart input success) (number input success seed)
    (publicCheckerboardPair input success) (shape input success seed).pairing
    (publicCheckerboardPair_wire input success) (shapePairing_equiv input success seed)
  boundary := by
    intro b
    let name := publicCheckerboardFlagNaming input success seed
    change (name ((shape input success seed).boundaryFlag b)).1 = _
    exact congrArg Prod.fst ((congrArg name (flagNaming_boundary_reverse input success seed b).symm).trans
      (name.apply_symm_apply (.inr b,true)))

end SymPlGH.Record
