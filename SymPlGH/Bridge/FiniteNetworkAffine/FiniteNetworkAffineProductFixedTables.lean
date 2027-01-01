module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialLabels
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialAffineTemplatesProgram

/-!
# Fixed common-modulus affine row tables

Each fixed affine coupon row contributes its expanded physical-port,
factor, coefficient terms and its scaled target. The two shore tables
are program constants. Non-affine coupons have empty blocks under the
explicit fixed masks.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkPalettePairTemplate

abbrev N_finiteNetworkAffineProductFixedTables := natBitEncoding
abbrev B_finiteNetworkAffineProductFixedTables := boolBitEncoding
abbrev Triple_finiteNetworkAffineProductFixedTables := prodBitEncoding N_finiteNetworkAffineProductFixedTables (prodBitEncoding N_finiteNetworkAffineProductFixedTables N_finiteNetworkAffineProductFixedTables)
abbrev Triples_finiteNetworkAffineProductFixedTables := listBitEncoding Triple_finiteNetworkAffineProductFixedTables
abbrev FiniteNetworkAffineProductFixedTables.Spec := prodBitEncoding Triples_finiteNetworkAffineProductFixedTables N_finiteNetworkAffineProductFixedTables
open FiniteNetworkAffineProductFixedTables
abbrev FiniteNetworkAffineProductFixedTables.Block := listBitEncoding Spec
abbrev FiniteNetworkAffineProductFixedTables.SideTable := listBitEncoding Block
abbrev FiniteNetworkAffineProductFixedTables.Label := prodBitEncoding B_finiteNetworkAffineProductFixedTables N_finiteNetworkAffineProductFixedTables

/-- One fixed expanded common-modulus row, before its ports are
resolved to physical wires. -/
abbrev FixedAffineProductRowSpec :=
  List (ℕ × (ℕ × ℕ)) × ℕ

/-- Left and right fixed coupon tables of expanded rows. -/
abbrev FixedAffineProductTemplateTables :=
  List (List FixedAffineProductRowSpec) ×
    List (List FixedAffineProductRowSpec)

/-- The affine row specifications of a side label. -/
def fixedAffineProductTemplateAt
    (tables : FixedAffineProductTemplateTables)
    (sideLabel : Bool × ℕ) : List FixedAffineProductRowSpec :=
  ((if sideLabel.1 then tables.2 else tables.1)[sideLabel.2]?).getD []

/-- The complete fixed common-modulus row table from the supplied
product and affine support certificates. -/
noncomputable def fixedAffineProductTemplateTables
    {d : ℕ} (P : Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (leftMask rightMask : List Bool) :
    FixedAffineProductTemplateTables :=
  (List.ofFn fun index : Fin P.palette.left.length =>
      if finiteNetworkFixedNonAffineAt leftMask rightMask
          (false, index.val) then []
      else
        (C.affine.rows ⟨false, index⟩).attach.map fun row =>
          let R := C.rowCertificate ⟨false, index⟩
            row.val row.property
          (R.expandedTerms,
            (R.targetScale * row.val.target.val) %
              C.product.commonModulus),
    List.ofFn fun index : Fin P.palette.right.length =>
      if finiteNetworkFixedNonAffineAt leftMask rightMask
          (true, index.val) then []
      else
        (C.affine.rows ⟨true, index⟩).attach.map fun row =>
          let R := C.rowCertificate ⟨true, index⟩
            row.val row.property
          (R.expandedTerms,
            (R.targetScale * row.val.target.val) %
              C.product.commonModulus))

/-- Standard-TM2 selection of one fixed coupon block. -/
noncomputable def fixedAffineProductTemplateLookupProgram
    (tables : FixedAffineProductTemplateTables) :
    Program (Bool × ℕ) (List FixedAffineProductRowSpec)
      Label Block := by
  let table : Program _ FixedAffineProductTemplateTables
      Label (prodBitEncoding SideTable SideTable) :=
    constant Label (prodBitEncoding SideTable SideTable) tables
  let side : Program _ Bool Label B_finiteNetworkAffineProductFixedTables := projectFirst B_finiteNetworkAffineProductFixedTables N_finiteNetworkAffineProductFixedTables
  let index : Program _ ℕ Label N_finiteNetworkAffineProductFixedTables := projectSecond B_finiteNetworkAffineProductFixedTables N_finiteNetworkAffineProductFixedTables
  let left : Program _ (List (List FixedAffineProductRowSpec))
      Label SideTable :=
    (projectFirst SideTable SideTable).comp table
  let right : Program _ (List (List FixedAffineProductRowSpec))
      Label SideTable :=
    (projectSecond SideTable SideTable).comp table
  let chosen : Program _ (List (List FixedAffineProductRowSpec))
      Label SideTable :=
    (selectByBool SideTable).comp
      (side.fanout (right.fanout left))
  exact (selectFramedListGetD Block []).comp
    (index.fanout chosen)

/-- The template lookup program reads the template of a side label. -/
@[simp] theorem fixedAffineProductTemplateLookupProgram_run
    (tables : FixedAffineProductTemplateTables)
    (sideLabel : Bool × ℕ) :
    (fixedAffineProductTemplateLookupProgram tables).run
      sideLabel = fixedAffineProductTemplateAt tables sideLabel := by
  simp [fixedAffineProductTemplateLookupProgram,
    fixedAffineProductTemplateAt]

end SymPlGH.Bridge
