module

public import SymPlGH.Bridge.BoundedFeatureCoordinateOrder
public import SymPlGH.Bridge.FixedMatrixActionSuppliedTable
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Fixed finite generator-table lookup

The generator palette and its order are compiled constants. From a
unary degree bound, a fixed list of standard-TM2 action-table
programs prints one grid table per generator. A supplied exact bit
encoding of the finite generator label supports a costed lookup in
that list. The order and its coverage remain explicit resources.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

variable {X A : Type}
  [Fintype X] [DecidableEq X]
  [Fintype A] [BEq A] [LawfulBEq A]

/-- Print every fixed generator's physical grid table in a supplied
finite generator order. -/
noncomputable def fixedGeneratorActionTablesProgram
    {d : ℕ} (P : Presentation d)
    (generators : A → Matrix X X P.K)
    (coordinates : List (X × X))
    (generatorOrder : List A) :
    Program ℕ (List (List (List P.K)))
      unaryNatBitEncoding
      (listBitEncoding
        (listBitEncoding (listBitEncoding P.bitEncoding))) :=
  listFixedPrograms unaryNatBitEncoding
    (listBitEncoding (listBitEncoding P.bitEncoding))
    (generatorOrder.map fun a =>
      fixedMatrixActionGridTableProgram P
        (generators a) coordinates)

/-- The action tables program computes the action tables of the generators. -/
@[simp] theorem fixedGeneratorActionTablesProgram_run
    {d : ℕ} (P : Presentation d)
    (generators : A → Matrix X X P.K)
    (coordinates : List (X × X))
    (generatorOrder : List A) (n : ℕ) :
    (fixedGeneratorActionTablesProgram P generators
      coordinates generatorOrder).run n =
      generatorOrder.map (fun a =>
        (fixedMatrixActionGridTableProgram P
          (generators a) coordinates).run n) := by
  simp [fixedGeneratorActionTablesProgram,
    List.map_map]

/-- A standard-TM2 lookup into the printed table family. The finite
label encoding is an explicit fixed-palette resource. -/
noncomputable def fixedGeneratorActionTableLookupProgram
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (coordinates : List (X × X))
    (generatorOrder : List A) :
    Program (A × ℕ) (List (List P.K))
      (prodBitEncoding aEncoding unaryNatBitEncoding)
      (listBitEncoding (listBitEncoding P.bitEncoding)) := by
  let U := unaryNatBitEncoding
  let T := listBitEncoding (listBitEncoding P.bitEncoding)
  let label := projectFirst aEncoding U
  let degree := projectSecond aEncoding U
  let index := (ofFiniteDomain aEncoding natBitEncoding
    (fun a : A => generatorOrder.idxOf a)).comp label
  let tables := (fixedGeneratorActionTablesProgram
    P generators coordinates generatorOrder).comp degree
  exact (selectFramedListGetD T []).comp
    (index.fanout tables)

/-- Lookup recovers the printed grid table of any generator listed
in the supplied finite palette order. -/
theorem fixedGeneratorActionTableLookupProgram_run
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (coordinates : List (X × X))
    (generatorOrder : List A)
    (a : A) (ha : a ∈ generatorOrder)
    (n : ℕ) :
    (fixedGeneratorActionTableLookupProgram P aEncoding
      generators coordinates generatorOrder).run (a, n) =
      (fixedMatrixActionGridTableProgram P
        (generators a) coordinates).run n := by
  simp only [fixedGeneratorActionTableLookupProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    ofFiniteDomain_run,
    selectFramedListGetD_run,
    fixedGeneratorActionTablesProgram_run]
  rw [List.getElem?_map,
    List.getElem?_idxOf ha]
  rfl

/-- Every finite generator type has a canonical construction-time
order. It is a fixed palette resource, independent of the changing
unary degree. -/
noncomputable def canonicalGeneratorOrder : List A :=
  List.ofFn (Fintype.equivFin A).symm

/-- Every generator occurs in the canonical generator order. -/
theorem canonicalGeneratorOrder_cover (a : A) :
    a ∈ canonicalGeneratorOrder (A := A) := by
  rw [canonicalGeneratorOrder, List.mem_ofFn]
  exact ⟨(Fintype.equivFin A) a,
    (Fintype.equivFin A).symm_apply_apply a⟩

/-- The canonical generator order has length equal to the number of generators. -/
@[simp] theorem canonicalGeneratorOrder_length :
    (canonicalGeneratorOrder (A := A)).length =
      Fintype.card A := by
  simp [canonicalGeneratorOrder]

end SymPlGH.Bridge
