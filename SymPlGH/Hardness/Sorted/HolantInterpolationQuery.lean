module

public import SymPlGH.Hardness.Sorted.HolantInterpolationValue
public import SymPlGH.Hardness.Sorted.HolantLadderProgram
public import SymPlGH.Bridge.SingleLeftDynamicBoundaryQuery
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyIncidencePrinter
public import SymPlGH.Bridge.SmallDomainAlgorithm
public import SymPlGH.Bridge.PlanarHomFieldAnswerReverse
public import SymPlGH.Bridge.PlanarHomFieldAnswerRecode
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedUnaryIndices
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.UnaryRange
public import PlanarHom.SourceUnaryRecode
public import PlanarHom.LocalUnaryRecode
public import PlanarHom.SourceListRecode
public import PlanarHom.ListMapMachines
public import PlanarHom.ListUnaryLengthMachine
public import PlanarHom.ProductRepresentativeMachines

/-!
# Product interpolation on plane Holant codes

Lemma 21.2 at the level of plane Holant codes (`HolantProductInterpolation`).
Let a palette have the ternary equality on the left, the identity on the
right and a binary left label `B`, and let `N` vanish where `B` does and
have product maps from `B`. A plane code over the palette extended by `N`
with `m` rows of `N` is answered by the queries in which every `N`-row is
replaced by the ladder with `j` rungs (`j = 1, …, r`, `r` the number of
classes of products of `m` entries of `B`), a plane two-terminal gadget
drawn in the disc of the replaced edge; each query is a plane input of the
original palette (`singleLeftDynamicBoundaryQueryProgram`). The query
values are the power sums `∑_σ rest(σ) (∏ B)^j` and the Lagrange recovery
over the classes of products returns `∑_σ rest(σ) ∏ N`, the value of the
code (`holantProductInterpolation`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.HolantLadder

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Hardness.Sorted.Cycles SymPlGH.Bridge.ClosedPortTableUniform
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open PlanarHom.ProductCompatibility PlanarHom.ExponentProductTables
open PlanarHom.ProductInterpolationPreparationMachines
open scoped BigOperators Classical

variable {d : ℕ}

section Programs

variable (P : Presentation d)

/-- The palette extended by one binary left label. -/
abbrev appended (X : Fin d → Fin d → P.K) : Presentation d := P.extend [binaryOfColours X] []

/-- The number of rows of the appended label, read from the encoded input. -/
def degreeProgram (X : Fin d → Fin d → P.K) :
    Program (PlaneInput (appended P X)) ℕ (planeInputBitEncoding (appended P X)) unaryNatBitEncoding :=
  let marked := equal.comp ((projectFirst natBitEncoding (listBitEncoding natBitEncoding)).fanout
    (constant flatRowEncoding natBitEncoding P.palette.left.length))
  (framedListLengthUnary flatRowEncoding).comp
    ((filterFramedList marked).comp (rawCodeLeftFlatRowsProgram.comp (planeInputRawCodeProgram (appended P X))))

/-- The degree program counts the rows of the appended label. -/
theorem degreeProgram_run (X : Fin d → Fin d → P.K) (input : PlaneInput (appended P X)) :
    (degreeProgram P X).run input = (markedRows P.palette input.val).length := by
  change ((filterFramedList (equal.comp
    ((projectFirst natBitEncoding (listBitEncoding natBitEncoding)).fanout
      (constant flatRowEncoding natBitEncoding P.palette.left.length)))).run
      (rawCodeLeftFlatRowsProgram.run input.val)).length = _
  rw [rawCodeLeftFlatRowsProgram_run, filterFramedList_run, List.filter_map, List.length_map]
  rfl

/-- The same code read with another appended binary table. -/
def reweight (X Y : Fin d → Fin d → P.K) (input : PlaneInput (appended P X)) :
    PlaneInput (appended P Y) := by
  refine ⟨input.val, ⟨⟨?_, input.property.1.2⟩, input.property.2⟩⟩
  intro row member
  have valid : row.Valid (P.palette.left ++ [binaryOfColours X]) := input.property.1.1 row member
  obtain ⟨binary, existing⟩ := row_cases P.palette.left (binaryOfColours X) row valid
  change row.Valid (P.palette.left ++ [binaryOfColours Y])
  by_cases marked : row.label = P.palette.left.length
  · have bound : row.label < (P.palette.left ++ [binaryOfColours Y]).length := by simp [marked]
    refine ⟨bound, ?_⟩
    have lookup : (P.palette.left ++ [binaryOfColours Y]).get ⟨row.label, bound⟩ = binaryOfColours Y := by
      rw [List.get_eq_getElem, List.getElem_append_right marked.ge]
      simp [marked]
    rw [lookup]
    exact binary marked
  · exact Row.valid_append row P.palette.left [binaryOfColours Y] (existing marked)

/-- Reweighting keeps the underlying code. -/
@[simp] theorem reweight_val (X Y : Fin d → Fin d → P.K) (input : PlaneInput (appended P X)) :
    (reweight P X Y input).val = input.val := rfl

end Programs

end SymPlGH.Hardness.Sorted.HolantLadder
