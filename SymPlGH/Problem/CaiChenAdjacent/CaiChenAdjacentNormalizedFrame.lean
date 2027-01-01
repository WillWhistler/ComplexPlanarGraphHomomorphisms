module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentFullFrameProgram
public import SymPlGH.Complexity.Structured.MalTsevFrameNormalizedTableSemantic

/-!
# Normalized table and membership scan after a physical frame swap

The adjacent full-frame writer prints actual complete rows of the
swapped relation. Composing it with the source-paid
normalization printer gives a costed table for the exchanged variable
order. The final theorem uses the physical Mal'tsev scan;
it retains the exact source-frame and preservation hypotheses.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdjacentNormalizedFrame (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdjacentNormalizedFrame (d : ℕ) := listBitEncoding (F_caiChenAdjacentNormalizedFrame d)
abbrev Rows_caiChenAdjacentNormalizedFrame (d : ℕ) := listBitEncoding (Row_caiChenAdjacentNormalizedFrame d)
abbrev Markers_caiChenAdjacentNormalizedFrame := listBitEncoding unitBitEncoding
abbrev CaiChenAdjacentNormalizedFrame.Source (d : ℕ) :=
  prodBitEncoding Markers_caiChenAdjacentNormalizedFrame (Rows_caiChenAdjacentNormalizedFrame d)
open CaiChenAdjacentNormalizedFrame
abbrev Context_caiChenAdjacentNormalizedFrame (d : ℕ) :=
  prodBitEncoding (Source d) natBitEncoding
abbrev Key_caiChenAdjacentNormalizedFrame (d : ℕ) :=
  prodBitEncoding natBitEncoding (F_caiChenAdjacentNormalizedFrame d)
abbrev Keys_caiChenAdjacentNormalizedFrame (d : ℕ) :=
  listBitEncoding (Key_caiChenAdjacentNormalizedFrame d)
abbrev Table_caiChenAdjacentNormalizedFrame (d : ℕ) :=
  prodBitEncoding (prodBitEncoding (Keys_caiChenAdjacentNormalizedFrame d) (Rows_caiChenAdjacentNormalizedFrame d))
    (optionBitEncoding (Row_caiChenAdjacentNormalizedFrame d))

/-- Run the physical adjacent frame swap, then print its normalized
short-row table with the original encoded coordinate markers. -/
noncomputable def adjacentFullFrameNormalizedTableProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) × ℕ)
      ((List (ℕ × Fin d) × List (List (Fin d))) ×
        Option (List (Fin d)))
      (Context_caiChenAdjacentNormalizedFrame d) (Table_caiChenAdjacentNormalizedFrame d) := by
  let source : Program _
      (List Unit × List (List (Fin d)))
      (Context_caiChenAdjacentNormalizedFrame d) (Source d) :=
    projectFirst (Source d) natBitEncoding
  let markers : Program _ (List Unit)
      (Context_caiChenAdjacentNormalizedFrame d) Markers_caiChenAdjacentNormalizedFrame :=
    (projectFirst Markers_caiChenAdjacentNormalizedFrame (Rows_caiChenAdjacentNormalizedFrame d)).comp source
  let fullRows : Program _
      (List (List (Fin d)))
      (Context_caiChenAdjacentNormalizedFrame d) (Rows_caiChenAdjacentNormalizedFrame d) :=
    adjacentFullFrameProgram d default operation
  exact (malTsevFrameNormalizedShortTableProgram
    d operation).comp (markers.fanout fullRows)

/-- The normalised table program computes the normalised full frame. -/
@[simp] theorem adjacentFullFrameNormalizedTableProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (left : ℕ) :
    (adjacentFullFrameNormalizedTableProgram d default
      operation).run ((markers, rows), left) =
        (malTsevFrameNormalizedShortTableProgram d
          operation).run
            (markers,
              (adjacentFullFrameProgram d default
                operation).run
                  ((markers, rows), left)) := by
  rfl

/-- Every row of the combined physical frame has the declared
source arity. The proof uses row soundness of each driver mode. -/
theorem adjacentFullFrameProgram_rowLength
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n)
    (hnext : right.val = left.val + 1) :
    ∀ row ∈
      (adjacentFullFrameProgram d default
        operation).run
          ((markers, rows), left.val),
      row.length = n := by
  intro row hrow
  rw [adjacentFullFrameProgram_run] at hrow
  rcases List.mem_append.mp hrow with
    hunary | hbinary
  · obtain ⟨tuple, rfl, _⟩ :=
      (adjacentGroupDriverObservedProgram_soundRows
        default operation hmalTsev relation
        hpreserves markers hlen rows hrows hframe
        left right hnext false) row hunary
    simp
  · obtain ⟨tuple, rfl, _⟩ :=
      (adjacentGroupDriverObservedProgram_soundRows
        default operation hmalTsev relation
        hpreserves markers hlen rows hrows hframe
        left right hnext true) row hbinary
    simp

private theorem markers_eq_replicate
    (markers : List Unit) :
    markers = List.replicate markers.length () := by
  apply List.ext_getElem
  · simp
  · intro position hleft hright
    cases markers[position]
    rfl

end SymPlGH.Problem.CaiChen
