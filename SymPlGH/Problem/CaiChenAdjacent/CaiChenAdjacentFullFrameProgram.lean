module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentUnaffectedFrame
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# A source-paid frame writer for one adjacent variable swap

Run the exact unary and binary affected-level group drivers against
the same source frame and append their complete swapped witness rows.
Each driver also retains the initial swapped source frame. The two
fixed-mode programs and the physical append give a polynomial TM2
program; its `MalTsevFrame` theorem is below.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdjacentFullFrameProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdjacentFullFrameProgram (d : ℕ) := listBitEncoding (F_caiChenAdjacentFullFrameProgram d)
abbrev Rows_caiChenAdjacentFullFrameProgram (d : ℕ) := listBitEncoding (Row_caiChenAdjacentFullFrameProgram d)
abbrev Markers_caiChenAdjacentFullFrameProgram := listBitEncoding unitBitEncoding
abbrev CaiChenAdjacentFullFrameProgram.Source (d : ℕ) :=
  prodBitEncoding Markers_caiChenAdjacentFullFrameProgram (Rows_caiChenAdjacentFullFrameProgram d)
open CaiChenAdjacentFullFrameProgram
abbrev Context_caiChenAdjacentFullFrameProgram (d : ℕ) :=
  prodBitEncoding (Source d) natBitEncoding
abbrev State_caiChenAdjacentFullFrameProgram (d : ℕ) :=
  prodBitEncoding (Row_caiChenAdjacentFullFrameProgram d) (Rows_caiChenAdjacentFullFrameProgram d)

/-- The accumulated complete rows from one fixed driver mode. -/
noncomputable def adjacentDriverModeRowsProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool) :
    Program
      ((List Unit × List (List (Fin d))) × ℕ)
      (List (List (Fin d)))
      (Context_caiChenAdjacentFullFrameProgram d) (Rows_caiChenAdjacentFullFrameProgram d) :=
  (projectSecond (Row_caiChenAdjacentFullFrameProgram d) (Rows_caiChenAdjacentFullFrameProgram d)).comp
    ((projectSecond (Context_caiChenAdjacentFullFrameProgram d) (State_caiChenAdjacentFullFrameProgram d)).comp
      (adjacentGroupDriverObservedProgram d default
        operation binary))

/-- The driver mode rows program computes the observed driver rows. -/
@[simp] theorem adjacentDriverModeRowsProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool)
    (input :
      (List Unit × List (List (Fin d))) × ℕ) :
    (adjacentDriverModeRowsProgram d default
      operation binary).run input =
        ((adjacentGroupDriverObservedProgram d default
          operation binary).run input).2.2 := by
  rfl

/-- A single source-paid program printing one complete swapped frame
for both affected levels and all unaffected levels. -/
noncomputable def adjacentFullFrameProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) × ℕ)
      (List (List (Fin d)))
      (Context_caiChenAdjacentFullFrameProgram d) (Rows_caiChenAdjacentFullFrameProgram d) :=
  (appendFramedList (Row_caiChenAdjacentFullFrameProgram d)).comp
    ((adjacentDriverModeRowsProgram d default
      operation false).fanout
        (adjacentDriverModeRowsProgram d default
          operation true))

/-- The full frame program computes the full frame. -/
@[simp] theorem adjacentFullFrameProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input :
      (List Unit × List (List (Fin d))) × ℕ) :
    (adjacentFullFrameProgram d default
      operation).run input =
        ((adjacentGroupDriverObservedProgram d default
          operation false).run input).2.2 ++
        ((adjacentGroupDriverObservedProgram d default
          operation true).run input).2.2 := by
  simp [adjacentFullFrameProgram]

/-- The combined physical output is a frame of the source relation
with the adjacent coordinates exchanged. -/
theorem adjacentFullFrameProgram_isFrame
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
    MalTsevFrame
      (SwappedRelation relation left right)
      (fun tuple => List.ofFn tuple ∈
        (adjacentFullFrameProgram d default
          operation).run
            ((markers, rows), left.val)) := by
  let unaryRows :=
    ((adjacentGroupDriverObservedProgram d default
      operation false).run
        ((markers, rows), left.val)).2.2
  let binaryRows :=
    ((adjacentGroupDriverObservedProgram d default
      operation true).run
        ((markers, rows), left.val)).2.2
  have hrun :
      (adjacentFullFrameProgram d default
        operation).run ((markers, rows), left.val) =
          unaryRows ++ binaryRows := by
    simp [unaryRows, binaryRows]
  rw [hrun]
  refine ⟨?_, ?_, ?_⟩
  · intro tuple hrow
    rcases List.mem_append.mp hrow with
      hunary | hbinary
    · have hsound :=
        adjacentGroupDriverObservedProgram_soundRows
          default operation hmalTsev relation
          hpreserves markers hlen rows hrows hframe
          left right hnext false
      obtain ⟨witness, hsame, hwitness⟩ :=
        hsound (List.ofFn tuple) hunary
      exact (List.ofFn_injective hsame) ▸ hwitness
    · have hsound :=
        adjacentGroupDriverObservedProgram_soundRows
          default operation hmalTsev relation
          hpreserves markers hlen rows hrows hframe
          left right hnext true
      obtain ⟨witness, hsame, hwitness⟩ :=
        hsound (List.ofFn tuple) hbinary
      exact (List.ofFn_injective hsame) ▸ hwitness
  · intro tuple htuple
    have hpair := coPrefixAt_refl tuple htuple
      (rfl : tuple left = tuple left)
    obtain ⟨witnessFirst, _, hrow, _, _, _, _⟩ :=
      adjacentGroupDriverObservedProgram_framePair
        default operation hmalTsev relation
        hpreserves markers hlen rows hrows hframe
        left right hnext false _ _ hpair
    exact ⟨witnessFirst,
      List.mem_append.mpr (Or.inl hrow)⟩
  · intro index first second hfirst hsecond hprefix
    have hpair : CoPrefixAt
        (SwappedRelation relation left right)
        index (first index) (second index) :=
      ⟨first, second, hfirst, hsecond,
        rfl, rfl, hprefix⟩
    by_cases hleft : index = left
    · subst index
      obtain ⟨witnessFirst, witnessSecond,
        hrowFirst, hrowSecond, hvalueFirst,
        hvalueSecond, hshared⟩ :=
          adjacentGroupDriverObservedProgram_framePair
            default operation hmalTsev relation
            hpreserves markers hlen rows hrows hframe
            left right hnext false _ _ hpair
      exact ⟨witnessFirst, witnessSecond,
        List.mem_append.mpr (Or.inl hrowFirst),
        List.mem_append.mpr (Or.inl hrowSecond),
        hvalueFirst, hvalueSecond, hshared⟩
    · by_cases hright : index = right
      · subst index
        obtain ⟨witnessFirst, witnessSecond,
          hrowFirst, hrowSecond, hvalueFirst,
          hvalueSecond, hshared⟩ :=
            adjacentGroupDriverObservedProgram_framePair
              default operation hmalTsev relation
              hpreserves markers hlen rows hrows hframe
              left right hnext true _ _ hpair
        exact ⟨witnessFirst, witnessSecond,
          List.mem_append.mpr (Or.inr hrowFirst),
          List.mem_append.mpr (Or.inr hrowSecond),
          hvalueFirst, hvalueSecond, hshared⟩
      · obtain ⟨witnessFirst, witnessSecond,
          hrowFirst, hrowSecond, hvalueFirst,
          hvalueSecond, hshared⟩ :=
            adjacentGroupDriverObservedProgram_unaffected_pair
              default operation relation markers rows
              hframe left right index hnext hleft
              hright false _ _ hpair
        exact ⟨witnessFirst, witnessSecond,
          List.mem_append.mpr (Or.inl hrowFirst),
          List.mem_append.mpr (Or.inl hrowSecond),
          hvalueFirst, hvalueSecond, hshared⟩

end SymPlGH.Problem.CaiChen
