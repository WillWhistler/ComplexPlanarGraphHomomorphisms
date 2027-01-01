module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPhysicalWireProgram
public import SymPlGH.Bridge.Gaussian.GaussianBorderedAuxiliaryPrefixProgram

/-!
# Input-paid ordinary bordered auxiliary modes

Every fixed chart has a finite auxiliary rank. A public vertex label
selects both that rank and its fixed unit frames. Prefixes place the
vertex's auxiliary modes after all earlier vertices, in the public
left-then-right row order. No binary count is expanded without an
actual vertex frame.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Bridge.ClosedPortTableUniform
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {P : Presentation 2}

def fixedOrdinaryAuxiliaryTokenRows
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool) : List (List Unit) :=
  if right then
    List.ofFn fun label : Fin P.palette.right.length =>
      List.replicate (tables.right label).auxiliaryCount ()
  else
    List.ofFn fun label : Fin P.palette.left.length =>
      List.replicate (tables.left label).auxiliaryCount ()

/-- A fixed palette lookup supplies exactly the vertex's auxiliary
mode frames. The empty default applies only to malformed labels. -/
noncomputable def flatRowOrdinaryAuxiliaryTokensProgram
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool) :
    Program FlatRow (List Unit)
      flatRowEncoding (listBitEncoding unitBitEncoding) := by
  let label := projectFirst natBitEncoding
    (listBitEncoding natBitEncoding)
  let table := constant flatRowEncoding
    (listBitEncoding (listBitEncoding unitBitEncoding))
    (fixedOrdinaryAuxiliaryTokenRows tables right)
  exact (selectFramedListGetD
    (listBitEncoding unitBitEncoding) []).comp
      (label.fanout table)

/-- The auxiliary tokens program lists the auxiliary tokens of a row. -/
@[simp] theorem flatRowOrdinaryAuxiliaryTokensProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool) (row : FlatRow) :
    (flatRowOrdinaryAuxiliaryTokensProgram tables right).run row =
      (fixedOrdinaryAuxiliaryTokenRows tables right)[row.1]?.getD [] := rfl

/-- The auxiliary tokens of a left row are the auxiliary modes of its chart. -/
theorem flatRowOrdinaryAuxiliaryTokensProgram_left
    (tables : OrdinaryBorderedMatchgatePalette P)
    (label : Fin P.palette.left.length) (ports : List ℕ) :
    (flatRowOrdinaryAuxiliaryTokensProgram tables false).run
        (label.val, ports) =
      List.replicate (tables.left label).auxiliaryCount () := by
  simp [fixedOrdinaryAuxiliaryTokenRows]

/-- The auxiliary tokens of a right row are the auxiliary modes of its chart. -/
theorem flatRowOrdinaryAuxiliaryTokensProgram_right
    (tables : OrdinaryBorderedMatchgatePalette P)
    (label : Fin P.palette.right.length) (ports : List ℕ) :
    (flatRowOrdinaryAuxiliaryTokensProgram tables true).run
        (label.val, ports) =
      List.replicate (tables.right label).auxiliaryCount () := by
  simp [fixedOrdinaryAuxiliaryTokenRows]

/-- Select one auxiliary frame row for each public vertex. -/
noncomputable def rawCodeOrdinaryAuxiliaryTokenRowsProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program RawCode (List (List Unit))
      rawCodeBitEncoding
      (listBitEncoding (listBitEncoding unitBitEncoding)) := by
  let sides := rawCodeFlatSidesProgram
  let left := (projectFirst
    (listBitEncoding flatRowEncoding)
    (listBitEncoding flatRowEncoding)).comp sides
  let right := (projectSecond
    (listBitEncoding flatRowEncoding)
    (listBitEncoding flatRowEncoding)).comp sides
  let leftTokens := (mapFramedList
    (flatRowOrdinaryAuxiliaryTokensProgram tables false)).comp left
  let rightTokens := (mapFramedList
    (flatRowOrdinaryAuxiliaryTokensProgram tables true)).comp right
  exact (appendFramedList
    (listBitEncoding unitBitEncoding)).comp
      (leftTokens.fanout rightTokens)

/-- The auxiliary token rows program writes the auxiliary tokens of each row. -/
@[simp] theorem rawCodeOrdinaryAuxiliaryTokenRowsProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) :
    (rawCodeOrdinaryAuxiliaryTokenRowsProgram tables).run code =
      (code.left.map fun row =>
        (flatRowOrdinaryAuxiliaryTokensProgram tables false).run
          (flattenRow row)) ++
      (code.right.map fun row =>
        (flatRowOrdinaryAuxiliaryTokensProgram tables true).run
          (flattenRow row)) := by
  change
    (mapFramedList
      (flatRowOrdinaryAuxiliaryTokensProgram tables false)).run
        (code.left.map flattenRow) ++
      (mapFramedList
      (flatRowOrdinaryAuxiliaryTokensProgram tables true)).run
        (code.right.map flattenRow) = _
  simp [List.map_map, Function.comp_def]

/-- One physical frame per actual auxiliary mode. -/
noncomputable def rawCodeOrdinaryAuxiliaryTokensProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program RawCode (List Unit)
      rawCodeBitEncoding (listBitEncoding unitBitEncoding) :=
  (flattenFramedList unitBitEncoding).comp
    (rawCodeOrdinaryAuxiliaryTokenRowsProgram tables)

/-- Auxiliary ranks come directly from the exact
local packets. -/
noncomputable def rawCodeOrdinaryAuxiliaryCountsProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program RawCode (List ℕ)
      rawCodeBitEncoding (listBitEncoding natBitEncoding) :=
  (mapFramedList
    (projectFirst natBitEncoding
      (prodBitEncoding P.bitEncoding
        (listBitEncoding
          (prodBitEncoding
            (prodBitEncoding natBitEncoding natBitEncoding)
            P.bitEncoding))))).comp
      (rawCodeOrdinaryLocalPacketsProgram tables)

/-- The auxiliary counts program lists the auxiliary count of each row. -/
@[simp] theorem rawCodeOrdinaryAuxiliaryCountsProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) :
    (rawCodeOrdinaryAuxiliaryCountsProgram tables).run code =
      ((rawCodeOrdinaryLocalPacketsProgram tables).run code).map
        Prod.fst := rfl

/-- Source-paid left-then-right prefix offsets of actual auxiliary
ranks. The prefix excludes the current vertex. -/
noncomputable def rawCodeOrdinaryAuxiliaryPrefixProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program RawCode (List ℕ)
      rawCodeBitEncoding (listBitEncoding natBitEncoding) :=
  auxiliaryVertexPrefixRowProgram.comp
    (rawCodeOrdinaryAuxiliaryCountsProgram tables)

/-- The auxiliary prefix program lists the prefix sums of the auxiliary counts. -/
theorem rawCodeOrdinaryAuxiliaryPrefixProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) :
    (rawCodeOrdinaryAuxiliaryPrefixProgram tables).run code =
      let counts :=
        (rawCodeOrdinaryAuxiliaryCountsProgram tables).run code
      (List.range counts.length).map fun index =>
        (counts.take index).sum := by
  simp [rawCodeOrdinaryAuxiliaryPrefixProgram]

/-- A zero-coupled dummy mode makes the total sparse matrix order
even when the actual number of auxiliary modes is odd. The dummy is
one constant frame, and no local or wire record touches it. -/
noncomputable def rawCodeOrdinaryEvenModeRangeProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program RawCode (List ℕ)
      rawCodeBitEncoding (listBitEncoding natBitEncoding) := by
  let wire := rawCodeOrdinaryEdgeTokensProgram
  let physical := (appendFramedList unitBitEncoding).comp
    (wire.fanout wire)
  let all := (appendFramedList unitBitEncoding).comp
    (physical.fanout (rawCodeOrdinaryAuxiliaryTokensProgram tables))
  let odd := parity.comp
    ((lengthFramedList unitBitEncoding).comp all)
  let dummy := constant rawCodeBitEncoding
    (listBitEncoding unitBitEncoding) [()]
  let empty := constant rawCodeBitEncoding
    (listBitEncoding unitBitEncoding) []
  let extra := (selectByBool
    (listBitEncoding unitBitEncoding)).comp
      (odd.fanout (dummy.fanout empty))
  exact wirePairIndicesProgram.comp
    ((appendFramedList unitBitEncoding).comp
      (all.fanout extra))

/-- The even mode range program lists the modes of the compiled code. -/
theorem rawCodeOrdinaryEvenModeRangeProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) :
    (rawCodeOrdinaryEvenModeRangeProgram tables).run code =
      let n :=
        2 * (rawCodeOrdinaryEdgeTokensProgram.run code).length +
          ((rawCodeOrdinaryAuxiliaryTokensProgram tables).run
            code).length
      List.range (n + n % 2) := by
  let n :=
    2 * (rawCodeOrdinaryEdgeTokensProgram.run code).length +
      ((rawCodeOrdinaryAuxiliaryTokensProgram tables).run
        code).length
  simp [rawCodeOrdinaryEvenModeRangeProgram,
    List.length_append]
  congr 1
  let e := (rawCodeOrdinaryEdgeTokensProgram.run code).length
  let a := ((rawCodeOrdinaryAuxiliaryTokensProgram tables).run
    code).length
  have hpar : (e + (e + a)) % 2 = a % 2 := by
    calc
      (e + (e + a)) % 2 = (2 * e + a) % 2 := by
        congr 1
        omega
      _ = a % 2 := by simp [Nat.add_mod]
  rw [hpar]
  rcases Nat.mod_two_eq_zero_or_one a with hzero | hone
  · simp [hzero, a]
    omega
  · simp [hone, a]
    omega

/-- The compiled code has an even number of modes. -/
theorem rawCodeOrdinaryEvenModeRangeProgram_even
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) :
    ∃ m : ℕ,
      (rawCodeOrdinaryEvenModeRangeProgram tables).run code =
        List.range (2 * m) := by
  rw [rawCodeOrdinaryEvenModeRangeProgram_run]
  let n :=
    2 * (rawCodeOrdinaryEdgeTokensProgram.run code).length +
      ((rawCodeOrdinaryAuxiliaryTokensProgram tables).run
        code).length
  have heven : (n + n % 2) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one n with hzero | hone
    · simp [hzero]
    · simp [hone, Nat.add_mod]
  obtain ⟨m, hm⟩ := (Nat.even_iff).mpr heven
  refine ⟨m, ?_⟩
  have hn :
      (rawCodeOrdinaryEdgeTokensProgram.run code).length +
          (rawCodeOrdinaryEdgeTokensProgram.run code).length +
            ((rawCodeOrdinaryAuxiliaryTokensProgram tables).run
              code).length = n := by
    dsimp [n]
    omega
  rw [← hn] at hm
  simpa [two_mul, Nat.add_assoc] using congrArg List.range hm

end SymPlGH.Bridge.Gaussian
