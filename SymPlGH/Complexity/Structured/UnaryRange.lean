module

public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Encoding.UnaryNatural

/-!
# Enumerating a unary dimension

The unary natural word is exactly the framed encoding of a list of that many
unit markers. The indexed framed-list host generates one binary
index per physical marker. This yields one standard polynomial-time two-tape
program for `List.range n`; the output length is paid for by the input frames.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH
open SymPlGH.Complexity

/-- Reinterpret a unary natural word as its list of physical unit markers.
The input and output encodings have exactly the same bytes. -/
noncomputable def unaryMarkers :
    Program ℕ (List Unit)
      unaryNatBitEncoding (listBitEncoding unitBitEncoding) where
  run n := List.replicate n ()
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun n : ℕ => List.replicate n ())
      (function := fun n : ℕ => List.replicate n ())
      (raw := (Program.identity
        (listBitEncoding unitBitEncoding)).outputSize)
    · intro n
      rfl
    · intro n
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun n : ℕ => List.replicate n ())
      (function := fun n : ℕ => List.replicate n ())
      (raw := (Program.identity
        (listBitEncoding unitBitEncoding)).polytime)
    · intro n
      rfl
    · intro n
      rfl

/-- Print `0, ..., n-1` as a framed binary-natural list from a unary `n`.
The indexed host consumes one existing marker before emitting each entry. -/
noncomputable def unaryRange :
    Program ℕ (List ℕ)
      unaryNatBitEncoding (listBitEncoding natBitEncoding) :=
  ((mapFramedList
      (projectFirst natBitEncoding unitBitEncoding)).comp
    (enumerateFramedList unitBitEncoding)).comp unaryMarkers

/-- The program returns `0, …, n - 1` for a unary input `n`. -/
@[simp]
theorem unaryRange_run (n : ℕ) :
    unaryRange.run n = List.range n := by
  simp [unaryRange, unaryMarkers, List.mapIdx_eq_ofFn,
    List.ofFn_eq_map, Function.comp_def,
    List.map_coe_finRange_eq_range]

end SymPlGH.Complexity.Structured
