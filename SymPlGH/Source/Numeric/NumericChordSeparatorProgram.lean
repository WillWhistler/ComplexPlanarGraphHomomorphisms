module

public import SymPlGH.Source.Fixed.FixedPairingChordSwitchCriterion
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.Natural

/-!
# Check the gaps between two addressed chords

A separating chord has one end strictly between the two
selected chords and its other end strictly outside them.
The tests use only strict comparisons of the six indices.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

/-- The two pairs of positions in the chosen cyclic cut. -/
abbrev NumericChordEndpoints := (ℕ × ℕ) × (ℕ × ℕ)

abbrev NumericChordSeparatorProgram.N := natBitEncoding
open NumericChordSeparatorProgram
abbrev NumericChordSeparatorProgram.NN := prodBitEncoding N N
abbrev B_numericChordSeparatorProgram := boolBitEncoding
abbrev NumericChordSeparatorProgram.BB := prodBitEncoding B_numericChordSeparatorProgram B_numericChordSeparatorProgram

/-- The bit encoding of the endpoints of two chords. -/
abbrev numericChordEndpointsBits := prodBitEncoding NN NN
abbrev PointBits := prodBitEncoding numericChordEndpointsBits N
abbrev EndpointsAndPairBits := prodBitEncoding numericChordEndpointsBits NN

/-- The old chords occupy four distinct positions in increasing order. -/
noncomputable def numericOrderedChordEndpointsProgram :
    Program NumericChordEndpoints Bool numericChordEndpointsBits B_numericChordSeparatorProgram := by
  let first := projectFirst NN NN
  let second := projectSecond NN NN
  let a := (projectFirst N N).comp first
  let b := (projectSecond N N).comp first
  let c := (projectFirst N N).comp second
  let d := (projectSecond N N).comp second
  let ab := lessThan.comp (a.fanout b)
  let bc := lessThan.comp (b.fanout c)
  let cd := lessThan.comp (c.fanout d)
  exact andBoolProgram.comp (ab.fanout (andBoolProgram.comp (bc.fanout cd)))

/-- The program decides whether `a < b < c < d`. -/
@[simp] theorem numericOrderedChordEndpointsProgram_run (a b c d : ℕ) :
    numericOrderedChordEndpointsProgram.run ((a,b),(c,d)) = decide (a < b ∧ b < c ∧ c < d) := by
  simp [numericOrderedChordEndpointsProgram]

/-- Mark a port in the middle gap and a port outside the two chords. -/
noncomputable def numericChordGapProgram :
    Program (NumericChordEndpoints × ℕ) (Bool × Bool) PointBits BB := by
  let endpoints := projectFirst numericChordEndpointsBits N
  let index := projectSecond numericChordEndpointsBits N
  let first := (projectFirst NN NN).comp endpoints
  let second := (projectSecond NN NN).comp endpoints
  let a := (projectFirst N N).comp first
  let b := (projectSecond N N).comp first
  let c := (projectFirst N N).comp second
  let d := (projectSecond N N).comp second
  let middle := andBoolProgram.comp
    ((lessThan.comp (b.fanout index)).fanout (lessThan.comp (index.fanout c)))
  let exterior := orBoolProgram.comp
    ((lessThan.comp (index.fanout a)).fanout (lessThan.comp (d.fanout index)))
  exact middle.fanout exterior

@[simp] theorem numericChordGapProgram_run (a b c d i : ℕ) :
    numericChordGapProgram.run (((a,b),(c,d)),i) =
      (decide (b < i ∧ i < c),decide (i < a ∨ d < i)) := by
  simp [numericChordGapProgram]

/-- Compare the two gap flags of each end of a scanned chord. -/
noncomputable def numericChordSeparatesProgram :
    Program (NumericChordEndpoints × (ℕ × ℕ)) Bool EndpointsAndPairBits B_numericChordSeparatorProgram := by
  let endpoints := projectFirst numericChordEndpointsBits NN
  let pair := projectSecond numericChordEndpointsBits NN
  let first := numericChordGapProgram.comp (endpoints.fanout ((projectFirst N N).comp pair))
  let second := numericChordGapProgram.comp (endpoints.fanout ((projectSecond N N).comp pair))
  let separates := ofFiniteDomain (prodBitEncoding BB BB) B_numericChordSeparatorProgram
    (fun bits : (Bool × Bool) × (Bool × Bool) =>
      (bits.1.1 && bits.2.2) || (bits.2.1 && bits.1.2))
  exact separates.comp (first.fanout second)

/-- Running `numericChordSeparatesProgram` on `(((a,b),(c,d)),(x,y))` returns `decide ((b < x ∧ x <
    c ∧ (y < a ∨ d < y)) ∨ (b < y ∧ y < c ∧ (x < a ∨ d < x)))`. -/
@[simp] theorem numericChordSeparatesProgram_run (a b c d x y : ℕ) :
    numericChordSeparatesProgram.run (((a,b),(c,d)),(x,y)) =
      decide ((b < x ∧ x < c ∧ (y < a ∨ d < y)) ∨ (b < y ∧ y < c ∧ (x < a ∨ d < x))) := by
  simp [numericChordSeparatesProgram, Bool.and_assoc]

end SymPlGH.Source
