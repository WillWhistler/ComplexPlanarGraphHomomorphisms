module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnCosetProgramExact

/-!
# Source-paid forward column shear on printed cyclic cosets

Forward transport uses the checked inverse-shear printer with the
negated scalar. The fixed modulus is compiled into a standard TM2;
the original scalar, source index, target index, and every coset row
remain source encoded.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSmithColumnForwardCosetProgram.N := natBitEncoding
open FiniteNetworkCyclicSmithColumnForwardCosetProgram
abbrev FiniteNetworkCyclicSmithColumnForwardCosetProgram.NL := listBitEncoding N
abbrev FiniteNetworkCyclicSmithColumnForwardCosetProgram.Control := prodBitEncoding (prodBitEncoding N N) N

/-- Canonical numeric representative of the negative of a source
scalar in the fixed cyclic ring. -/
def negatedScalar (modulus scalar : ℕ) : ℕ :=
  modulus - scalar % modulus

/-- Standard TM2 for the modular negation control. -/
noncomputable def cyclicNegatedScalarProgram
    (modulus : ℕ) : Program ℕ ℕ N N := by
  let fixedModulus : Program ℕ ℕ N N :=
    constant N N modulus
  let residue : Program ℕ ℕ N N :=
    (projectSecond N N).comp
      (naturalDivMod.comp
        ((Program.identity N).fanout fixedModulus))
  exact subtract.comp (fixedModulus.fanout residue)

/-- The negated scalar program computes the negated scalar. -/
@[simp] theorem cyclicNegatedScalarProgram_run
    (modulus scalar : ℕ) :
    (cyclicNegatedScalarProgram modulus).run scalar =
      negatedScalar modulus scalar := by
  simp [cyclicNegatedScalarProgram, negatedScalar]

/-- Negated control with an arbitrary retained source-encoded
payload. This is shared by the coset and label-word printers. -/
noncomputable def cyclicNegatedColumnControlProgram
    {α : Type} (payloadEncoding : BitEncoding α)
    (modulus : ℕ) :
    Program ((((ℕ × ℕ) × ℕ) × α)) ((((ℕ × ℕ) × ℕ) × α))
      (prodBitEncoding Control payloadEncoding)
      (prodBitEncoding Control payloadEncoding) := by
  let In := prodBitEncoding Control payloadEncoding
  let control : Program _ ((ℕ × ℕ) × ℕ) In Control :=
    projectFirst Control payloadEncoding
  let payload : Program _ α In payloadEncoding :=
    projectSecond Control payloadEncoding
  let scalarSource : Program _ (ℕ × ℕ) In
      (prodBitEncoding N N) :=
    (projectFirst (prodBitEncoding N N) N).comp control
  let scalar : Program _ ℕ In N :=
    (projectFirst N N).comp scalarSource
  let source : Program _ ℕ In N :=
    (projectSecond N N).comp scalarSource
  let target : Program _ ℕ In N :=
    (projectSecond (prodBitEncoding N N) N).comp control
  let newScalar : Program _ ℕ In N :=
    (cyclicNegatedScalarProgram modulus).comp scalar
  exact ((newScalar.fanout source).fanout target).fanout payload

/-- The negated column control program negates the scalar of a column control. -/
@[simp] theorem cyclicNegatedColumnControlProgram_run
    {α : Type} (payloadEncoding : BitEncoding α)
    (modulus scalar source target : ℕ) (payload : α) :
    (cyclicNegatedColumnControlProgram payloadEncoding modulus).run
      (((scalar, source), target), payload) =
        (((negatedScalar modulus scalar, source), target), payload) := by
  simp [cyclicNegatedColumnControlProgram]

/-- Standard TM2 for a forward shear on one framed numeric word. -/
noncomputable def cyclicColumnForwardFramedWordProgram
    (modulus : ℕ) :
    Program (((ℕ × ℕ) × ℕ) × List ℕ) (List ℕ)
      (prodBitEncoding Control NL) NL :=
  (cyclicColumnBackwardFramedWordProgram modulus).comp
    (cyclicNegatedColumnControlProgram NL modulus)

/-- The forward framed word program transports a word along a column operation. -/
@[simp] theorem cyclicColumnForwardFramedWordProgram_run
    (modulus scalar source target : ℕ) (word : List ℕ) :
    (cyclicColumnForwardFramedWordProgram modulus).run
      (((scalar, source), target), word) =
        columnBackwardFramedWord modulus
          (negatedScalar modulus scalar) source target word := by
  simp [cyclicColumnForwardFramedWordProgram]

/-- Standard TM2 for the forward shear on a complete printed coset.
The output retains the binary dimension and every physical row length. -/
noncomputable def cyclicColumnForwardCosetProgram
    (modulus : ℕ) :
    Program (((ℕ × ℕ) × ℕ) × CosetWord) CosetWord
      (prodBitEncoding Control cosetEncoding) cosetEncoding :=
  (cyclicColumnBackwardCosetProgram modulus).comp
    (cyclicNegatedColumnControlProgram cosetEncoding modulus)

/-- The forward column coset program transports a coset along a column operation. -/
@[simp] theorem cyclicColumnForwardCosetProgram_run
    (modulus scalar source target : ℕ) (coset : CosetWord) :
    (cyclicColumnForwardCosetProgram modulus).run
      (((scalar, source), target), coset) =
        columnBackwardFramedCoset modulus
          (negatedScalar modulus scalar) source target coset := by
  simp [cyclicColumnForwardCosetProgram]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
