module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductPresentation
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialNonAffineWireEquationsProgram
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid product-coordinate row at one affine occurrence

The fixed equation certificate expands each homomorphism term into
its cyclic-factor coefficients. The writer resolves the local port
through the official raw code, then flattens `(wire, factor)` to one
numeric variable index. The complete raw code and the physically
framed expanded row pay for every output bit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkAffineProductOccurrenceRowProgram := natBitEncoding
abbrev FiniteNetworkAffineProductOccurrenceRowProgram.NN := prodBitEncoding N_finiteNetworkAffineProductOccurrenceRowProgram N_finiteNetworkAffineProductOccurrenceRowProgram
open FiniteNetworkAffineProductOccurrenceRowProgram
abbrev Triple_finiteNetworkAffineProductOccurrenceRowProgram := prodBitEncoding N_finiteNetworkAffineProductOccurrenceRowProgram NN
abbrev Triples_finiteNetworkAffineProductOccurrenceRowProgram := listBitEncoding Triple_finiteNetworkAffineProductOccurrenceRowProgram
abbrev FiniteNetworkAffineProductOccurrenceRowProgram.MaybePair := optionBitEncoding NN
abbrev FiniteNetworkAffineProductOccurrenceRowProgram.MaybePairs := listBitEncoding MaybePair
abbrev FiniteNetworkAffineProductOccurrenceRowProgram.RawVertex := prodBitEncoding rawCodeBitEncoding N_finiteNetworkAffineProductOccurrenceRowProgram
abbrev RawVertexTriple := prodBitEncoding RawVertex Triple_finiteNetworkAffineProductOccurrenceRowProgram
abbrev Input_finiteNetworkAffineProductOccurrenceRowProgram := prodBitEncoding rawCodeBitEncoding
  (prodBitEncoding N_finiteNetworkAffineProductOccurrenceRowProgram Triples_finiteNetworkAffineProductOccurrenceRowProgram)
abbrev RowOutput := prodBitEncoding MaybePairs N_finiteNetworkAffineProductOccurrenceRowProgram

/-- The source-paid arithmetic on a printed wire-factor pair. -/
noncomputable def affineProductVariableIndexProgram
    (factorCount : ℕ) :
    Program (ℕ × ℕ) ℕ NN N_finiteNetworkAffineProductOccurrenceRowProgram := by
  let wire : Program _ ℕ NN N_finiteNetworkAffineProductOccurrenceRowProgram := projectFirst N_finiteNetworkAffineProductOccurrenceRowProgram N_finiteNetworkAffineProductOccurrenceRowProgram
  let factor : Program _ ℕ NN N_finiteNetworkAffineProductOccurrenceRowProgram := projectSecond N_finiteNetworkAffineProductOccurrenceRowProgram N_finiteNetworkAffineProductOccurrenceRowProgram
  let fixedCount : Program _ ℕ NN N_finiteNetworkAffineProductOccurrenceRowProgram := constant NN N_finiteNetworkAffineProductOccurrenceRowProgram factorCount
  exact add.comp
    ((multiplication.comp (wire.fanout fixedCount)).fanout factor)

/-- The variable index program computes the index of a wire factor variable. -/
@[simp] theorem affineProductVariableIndexProgram_run
    (factorCount wire factor : ℕ) :
    (affineProductVariableIndexProgram factorCount).run
      (wire, factor) = wire * factorCount + factor := by
  simp [affineProductVariableIndexProgram]

/-- One physical `(port, factor, coefficient)` term becomes the
corresponding numeric variable/coefficient pair. An invalid port is
kept as `none`. -/
noncomputable def rawAffineProductOccurrenceTermProgram
    (factorCount : ℕ) :
    Program ((RawCode × ℕ) × (ℕ × (ℕ × ℕ)))
      (Option (ℕ × ℕ)) RawVertexTriple MaybePair := by
  let retained : Program _ (RawCode × ℕ) RawVertexTriple
      RawVertex := projectFirst RawVertex Triple_finiteNetworkAffineProductOccurrenceRowProgram
  let code : Program _ RawCode RawVertexTriple
      rawCodeBitEncoding :=
    (projectFirst rawCodeBitEncoding N_finiteNetworkAffineProductOccurrenceRowProgram).comp retained
  let vertex : Program _ ℕ RawVertexTriple N_finiteNetworkAffineProductOccurrenceRowProgram :=
    (projectSecond rawCodeBitEncoding N_finiteNetworkAffineProductOccurrenceRowProgram).comp retained
  let term : Program _ (ℕ × (ℕ × ℕ)) RawVertexTriple Triple_finiteNetworkAffineProductOccurrenceRowProgram :=
    projectSecond RawVertex Triple_finiteNetworkAffineProductOccurrenceRowProgram
  let port : Program _ ℕ RawVertexTriple N_finiteNetworkAffineProductOccurrenceRowProgram :=
    (projectFirst N_finiteNetworkAffineProductOccurrenceRowProgram NN).comp term
  let factorCoefficient : Program _ (ℕ × ℕ)
      RawVertexTriple NN :=
    (projectSecond N_finiteNetworkAffineProductOccurrenceRowProgram NN).comp term
  let factor : Program _ ℕ RawVertexTriple N_finiteNetworkAffineProductOccurrenceRowProgram :=
    (projectFirst N_finiteNetworkAffineProductOccurrenceRowProgram N_finiteNetworkAffineProductOccurrenceRowProgram).comp factorCoefficient
  let coefficient : Program _ ℕ RawVertexTriple N_finiteNetworkAffineProductOccurrenceRowProgram :=
    (projectSecond N_finiteNetworkAffineProductOccurrenceRowProgram N_finiteNetworkAffineProductOccurrenceRowProgram).comp factorCoefficient
  let wireFactor : Program _ (Option (ℕ × ℕ))
      RawVertexTriple MaybePair :=
    rawPortPinWireEquationProgram.comp
      (code.fanout (vertex.fanout (port.fanout factor)))
  let variableIndex : Program _ (Option ℕ) RawVertexTriple
      (optionBitEncoding N_finiteNetworkAffineProductOccurrenceRowProgram) :=
    (mapOptionProgram
      (affineProductVariableIndexProgram factorCount) 0).comp
        wireFactor
  exact optionalWireEquationProgram.comp
    (variableIndex.fanout coefficient)

/-- The occurrence term program computes the term of a port and factor. -/
@[simp] theorem rawAffineProductOccurrenceTermProgram_run
    (factorCount : ℕ) (code : RawCode) (vertex port factor
      coefficient : ℕ) :
    (rawAffineProductOccurrenceTermProgram factorCount).run
      ((code, vertex), (port, (factor, coefficient))) =
      (officialPortWireIndex? code vertex port).map
        (fun edge =>
          (edge * factorCount + factor, coefficient)) := by
  simp [rawAffineProductOccurrenceTermProgram]
  cases h : officialPortWireIndex? code vertex port <;>
    simp [affineProductVariableIndexProgram_run]

/-- Resolve all physically supplied expanded terms in their exact
order. A fixed palette later compiles its certified term list into a
constant input to this writer. -/
noncomputable def rawAffineProductOccurrenceRowProgram
    (factorCount : ℕ) :
    Program (RawCode × (ℕ × List (ℕ × (ℕ × ℕ))))
      (List (Option (ℕ × ℕ))) Input_finiteNetworkAffineProductOccurrenceRowProgram MaybePairs := by
  let code : Program _ RawCode Input_finiteNetworkAffineProductOccurrenceRowProgram rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding (prodBitEncoding N_finiteNetworkAffineProductOccurrenceRowProgram Triples_finiteNetworkAffineProductOccurrenceRowProgram)
  let tail : Program _ (ℕ × List (ℕ × (ℕ × ℕ))) Input_finiteNetworkAffineProductOccurrenceRowProgram
      (prodBitEncoding N_finiteNetworkAffineProductOccurrenceRowProgram Triples_finiteNetworkAffineProductOccurrenceRowProgram) :=
    projectSecond rawCodeBitEncoding (prodBitEncoding N_finiteNetworkAffineProductOccurrenceRowProgram Triples_finiteNetworkAffineProductOccurrenceRowProgram)
  let vertex : Program _ ℕ Input_finiteNetworkAffineProductOccurrenceRowProgram N_finiteNetworkAffineProductOccurrenceRowProgram :=
    (projectFirst N_finiteNetworkAffineProductOccurrenceRowProgram Triples_finiteNetworkAffineProductOccurrenceRowProgram).comp tail
  let terms : Program _ (List (ℕ × (ℕ × ℕ))) Input_finiteNetworkAffineProductOccurrenceRowProgram Triples_finiteNetworkAffineProductOccurrenceRowProgram :=
    (projectSecond N_finiteNetworkAffineProductOccurrenceRowProgram Triples_finiteNetworkAffineProductOccurrenceRowProgram).comp tail
  let retained : Program _ (RawCode × ℕ) Input_finiteNetworkAffineProductOccurrenceRowProgram RawVertex :=
    code.fanout vertex
  exact (retainedWordRow
    (rawAffineProductOccurrenceTermProgram factorCount)).comp
      (retained.fanout terms)

/-- The occurrence row program computes the terms of an occurrence row. -/
@[simp] theorem rawAffineProductOccurrenceRowProgram_run
    (factorCount : ℕ) (code : RawCode) (vertex : ℕ)
    (terms : List (ℕ × (ℕ × ℕ))) :
    (rawAffineProductOccurrenceRowProgram factorCount).run
      (code, (vertex, terms)) =
    terms.map fun term =>
      (officialPortWireIndex? code vertex term.1).map
        (fun edge =>
          (edge * factorCount + term.2.1, term.2.2)) := by
  simp [rawAffineProductOccurrenceRowProgram,
    retainedWordRow_run]

/-- Expand one fixed homomorphism-indexed equation term across the
fixed cyclic factors. The payloads are fixed certificate data, not
input-dependent arithmetic choices. -/
def FixedAffineProductRowCertificate.expandedTerms
    {G : Type*} [AddCommGroup G] {arity : ℕ}
    {C : FixedAffineProductPresentation G}
    {row : FixedAffineCyclicEquation G arity}
    (R : FixedAffineProductRowCertificate C row) :
    List (ℕ × (ℕ × ℕ)) :=
  row.terms.attach.flatMap fun term =>
    List.ofFn fun factor : Fin C.factorCount =>
      (term.val.1,
        (factor.val,
          R.coefficient
            ⟨term.val.2, row.homBound term.val term.property⟩
            factor))

/-- Compile a fixed equation certificate into a standard machine for
one numbered occurrence. Its input is the complete raw source plus
the occurrence number; the expanded template is a program constant.
The right-hand side is the embedded canonical target residue. -/
noncomputable def fixedAffineProductOccurrenceRowProgram
    {G : Type*} [AddCommGroup G] {arity : ℕ}
    (C : FixedAffineProductPresentation G)
    (row : FixedAffineCyclicEquation G arity)
    (R : FixedAffineProductRowCertificate C row) :
    Program (RawCode × ℕ)
      (List (Option (ℕ × ℕ)) × ℕ)
      RawVertex RowOutput := by
  let code : Program _ RawCode RawVertex rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding N_finiteNetworkAffineProductOccurrenceRowProgram
  let vertex : Program _ ℕ RawVertex N_finiteNetworkAffineProductOccurrenceRowProgram :=
    projectSecond rawCodeBitEncoding N_finiteNetworkAffineProductOccurrenceRowProgram
  let template : Program _ (List (ℕ × (ℕ × ℕ)))
      RawVertex Triples_finiteNetworkAffineProductOccurrenceRowProgram :=
    constant RawVertex Triples_finiteNetworkAffineProductOccurrenceRowProgram R.expandedTerms
  let printed : Program _ (List (Option (ℕ × ℕ)))
      RawVertex MaybePairs :=
    (rawAffineProductOccurrenceRowProgram C.factorCount).comp
      (code.fanout (vertex.fanout template))
  let target : Program _ ℕ RawVertex N_finiteNetworkAffineProductOccurrenceRowProgram :=
    constant RawVertex N_finiteNetworkAffineProductOccurrenceRowProgram
      ((R.targetScale * row.target.val) % C.commonModulus)
  exact printed.fanout target

/-- The occurrence row program computes the product-coordinate equation row at an affine
    occurrence. -/
@[simp] theorem fixedAffineProductOccurrenceRowProgram_run
    {G : Type*} [AddCommGroup G] {arity : ℕ}
    (C : FixedAffineProductPresentation G)
    (row : FixedAffineCyclicEquation G arity)
    (R : FixedAffineProductRowCertificate C row)
    (code : RawCode) (vertex : ℕ) :
    (fixedAffineProductOccurrenceRowProgram C row R).run
      (code, vertex) =
      ((R.expandedTerms.map fun term =>
        (officialPortWireIndex? code vertex term.1).map
          (fun edge =>
            (C.variableIndex edge term.2.1, term.2.2))),
        (R.targetScale * row.target.val) % C.commonModulus) := by
  simp [fixedAffineProductOccurrenceRowProgram,
    FixedAffineProductPresentation.variableIndex]

end SymPlGH.Bridge
