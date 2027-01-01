module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCSP
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationFiniteQuery
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationStructured
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalReduction
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Arbitrary-domain fixed-matrix graph codes through actual CSP routing

The public graph-matrix word is already a checked one-relation binary
CSP word. Its conversion has identical bytes and value, even when a
loop yields a repeated two-variable scope. A supplied physical
fixed-CSP routing resource then gives a standard costed reduction to
the official planar Holant target. The resource requires an actual
matrix seed and actual routing gadgets; it is not inferred from a
numerical matrix or a span of gadgets.

This bridge covers one base-domain matrix relation. A matrix indexed
by a multiwire cable needs a separate fixed-width graph-to-CSP
expansion and an actual cable-mark seed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Reduction.Exact
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- The graph's binary relation is the same checked raw CSP record,
including repeated scopes for self-loop occurrences. -/
def graphAsCheckedMatrixCSP
    {K : Type} (M : Fin d → Fin d → K) (code : Code) :
    CheckedRawCSP (matrixLanguage M) :=
  ⟨code.val, by simpa only [matrixLanguage_family] using code.prop⟩

/-- The partition function of the checked matrix CSP of a graph code is the value of the code under
    `M`. -/
theorem checkedMatrixCSPPartition_graphAs
    {K : Type} [CommSemiring K]
    (M : Fin d → Fin d → K) (code : Code) :
    checkedRawCSPPartition (matrixLanguage M)
      (graphAsCheckedMatrixCSP M code) = value M code :=
  rfl

/-- A graph code as a checked matrix CSP keeps its underlying code. -/
@[simp] theorem graphAsCheckedMatrixCSP_val
    {K : Type} (M : Fin d → Fin d → K) (code : Code) :
    (graphAsCheckedMatrixCSP M code).val = code.val :=
  rfl

/-- Standard TM2 identity-word program between the checked views. -/
noncomputable def graphToCheckedMatrixCSPProgram
    {K : Type} (M : Fin d → Fin d → K) :
    Program Code (CheckedRawCSP (matrixLanguage M))
      bitEncoding (checkedRawCSPBitEncoding (matrixLanguage M)) := by
  let target := checkedRawCSPBitEncoding (matrixLanguage M)
  have hpoly : PolytimeComputable bitEncoding target
      (graphAsCheckedMatrixCSP M) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (raw := identity_polytime bitEncoding)
    · intro code; rfl
    · intro code; rfl
  exact Program.ofPolytime bitEncoding target
    (graphAsCheckedMatrixCSP M) hpoly

/-- The conversion program computes the checked matrix CSP of a graph code. -/
@[simp] theorem graphToCheckedMatrixCSPProgram_run
    {K : Type} (M : Fin d → Fin d → K) (code : Code) :
    (graphToCheckedMatrixCSPProgram M).run code =
      graphAsCheckedMatrixCSP M code := rfl

/-- The identity-word compiler is an exact costed parsimonious
reduction from public matrix graphs to checked binary CSP. -/
noncomputable def graphMatrixToCheckedCSPParsimonious
    (P : Presentation d) (M : Fin d → Fin d → P.K) :
    ProgramParsimonious bitEncoding
      (checkedRawCSPBitEncoding (matrixLanguage M))
      (value M)
      (checkedRawCSPPartition (matrixLanguage M)) where
  transformProgram := graphToCheckedMatrixCSPProgram M
  correct := checkedMatrixCSPPartition_graphAs M

/-- A fixed actual binary seed plus physical routing gives a costed
finite-query reduction on every checked graph code. Loops are legal:
their binary scopes repeat one variable. -/
noncomputable def FixedActualCSPRoutingResources.graphMatrixStructuredFiniteQuery
    (P : Presentation d) (M : Fin d → Fin d → P.K)
    (R : FixedActualCSPRoutingResources P.palette
      (matrixLanguage M))
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    StructuredFiniteQuery bitEncoding (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (value M) (planarHolantTarget P) := by
  let initial :=
    (ProgramRecovery.ofParsimonious
      (valueBitEncoding P)
      (graphMatrixToCheckedCSPParsimonious P M)).toStructuredFiniteQuery
        (0 : P.K)
  let physical :=
    R.publicRepeatedTotalStructuredFiniteQuery P signatureEncoding
  exact physical.comp initial

end SymPlGH.Bridge
