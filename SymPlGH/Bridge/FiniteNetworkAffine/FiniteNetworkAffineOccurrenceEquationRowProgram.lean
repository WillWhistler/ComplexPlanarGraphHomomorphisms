module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialNonAffineWireEquationsProgram

/-!
# Source-paid affine occurrence equation row

One equation template is a list of ordered physical-port numbers and
natural coefficients. The writer resolves every port through the
official closed-shape table and prints optional wire-coefficient terms.
An invalid occurrence or port yields `none` in its position. The
coefficient and the term order are preserved, including repeated ports
and repeated edges.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkAffineOccurrenceEquationRowProgram := natBitEncoding
abbrev FiniteNetworkAffineOccurrenceEquationRowProgram.NN := prodBitEncoding N_finiteNetworkAffineOccurrenceEquationRowProgram N_finiteNetworkAffineOccurrenceEquationRowProgram
open FiniteNetworkAffineOccurrenceEquationRowProgram
abbrev FiniteNetworkAffineOccurrenceEquationRowProgram.Terms := listBitEncoding NN
abbrev FiniteNetworkAffineOccurrenceEquationRowProgram.Pin := prodBitEncoding N_finiteNetworkAffineOccurrenceEquationRowProgram NN
abbrev FiniteNetworkAffineOccurrenceEquationRowProgram.MaybeTerm := optionBitEncoding NN
abbrev MaybeTerms := listBitEncoding MaybeTerm
abbrev FiniteNetworkAffineOccurrenceEquationRowProgram.RawVertex := prodBitEncoding rawCodeBitEncoding N_finiteNetworkAffineOccurrenceEquationRowProgram
abbrev RawVertexTerm := prodBitEncoding RawVertex NN
abbrev Input_finiteNetworkAffineOccurrenceEquationRowProgram := prodBitEncoding rawCodeBitEncoding
  (prodBitEncoding N_finiteNetworkAffineOccurrenceEquationRowProgram Terms)

/-- Resolve one `(port, coefficient)` term at a retained occurrence.
The physical pin writer treats the coefficient as inert
numeric payload while it checks the port and computes the edge index. -/
noncomputable def rawAffineOccurrenceTermProgram :
    Program ((RawCode × ℕ) × (ℕ × ℕ))
      (Option (ℕ × ℕ)) RawVertexTerm MaybeTerm := by
  let retained : Program _ (RawCode × ℕ)
      RawVertexTerm RawVertex :=
    projectFirst RawVertex NN
  let code : Program _ RawCode RawVertexTerm rawCodeBitEncoding :=
    (projectFirst rawCodeBitEncoding N_finiteNetworkAffineOccurrenceEquationRowProgram).comp retained
  let vertex : Program _ ℕ RawVertexTerm N_finiteNetworkAffineOccurrenceEquationRowProgram :=
    (projectSecond rawCodeBitEncoding N_finiteNetworkAffineOccurrenceEquationRowProgram).comp retained
  let term : Program _ (ℕ × ℕ) RawVertexTerm NN :=
    projectSecond RawVertex NN
  let pin : Program _ (ℕ × (ℕ × ℕ)) RawVertexTerm Pin :=
    vertex.fanout term
  exact rawPortPinWireEquationProgram.comp (code.fanout pin)

/-- The occurrence term program sends the term `(port, c)` at `vertex` to `(edge, c)`, where `edge`
    is the wire index of the port, if it exists. -/
@[simp] theorem rawAffineOccurrenceTermProgram_run
    (code : RawCode) (vertex : ℕ)
    (term : ℕ × ℕ) :
    rawAffineOccurrenceTermProgram.run ((code, vertex), term) =
      (officialPortWireIndex? code vertex term.1).map
        (fun edge => (edge, term.2)) := by
  simp [rawAffineOccurrenceTermProgram]

/-- Print all indexed terms of one physical affine equation row. The
complete raw code and supplied row pay for every port lookup and every
output bit. -/
noncomputable def rawAffineOccurrenceEquationRowProgram :
    Program (RawCode × (ℕ × List (ℕ × ℕ)))
      (List (Option (ℕ × ℕ))) Input_finiteNetworkAffineOccurrenceEquationRowProgram MaybeTerms := by
  let code : Program _ RawCode Input_finiteNetworkAffineOccurrenceEquationRowProgram rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding (prodBitEncoding N_finiteNetworkAffineOccurrenceEquationRowProgram Terms)
  let tail : Program _ (ℕ × List (ℕ × ℕ)) Input_finiteNetworkAffineOccurrenceEquationRowProgram
      (prodBitEncoding N_finiteNetworkAffineOccurrenceEquationRowProgram Terms) :=
    projectSecond rawCodeBitEncoding (prodBitEncoding N_finiteNetworkAffineOccurrenceEquationRowProgram Terms)
  let vertex : Program _ ℕ Input_finiteNetworkAffineOccurrenceEquationRowProgram N_finiteNetworkAffineOccurrenceEquationRowProgram :=
    (projectFirst N_finiteNetworkAffineOccurrenceEquationRowProgram Terms).comp tail
  let terms : Program _ (List (ℕ × ℕ)) Input_finiteNetworkAffineOccurrenceEquationRowProgram Terms :=
    (projectSecond N_finiteNetworkAffineOccurrenceEquationRowProgram Terms).comp tail
  let retained : Program _ (RawCode × ℕ) Input_finiteNetworkAffineOccurrenceEquationRowProgram RawVertex :=
    code.fanout vertex
  exact (retainedWordRow rawAffineOccurrenceTermProgram).comp
    (retained.fanout terms)

/-- The occurrence equation row program writes the affine equation row of a vertex. -/
@[simp] theorem rawAffineOccurrenceEquationRowProgram_run
    (code : RawCode) (vertex : ℕ)
    (terms : List (ℕ × ℕ)) :
    rawAffineOccurrenceEquationRowProgram.run
        (code, (vertex, terms)) =
      terms.map fun term =>
        (officialPortWireIndex? code vertex term.1).map
          (fun edge => (edge, term.2)) := by
  simp [rawAffineOccurrenceEquationRowProgram]

end SymPlGH.Bridge
