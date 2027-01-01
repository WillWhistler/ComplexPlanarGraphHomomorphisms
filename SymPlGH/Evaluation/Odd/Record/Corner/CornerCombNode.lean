module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerCombJoin
public import SymPlGH.Evaluation.Odd.Record.JoinFoldX

@[expose] public section

attribute [local simp] Function.swap

/-!
# The compressed corner algebras along a comb: the values of a join

Lemma 15.24 (the join of the corner families; the action of the
compressed corner algebras through the restricted passage).

`CombExt.combX` is the extension of the fold (`JoinProg.FoldExt`) by the compressed corner algebras along a comb: its
record, the schemes of the extra keys (`schP`) and the post-join step (`postP`).

`combNode_eval`: **at a join `A b` of a comb, read at the members of a family**, when the children carry the tables of
their corner families in the layouts `nodeList` and `letterOps` with their records, the static keys of the node are
split by their schemes and satisfy the test and Gram conditions, the candidates split into the products of the left
child and the actions of the letter, the passage keys of the node split by the receiver split and preserve its corner,
then the value of the join with the extension is the value of the corner family of the node in the layout `nodeList`,
with the products of the flagged keys and the passage keys as derived keys, and the record of the node.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

namespace CombExt

/-- **The extension of the fold by the compressed corner algebras along a comb** (Section 15): the record of a node,
the schemes of the extra keys and the post-join step. -/
def combX {dP : ℕ} (P : Presentation dP) (conj : P.K →+* P.K) (c d p : ℕ) : FoldExt P where
  E := CombE P.K
  bits := combEBits P
  dflt := ((0, 0, 0), ([], []))
  schP := schP P c d p
  testsProgram := constant _ _ []
  postP := postP P conj c d p

/-- The scheme program of a join. -/
theorem combX_schP_run {dP : ℕ} (P : Presentation dP) (conj : P.K →+* P.K) (c d p : ℕ) (e₁ e₂ : CombE P.K) :
    (combX P conj c d p).schP.run (e₁, e₂) =
      combSchemes c d p e₁.1.1 e₁.1.2.1 e₁.2.1.length e₂.1.1 e₂.1.2.1 e₂.2.1.length e₂.1.2.2 :=
  schP_run P c d p e₁ e₂

/-- The tests program of a join returns no tests. -/
theorem combX_testsP_run {dP : ℕ} (P : Presentation dP) (conj : P.K →+* P.K) (c d p : ℕ) (e₁ e₂ : CombE P.K) :
    (combX P conj c d p).testsProgram.run (e₁, e₂) = [] :=
  constant_run _ _ _ _

/-- The post program of a join. -/
theorem combX_postP_run {dP : ℕ} (P : Presentation dP) (conj : P.K →+* P.K) (c d p : ℕ) (e₁ e₂ : CombE P.K) (s₀ : ℕ)
    (T : Tab P.K) : (combX P conj c d p).postP.run (((e₁, e₂), s₀), T) = combPost P conj c d p e₁ e₂ s₀ T :=
  postP_run P conj c d p e₁ e₂ s₀ T

end CombExt

namespace VerificationData
open VerShared (chainOn classAverageOp clsL clsR opCoords permOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

local notation "c₀" => Fintype.card R.Reg

end VerificationData

end SymPlGH.Evaluation.Odd.Record
