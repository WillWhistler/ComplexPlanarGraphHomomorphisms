module

public import SymPlGH.Paper.Section17RowTestsMatrix
public import SymPlGH.Paper.Section17RowTestsClifford

/-!
# The row tests of face entries (Lemma 17.24)

The tables of the tests of the diagram of an input at each of its rows lie in the scaled family of the face entries
(`RowTests`): on matrix summands the support witness is the class union of the last step after the cap rule and its
tests are the summed norms, the comparison kernels, the last comparison kernel and the sum of the entries
(`MatrixRowTests`); on Clifford summands it is the cap rule of the printed steps and its tests are those of the links of
the prefix witness (`CliffordRowTests`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] FaceEntries.dNeZero

/-- **The row tests of face entries on Clifford summands**: the data of the cap rule of a record of type Q in the family
of the face entries, whose witness is the support witness of the face entries, on the compiled expressions of the
inputs and their records. -/
def CliffordRowTests {q : ℕ} {P : Presentation q} (E : FaceEntries P) : Prop :=
  ∃ X : CliffordRowTestsAt E.eval.L E.eval.d E.eval.family E.eval.finite,
    HEq E.eval.witness X.witness ∧ (∀ G, HEq (E.eval.expr G) (compiledExprOf X.ρ X.hN X.collect (X.code G))) ∧
    ∀ G, HEq (X.record G) (E.eval.tables.tupleRecord (d := E.eval.d) (E.eval.expr G))

/-- **The row tests of face entries** (Lemma 17.24): on matrix summands or on Clifford summands, the support witness is
the cap rule of tests whose tables lie in the scaled family. -/
def RowTests {q : ℕ} {P : Presentation q} (E : FaceEntries P) : Prop :=
  Nonempty (MatrixRowTests E) ∨ CliffordRowTests E

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
