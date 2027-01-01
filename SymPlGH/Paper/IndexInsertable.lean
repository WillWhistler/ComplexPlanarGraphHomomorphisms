module

public import SymPlGH.Hardness.Ordinary.ClassLevelAccess
public import SymPlGH.Paper.Section31SeveralArgumentsIdentity

/-!
# Insertable matrices on indices (Sections 18 and 31)

A finite list of matrices on the colours is *insertable* (Section 18) when the value of every
graph over the list can be computed in polynomial time with an oracle for the problem of the host:
a graph over the list is a plane graph some of whose edges are designated, each designated edge
carrying a member of the list and a direction, the other edges carrying the edge of the host.
As the edge of the host is symmetric, an edge that is not designated is a designated edge that
carries the edge of the host, in either direction; so the list is insertable exactly when the
list with the edge of the host put in front has access to the host for all its plane graphs
(`BinaryPaletteAccessOn (AllPlane _)`).

Matrices on the indices of a choice are insertable (Section 31) when the list of their pullbacks
to the colours is: `IndexListInsertable L Xs`. The pullbacks have values in a number field
`F` that contains the field of the host (`lift`, compatible with the complex embeddings).

* `ColourListInsertable`: a list of binaries on the colours is insertable;
* `IndexListInsertable`: the list `Xs` of matrices on indices is insertable.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.IndexInsertable

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Hardness.Ordinary
open SymPlGH.Paper.SeveralArguments

variable {q : ℕ} {P : Presentation q}

/-- **A list of binaries on the colours is insertable**: with the edge of `P` put in front (for
the edges that are not designated), the plane graphs over the list are evaluated by one costed
finite query of the problem of `P`. -/
def ColourListInsertable (P : Presentation q) (F : ExactFieldPresentation)
    (lift : P.field.K →ₐ[ℚ] F.K) {k : ℕ} (Ms : Fin k → Matrix (Fin q) (Fin q) F.K) : Prop :=
  BinaryPaletteAccessOn (AllPlane (k + 1)) P F
    (Fin.cons (fun x y => lift (P.interaction.table x y)) Ms)

/-- **Insertable matrices on indices**: the list of the pullbacks `X_i(a_x, a_y)` of the
matrices `X_i` on the indices of the choice `L` is an insertable list of binaries on the colours,
for some number field containing the field of `P`. -/
def IndexListInsertable (L : OrdLift P) {k : ℕ}
    (Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ) : Prop :=
  ∃ (F : ExactFieldPresentation) (lift : P.field.K →ₐ[ℚ] F.K)
    (Ms : Fin k → Matrix (Fin q) (Fin q) F.K),
    (∀ z, F.complexEmbedding (lift z) = P.field.complexEmbedding z) ∧
    (∀ i x y, F.complexEmbedding (Ms i x y) = Xs i (L.rowClass x) (L.rowClass y)) ∧
    ColourListInsertable P F lift Ms

end SymPlGH.Paper.IndexInsertable
