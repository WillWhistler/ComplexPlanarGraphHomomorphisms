module

public import SymPlGH.Paper.Section17EntriesAvg
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQParts

/-!
# Face entries read at the diagram of Lemma 17.22

`DiagramPin T R E`: the face entries `E` are read at the physical record field `R` of the tags `T`: the record field
of `E` is that of `R`, with its embedding of the coefficients; the factor of `E` is `c(G)` of the physical tables; and
the tagged closed diagram of every input `G` is the compiled diagram `compiledExprOf (physRoles T R) … (physCode G)` of
Lemma 17.22 and Theorem 17.23. The expression of the face entries is one of the two labelled forms of that diagram:
its compiled reference expression (`DiagramPinRef`) or the decorated form of its compiled references (`DiagramPinQ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Ordinary SymPlGH.Geometry

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

/-- **Face entries read at the diagram of Lemma 17.22**: the record field of `E` is that of `R`, its embedding of the
coefficients is `R.ι`, its factor is `c(G) = physScalar T R G`, and its tagged closed diagram of every input `G` is the
compiled diagram of `G` (`compiledExprOf (physRoles T R) … (physCode G)`). -/
def DiagramPin (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (E : FaceEntries P) : Prop :=
  E.eval.L = R.L ∧ HEq E.eval.ι R.ι ∧ HEq E.eval.scalar (physScalar T R) ∧
    ∀ G : NonemptyConnectedPublicGraphInput,
      HEq (E.eval.expr G) (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G))

/-- **The expression of the face entries is the compiled reference expression of the diagram** (Lemma 17.24 at the
cut on matrix summands). -/
def DiagramPinRef (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (E : FaceEntries P) : Prop :=
  ∀ G : NonemptyConnectedPublicGraphInput,
    HEq (E.pexpr G) (pexprAvg (physRoles T R) Lf.toPeriodicLift.period_pos physCollect physCode G)

/-- **The expression of the face entries is the decorated form of the compiled references of the diagram** (Lemma
17.24 at the cut on Clifford summands). -/
def DiagramPinQ [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (E : FaceEntries P) : Prop :=
  ∀ G : NonemptyConnectedPublicGraphInput, HEq (E.pexpr G) (physQExpr T R G)

end SymPlGH.Paper.Section17
