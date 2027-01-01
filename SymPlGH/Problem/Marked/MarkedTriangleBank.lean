module

public import SymPlGH.Problem.Marked.MarkedSubstitutionResidue
public import SymPlGH.Problem.Marked.MarkedBodyResidueQuery
public import SymPlGH.Problem.Marked.MarkedChordInterpolation
public import SymPlGH.Problem.Flat.FlatGramUnitLevel
public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import SymPlGH.Reduction.StructuredFiniteQueryChangeSemantics
public import PlanarHom.TypedGadgetAppend

/-!
# Uniform payment for a marked triangle's neutral row chord

The bank contains the original cross edge and one fixed actual row
chord. The source grade check applies to the cross incidence list
with the two companion words present. The same bank pays every
parallel sample used by fine-equality interpolation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution
open PlanarHom.TypedBipartiteContext (crossPolicy)
open PlanarHom.TypedGadgetAppend (identityTemplate identityTemplate_typed identityTemplate_signature)
open PlanarHom.FixedRealRootRestrictions.Bipartite (domains)
open SymPlGH.Reduction.Exact
open scoped Classical Matrix

set_option backward.isDefEq.respectTransparency false

variable {l r : ℕ} {P : Presentation l r}

private abbrev fields (P : Presentation l r) := P.leftFields.length + P.rightFields.length

abbrev originalEdge : Template := identityTemplate (0 : Fin 1)

/-- Label zero retains the original cross edge. Label one is the
actual row-row chord. -/
def MarkedTrianglePolicy (label : Fin 2) (a b : Fin 2) : Prop :=
  if label.val = 0 then a ≠ b else a = 0 ∧ b = 0

private abbrev valueBits (P : Presentation l r) :=
  (numberFieldEncoding P.field.planarHomBasis).toFinEncoding

abbrev MarkedTriangleBank.D (_P : Presentation l r) :=
  domains (colourSide : Fin (l+r) → Bool)
open MarkedTriangleBank

abbrev triangleFields (P : Presentation l r) :=
  extendedUnaries P.fieldUnary (D P)

/-- The exact interaction at either label is the corresponding
literal bank template's signature. -/
def markedTriangleTables (P : Presentation l r) (chord : Template) :
    Fin 2 → Matrix (Fin (l+r)) (Fin (l+r)) P.field.K :=
  interactions [originalEdge,chord] (fun _ : Fin 1 => Matrix.of (symmetricBlock P.block)) (triangleFields P)

/-- The cross table of the triangle bank is the symmetric block. -/
@[simp] theorem markedTriangleTables_cross (P : Presentation l r) (chord : Template) :
    markedTriangleTables P chord 0 = Matrix.of (symmetricBlock P.block) := by
  unfold markedTriangleTables interactions
  exact identityTemplate_signature _ _ _

/-- The marked triangle table of a chord template at index 1 is the template interaction of the
    chord with the symmetric block as its single binary matrix and the triangle fields as ternary
    tables. -/
@[simp] theorem markedTriangleTables_chord (P : Presentation l r) (chord : Template) :
    markedTriangleTables P chord 1 =
      templateInteraction chord (fun _ : Fin 1 => Matrix.of (symmetricBlock P.block)) (triangleFields P) :=
  rfl

private structure TriangleBankResources (P : Presentation l r) (R : ResiduePalette P)
    (chord : Template) : Prop where
  ht : ∀ t ∈ [originalEdge,chord], t.code.Valid 1 (fields P+2)
  hb : ∀ t ∈ [originalEdge,chord], t.boundary = 2
  hp : ∀ t (mem : t ∈ [originalEdge,chord]),
    PlanarHom.TwoTerminal.PlanarEdgeGadget (t.edgeGadget (hb t mem) (ht t mem))
  hprivate : ∀ t ∈ [originalEdge,chord], ∀ row ∈ t.unaries, t.boundary ≤ row.1
  family : ∀ label x y, MarkedTrianglePolicy label x y →
    ∃ τ, ResidueMarkedTemplate R (!(decide (label.val = 1))) ([originalEdge,chord].get label) τ ∧
      τ 0 = x ∧ τ 1 = y

end SymPlGH.TwoSorted
