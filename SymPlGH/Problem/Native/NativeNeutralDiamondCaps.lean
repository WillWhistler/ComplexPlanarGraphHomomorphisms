module

public import SymPlGH.Problem.Native.NativeNeutralDiagonalClosure

/-!
# Positive caps of a physical opposite-shore diamond

Each cap closes two diamonds in series at a column-colour root.
The legal native graph reads the squared diagonal in the fixed field.
Uniformity of positive native unaries then supplies the diagonal
identity for the parity obstruction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeNeutralReturn

open scoped Classical Matrix BigOperators

variable {q r : ℕ} {P : Presentation r q} {R : ResiduePalette P}

/-- The physical opposite diamond has a neutral column boundary and
uses exactly the palette of the row chord. -/
def oppositeDiamond (g : NativeNeutralReturn P R true)
    (period : ℕ) (period_pos : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period) :
    NativeNeutralReturn P R false := by
  letI := g.privateFinite
  letI := g.edgeFinite
  have residues := g.typed.oppositeDiamond_residue period period_pos R g.left g.right
    leftPeriod rightPeriod g.neutral g.legal
  exact {
    Private := Bool ⊕ g.Private
    Edges := OppositeDiamondEdges period g.Edges
    privateFinite := inferInstance
    edgeFinite := inferInstance
    graph := expandedOppositeDiamond period g.graph
    typed := g.typed.oppositeDiamond period
    planar := expandedOppositeDiamond_planarEdgeGadget period g.graph g.planar
    left := Sum.elim (fun _ => []) g.left
    right := Sum.elim (fun _ => []) g.right
    neutral := residues.1
    legal := residues.2
  }

/-- The native diamond represents the real opposite diamond when the
base block realizes a Hadamard matrix of the given torsion period. -/
theorem oppositeDiamond_table_represents
    {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (g : NativeNeutralReturn P R true)
    (period : ℕ) (period_pos : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (S : Matrix (Fin q) (Fin q) ℝ) (positive : S.PosSemidef)
    (cross : ∀ j a, P.field.complexEmbedding (P.block a j) = H a j)
    (chord : ∀ a b, P.field.complexEmbedding (g.table a b) = (S a b : ℂ))
    (torsion : ∀ a j, H a j ^ period = 1) (i j : Fin q) :
    P.field.complexEmbedding ((g.oppositeDiamond period period_pos leftPeriod rightPeriod).table i j) =
      (realOppositeDiamond H S i j : ℂ) := by
  let _ : Fintype g.Private := g.privateFinite
  let _ : Fintype g.Edges := g.edgeFinite
  change P.field.complexEmbedding ((g.typed.oppositeDiamond period).privateMarkedPhysicalSum
    P.columnBlock (ShoreTyped.privateMarkWeight P (Sum.elim (fun _ : Bool => []) g.left)
      (Sum.elim (fun _ : Bool => []) g.right)) (.inl i) (.inl j)) = _
  exact
    (congrArg P.field.complexEmbedding
      ((g.typed.oppositeDiamond period).sameShoreSignature_eq_physical P
        (Sum.elim (fun _ : Bool => []) g.left) (Sum.elim (fun _ : Bool => []) g.right) i j).symm).trans
      (g.typed.oppositeDiamond_compiled_represents P g.left g.right period period_pos
        H hadamard S positive cross chord torsion i j)

end SymPlGH.TwoSorted.NativeNeutralReturn

namespace SymPlGH.GHStatement

open SymPlGH.TwoSorted
open PlanarHom.Complexity (numberFieldEncoding)
open SymPlGH.Reduction.Exact (StructuredFiniteQuery)
open scoped BigOperators Matrix

end SymPlGH.GHStatement
