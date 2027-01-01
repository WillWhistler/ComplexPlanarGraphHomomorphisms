module

public import SymPlGH.Problem.PhysicalOppositeDiamond
public import SymPlGH.Problem.Actual.ActualBinaryLabelInsertion

/-!
# The four-cycle with a chord and four sides (Section 32)

The network of the proof of Lemma 32.7: a cycle through `i`, `c`, `j`, `d` whose four sides
carry four tables and whose chord between `c` and `d` carries a fifth. Its value is
`∑_{c,d} S(c,d) M₀(c,i) M₁(d,i) M₂(c,j) M₃(d,j)` (`wheatstone_value`), and if the five tables
are planar binary graph values, so is the network (`PlanarBinaryGraphValue.wheatstone`).
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.NestedPrinted

open PlanarHom PlanarHom.TwoTerminal SymPlGH.TwoSorted SymPlGH
open scoped BigOperators Matrix Classical

variable {C K : Type} [Fintype C] [Field K]

/-- The four-cycle with a chord: the opposite diamond with one edge on each side. -/
abbrev wheatstoneGraph : TwoTerminal (Bool ⊕ Empty) (OppositeDiamondEdges 2 PUnit) :=
  expandedOppositeDiamond 2 TwoTerminal.singleEdge

/-- The labels: side `k` carries `Ms k`, the chord carries `S`. -/
def wheatstoneLabels (Ms : Fin 4 → Matrix C C K) (S : Matrix C C K) :
    OppositeDiamondEdges 2 PUnit → Matrix C C K :=
  Sum.elim (fun e => Ms e.1) (fun _ => S)

/-- **The value of the four-cycle with a chord.** -/
theorem wheatstone_value (Ms : Fin 4 → Matrix C C K) (S : Matrix C C K) (i j : C) :
    coloredSignature wheatstoneGraph (wheatstoneLabels Ms S) (fun _ => 1) i j =
      ∑ c, ∑ d, S c d * (Ms 0 c i * Ms 1 d i * Ms 2 c j * Ms 3 d j) := by
  unfold coloredSignature
  rw [sum_colorings_sum, sum_colorings_bool]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_eq_single (fun e : Empty => e.elim) (fun σ h => absurd (funext fun e => e.elim) h)]
  simp only [Finset.prod_const_one, one_mul, Fintype.prod_sum_type, Fintype.prod_sigma]
  simp [wheatstoneLabels, expandedOppositeDiamond, TwoTerminal.singleEdge, oppositeDiamondChordVertex,
    extend, Fin.prod_univ_succ, oppositeDiamondCopies]
  ring

/-- **The four-cycle with a chord of planar binary graph values** is a planar binary graph value. -/
theorem PlanarBinaryGraphValue.wheatstone {tables : Set (Matrix C C K)} (Ms : Fin 4 → Matrix C C K)
    (S : Matrix C C K) (hMs : ∀ k, PlanarBinaryGraphValue tables (Ms k))
    (hS : PlanarBinaryGraphValue tables S) :
    PlanarBinaryGraphValue tables
      (Matrix.of fun i j => ∑ c, ∑ d, S c d * (Ms 0 c i * Ms 1 d i * Ms 2 c j * Ms 3 d j)) := by
  refine PlanarBinaryGraphValue.of_actualLabels (augmented := insert S (Set.range Ms)) ?_ ?_
  · rintro M (rfl | ⟨k, rfl⟩)
    · exact hS
    · exact hMs k
  · refine ⟨Bool ⊕ Empty, OppositeDiamondEdges 2 PUnit, inferInstance, inferInstance, wheatstoneGraph,
      expandedOppositeDiamond_planarEdgeGadget 2 TwoTerminal.singleEdge
        StripDrawing.singleEdge.planarEdgeGadget, wheatstoneLabels Ms S, ?_, 1, ?_⟩
    · rintro (e | e)
      · exact Set.mem_insert_of_mem _ ⟨e.1, rfl⟩
      · exact Set.mem_insert _ _
    · ext i j
      rw [Units.val_one, one_smul, wheatstone_value, Matrix.of_apply]

end SymPlGH.Paper.NestedPrinted
