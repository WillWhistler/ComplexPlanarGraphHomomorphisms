module

public import SymPlGH.Problem.ChargedTriangleGraph
public import SymPlGH.Problem.TwoSorted.TwoSortedUnaryWedge
public import PlanarHom.PlaneDrawingSelectiveReverse

/-!
# Number an actual neutral marked root

Orient each edge from the row shore to the column shore and number
its occurrence. The two vertex classes are numbered separately.
The root stays unmarked and all private words keep their grades.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeNeutralUnary

open PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag_finSumFinEquiv boundaryVertexDegree)
open SymPlGH (OrderedPortDrawing)
open scoped BigOperators Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
variable (g : NativeNeutralUnary P R side)

private def flip (e : g.Edges) : Bool := !(g.side (g.graph.src e))

private def occurrence : ShoreOccurrenceGraph (PUnit ⊕ g.Private) g.Edges where
  graph := g.graph.reverseWhere g.flip
  side := fun v => !(g.side v)
  sourceLeft e := by
    have cross := g.edge_alternating e
    cases src : g.side (g.graph.src e) <;> cases dst : g.side (g.graph.dst e) <;>
      simp_all [flip, MultiGraph.reverseWhere]
  targetRight e := by
    have cross := g.edge_alternating e
    cases src : g.side (g.graph.src e) <;> cases dst : g.side (g.graph.dst e) <;>
      simp_all [flip, MultiGraph.reverseWhere]

private def ports : Fin 1 ↪ PUnit ⊕ g.Private :=
  ⟨fun _ => .inl PUnit.unit, fun _ _ _ => Subsingleton.elim _ _⟩

private def leftRows : PUnit ⊕ g.Private → List (Fin P.leftFields.length) :=
  Sum.elim (fun _ => []) g.left

private def rightRows : PUnit ⊕ g.Private → List (Fin P.rightFields.length) :=
  Sum.elim (fun _ => []) g.right

private theorem occurrence_degree (v : PUnit ⊕ g.Private) :
    letI := g.edgeFinite
    g.occurrence.graph.degree v = g.graph.degree v := by
  let _ := g.edgeFinite
  simp only [MultiGraph.degree, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases h : g.flip e <;> by_cases src : g.graph.src e = v <;> by_cases dst : g.graph.dst e = v <;>
    simp [occurrence, MultiGraph.reverseWhere, h, src, dst]

private theorem leftResidue (v : PUnit ⊕ g.Private) (typed : g.occurrence.side v = false) :
    letI := g.edgeFinite
    ((g.leftRows v).map R.left_grade).sum % R.leftOrder = g.occurrence.graph.degree v % R.leftOrder := by
  let _ := g.edgeFinite
  have row : g.side v = true := by simpa [occurrence] using typed
  rw [g.occurrence_degree]
  rcases v with (⟨⟩ | v)
  · have isTrue : side = true := g.root_side.symm.trans row
    have degree : R.leftOrder ∣ g.graph.degree (.inl PUnit.unit) :=
      by simpa [isTrue] using g.neutral
    change 0 % R.leftOrder = _
    rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd degree]
  · have legal := g.legal v
    rw [ite_eq_left row] at legal
    exact legal

private theorem rightResidue (v : PUnit ⊕ g.Private) (typed : g.occurrence.side v = true) :
    letI := g.edgeFinite
    ((g.rightRows v).map R.right_grade).sum % R.rightOrder = g.occurrence.graph.degree v % R.rightOrder := by
  let _ := g.edgeFinite
  have column : g.side v = false := by simpa [occurrence] using typed
  rw [g.occurrence_degree]
  rcases v with (⟨⟩ | v)
  · have isFalse : side = false := g.root_side.symm.trans column
    have degree : R.rightOrder ∣ g.graph.degree (.inl PUnit.unit) :=
      by simpa [isFalse] using g.neutral
    change 0 % R.rightOrder = _
    rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd degree]
  · have legal := g.legal v
    rw [column] at legal
    exact legal

end SymPlGH.TwoSorted.NativeNeutralUnary
