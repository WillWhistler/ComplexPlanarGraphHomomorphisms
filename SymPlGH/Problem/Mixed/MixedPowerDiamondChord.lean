module

public import SymPlGH.Problem.Mixed.MixedPowerDiamondDegrees
public import SymPlGH.Problem.Native.NativeNeutralReturnNumbering
public import SymPlGH.Problem.Marked.MarkedBoundaryCurrent

/-!
# Insert the charged marked chord between the four arms

The old endpoint marks now occur at the two internal centres.
An arm pair compensates the current at each centre; the two
new outside vertices have empty mark words and neutral degree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom PlanarHom.TwoTerminal
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin 2 → Bool} (G : ResidueBoundaryGadget R word)
  (right : ∀ i, word i = true) (copies : Fin 4 → ℕ)

local notation "Graph" => mixedPowerDiamond copies G.stripGraph

include right in
theorem right_chord_port (b : Bool) : G.stripSide (.inl b) = true := by
  obtain ⟨i, rfl⟩ := finTwoEquiv.surjective b
  exact (G.stripSide_port i).trans (right i)

def mixedPowerChordTyping : ShoreTyped Graph true true where
  side
    | .inl _ => true
    | .inr (.inl _) => false
    | .inr (.inr i) => !(G.stripSide (.inr i))
  left_side := rfl
  right_side := rfl
  edge_alternating := by
    have sideAt (x : Bool ⊕ G.StripPrivate) :
        (match oppositeDiamondChordVertex x with
          | .inl _ => true
          | .inr (.inl _) => false
          | .inr (.inr i) => !(G.stripSide (.inr i))) = !(G.stripSide x) := by
      rcases x with b | i
      · rw [G.right_chord_port right b]
        rfl
      · rfl
    rintro (e | e)
    · exact Bool.false_ne_true
    · simp only [mixedPowerDiamond]
      rw [sideAt, sideAt, G.stripSide_source e, G.stripSide_target e]
      exact Ne.symm Bool.false_ne_true

theorem private_chord_law (i : G.StripPrivate) :
    if !(G.stripSide (.inr i)) then
      ((G.stripLeftRows (.inr i)).map R.left_grade).sum % R.leftOrder = G.stripGraph.degree (.inr i) % R.leftOrder
    else
      ((G.stripRightRows (.inr i)).map R.right_grade).sum % R.rightOrder = G.stripGraph.degree (.inr i) %
          R.rightOrder := by
  rw [G.strip_degree]
  rcases atVertex : i.val with v | v
  · have legal := G.legal.1 v (atVertex ▸ i.property)
    simpa only [stripSide,stripVertex_private,stripLeftRows,atVertex,shoreSide,Bool.not_false,ite_true,
      Sum.elim_inl,boundaryVertexDegree] using legal
  · have legal := G.legal.2 v (atVertex ▸ i.property)
    simpa only [stripSide, stripVertex_private, stripRightRows, atVertex, shoreSide, Bool.not_true, Bool.false_eq_true,
        ite_false,
      Sum.elim_inr,boundaryVertexDegree] using legal

/-- The four arms and charged chord give a neutral native return
on the left shore. Both field words of each old chord vertex are kept. -/
def mixedPowerRightChord
    (outside : ∀ b : Bool, R.leftOrder ∣ if b then copies 2 + copies 3 else copies 0 + copies 1)
    (balance : ∀ b : Bool, ((G.stripRightRows (.inl b)).map R.right_grade).sum % R.rightOrder =
      ((if b then copies 1 + copies 3 else copies 0 + copies 2) + G.stripGraph.degree (.inl b)) % R.rightOrder) :
          NativeNeutralReturn P R true where
  Private := Bool ⊕ G.StripPrivate
  Edges := MixedPowerDiamondEdges copies (Fin G.input.graph.val.edges.length)
  privateFinite := inferInstance
  edgeFinite := inferInstance
  graph := Graph
  typed := G.mixedPowerChordTyping right copies
  planar := mixedPowerDiamond_planarEdgeGadget copies G.stripGraph
    (Classical.choice G.stripGraph_exists_drawing).planarEdgeGadget
  left := Sum.elim (fun b => G.stripLeftRows (.inl b)) (fun i => G.stripLeftRows (.inr i))
  right := Sum.elim (fun b => G.stripRightRows (.inl b)) (fun i => G.stripRightRows (.inr i))
  neutral := by
    intro b
    rw [mixedPowerDiamond_degree_terminal]
    exact outside b
  legal := by
    intro i
    rcases i with b | i
    · change ((G.stripRightRows (.inl b)).map R.right_grade).sum % R.rightOrder = (Graph).degree (.inr (.inl b)) %
        R.rightOrder
      rw [mixedPowerDiamond_degree_centre]
      exact balance b
    · change ite (!(G.stripSide (.inr i))) _ _
      rw [mixedPowerDiamond_degree_private]
      exact G.private_chord_law i

end SymPlGH.TwoSorted.ResidueBoundaryGadget
