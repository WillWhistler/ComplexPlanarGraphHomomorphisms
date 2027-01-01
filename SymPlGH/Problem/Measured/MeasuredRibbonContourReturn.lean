module

public import SymPlGH.Problem.GeneratedMeasuredForest
public import SymPlGH.Source.Permutation.PermutationMarkedSegmentSwap
public import SymPlGH.Source.Permutation.PermutationMarkedWordFilter
public import PlanarHom.RotationRowEnding
/-!
# Read the original permutation from a placed tree contour

Every measured graft uses the original head's rotation row.
Crossing its internal edge swaps the two original inputs of the
contour walk. Unused original ports are its marked returns.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Equiv Equiv.Perm Set SymPlGH.Source.Permutation PlanarityLRRealization Kasteleyn
open scoped Classical

variable {V E : Type} {G : MultiGraph V E}

/-- Reverse a dart exactly when its physical edge lies in the
selected internal forest. -/
def selectedRibbonMate (edges : Set E) : Equiv.Perm (Dart E) := by
  classical
  let flip (a : Dart E) := if a.1 ∈ edges then (a.1,!a.2) else a
  have involutive : Function.Involutive flip := by
    rintro ⟨e,s⟩
    by_cases selected : e ∈ edges <;> simp [flip,selected]
  exact ⟨flip,flip,involutive,involutive⟩

/-- The ribbon mate reverses darts of selected edges and fixes the others. -/
theorem selectedRibbonMate_apply (edges : Set E) (a : Dart E) :
    selectedRibbonMate edges a = (if a.1 ∈ edges then (a.1,!a.2) else a) := by
  classical
  rfl

/-- The ribbon mate of the empty edge set is the identity. -/
@[simp] theorem selectedRibbonMate_empty : selectedRibbonMate (∅ : Set E) = 1 := by
  apply Equiv.ext
  intro a
  simp [selectedRibbonMate_apply]

variable [DecidableEq E]

/-- A contour turn preserves the side of any vertex cut that
the selected ribbon edges do not cross. -/
theorem selectedRibbonRotation_stays (R : RotationRows G)
    (edges : Set E) (scope : Set V)
    (closed : ∀ e ∈ edges, G.src e ∈ scope ↔ G.dst e ∈ scope) (d : Dart E) :
    (G.dartPair ((R.rotation * selectedRibbonMate edges) d)).1 ∈ scope ↔
      (G.dartPair d).1 ∈ scope := by
  rw [Equiv.Perm.mul_apply,R.rotation_host,selectedRibbonMate_apply]
  by_cases inner : d.1 ∈ edges
  · rw [ite_eq_left inner]
    rcases d with ⟨e,bit⟩
    cases bit
    · exact closed e inner
    · exact (closed e inner).symm
  · rw [ite_eq_right inner]

end PlanarHom.MultiGraph

namespace SymPlGH.NumberedBodyGraftTrace

open Equiv Equiv.Perm Set PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open SymPlGH.Source.Permutation

variable {V E : Type} [Finite E] [DecidableEq E] {G : MultiGraph V E} {D : PlaneDrawing G}
  {U : V → Set Plane} {R : E → Set Plane}
  {C : ∀ (v : V), ExactDrawingVertexDisk D v (U v)}
  {S : ∀ (e : E), ExactDrawingEdgeStrip C e (R e)}
  {number : E ↪ ℕ} {original : RotationRows G} {T part : SelectedSubgraph G}

end SymPlGH.NumberedBodyGraftTrace
