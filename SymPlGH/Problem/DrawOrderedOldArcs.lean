module

public import SymPlGH.Problem.Ordered.OrderedEdgeCutsFromRows
public import SymPlGH.Problem.DrawNamedArcs

/-!
# Attach subdivided old arcs at their named sites

The old arc pieces join successive labelled sites of a physical graph.
The actual curve parameters can vary between the two drawings while
the edge addresses and incidences of the decorated graph stay fixed.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.OrderedEdgeCuts

open Set unitInterval RibbonDrawing

variable {V E A : Type} {G : MultiGraph V E} (C : OrderedEdgeCuts A)

/-- Each new occurrence joins the two numbered sites of its own
original interval. -/
def attachOldPieces (G : MultiGraph V E) (site : ∀ a, Fin (C.count a + 2) → V) :
    MultiGraph V (E ⊕ C.Piece) :=
  G.withArcs (fun a => site a.1 a.2.castSucc) (fun a => site a.1 a.2.succ)

/-- Reading every actual contact in the supplied row makes the open
old pieces disjoint from the physical support. Their complete curves
remain the original interval restrictions. -/
theorem exists_drawing_attachOldPieces (D : PlaneDrawing G)
    (site : ∀ a, Fin (C.count a + 2) → V)
    (arc : A → C(I, Plane))
    (simple : ∀ a, Function.Injective (arc a))
    (apart : Pairwise (fun a b => Disjoint (range (arc a)) (range (arc b))))
    (atSite : ∀ a i, arc a (C.time a i) = D.point (site a i))
    (allContacts : ∀ a (t : I), Inside t → arc a t ∈ D.support →
      ∃ j : Fin (C.count a + 2), C.time a j = t) :
    ∃ draw : PlaneDrawing (C.attachOldPieces G site),
      (∀ v, draw.point v = D.point v) ∧
      (∀ e, draw.curve (.inl e) = D.curve e) ∧
      (∀ a, draw.curve (.inr a) = (arc a.1).comp (C.parameter a)) := by
  let pieces (a : C.Piece) := (arc a.1).comp (C.parameter a)
  have initial (a : C.Piece) :
      pieces a 0 = D.point (site a.1 a.2.castSucc) := by
    change arc a.1 (C.parameter a 0) = _
    rw [show C.parameter a 0 = C.time a.1 a.2.castSucc from middleParameter_zero _ _ _]
    exact atSite a.1 a.2.castSucc
  have final (a : C.Piece) :
      pieces a 1 = D.point (site a.1 a.2.succ) := by
    change arc a.1 (C.parameter a 1) = _
    rw [show C.parameter a 1 = C.time a.1 a.2.succ from middleParameter_one _ _ _]
    exact atSite a.1 a.2.succ
  have pieceSimple (a : C.Piece) : InjOn (pieces a) {t : I | Inside t} :=
    ((simple a.1).comp (C.parameter_strict a).injective).injOn
  have clear (a : C.Piece) (t : I) (inside : Inside t) : pieces a t ∉ D.support := by
    intro hits
    obtain ⟨j, occurrence⟩ := allContacts a.1 (C.parameter a t) (C.parameter_inside a t inside) hits
    exact C.parameter_ne_row a t inside j occurrence.symm
  have pieceApart : Pairwise (fun a b => Disjoint
      (pieces a '' {t : I | Inside t}) (pieces b '' {t : I | Inside t})) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ different
    apply disjoint_left.mpr
    rintro x ⟨s, hs, readS⟩ ⟨t, ht, readT⟩
    by_cases same : a = b
    · subst b
      have index : i ≠ j := fun eq => different (by subst j; rfl)
      have time : C.parameter ⟨a, i⟩ s = C.parameter ⟨a, j⟩ t :=
        simple a (readS.trans readT.symm)
      have sp := C.parameter_between ⟨a, i⟩ s hs
      have tp := C.parameter_between ⟨a, j⟩ t ht
      obtain ij | ji := lt_or_gt_of_ne index
      · have le : i.succ ≤ j.castSucc := Fin.le_def.mpr (show i.val + 1 ≤ j.val from ij)
        exact (lt_irrefl _ ((sp.2.trans_le ((C.time a).monotone le)).trans
          (time.symm ▸ tp.1))).elim
      · have le : j.succ ≤ i.castSucc := Fin.le_def.mpr (show j.val + 1 ≤ i.val from ji)
        exact (lt_irrefl _ ((tp.2.trans_le ((C.time a).monotone le)).trans
          (time ▸ sp.1))).elim
    · exact disjoint_left.mp (apart same)
        ⟨C.parameter ⟨a, i⟩ s, readS⟩ ⟨C.parameter ⟨b, j⟩ t, readT⟩
  let draw := D.withArcs (fun a => site a.1 a.2.castSucc) (fun a => site a.1 a.2.succ)
    pieces initial final pieceSimple clear pieceApart
  exact ⟨draw, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end PlanarHom.MultiGraph.OrderedEdgeCuts
