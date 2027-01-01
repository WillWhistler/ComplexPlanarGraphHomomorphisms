module

public import SymPlGH.Problem.BoundaryRibbon
public import SymPlGH.Problem.Ordered.OrderedRootedAttachment
public import PlanarHom.PlanarHeterogeneousGadgetInsertion

/-!
# Insertion along the edges of an ordered boundary drawing

An edge strip is embedded in its occurrence ribbon. Every new
private vertex and edge interior is strictly above the axis. The
old vertices, including all ordered ports, retain their positions.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open unitInterval

variable {V E : Type*} [Finite V] [Finite E] {G : MultiGraph V E}
  {W F : E → Type*} {K : ∀ e, TwoTerminal (W e) (F e)}

/-- Heterogeneous edge insertion keeps the old vertices fixed in a
strict half-plane drawing. -/
theorem PlaneDrawing.exists_insertFamilyDrawing_upperHalfPlane (d : PlaneDrawing G)
    (point : ∀ v, 0 ≤ (d.point v).2) (inside : ∀ e t, Inside t → 0 < (d.curve e t).2)
    (k : ∀ e, TwoTerminal.StripDrawing (K e)) :
    ∃ out : PlaneDrawing (G.insertFamily K),
      (∀ v, out.point (.inl v) = d.point v) ∧
      (∀ w, 0 < (out.point (.inr w)).2) ∧
      (∀ e t, Inside t → 0 < (out.curve e t).2) := by
  obtain ⟨ribbon, same, positive⟩ := d.exists_ribbonDrawing_upperHalfPlane point inside
  refine ⟨ribbon.insertFamilyDrawing k, fun v => congrFun same v, ?_, ?_⟩
  · rintro ⟨e, w⟩
    exact positive e ((k e).point (.inr w)) ((k e).internal_inside w)
  · rintro ⟨e, f⟩ t ht
    exact positive e ((k e).curve f t) ((k e).curve_inside f t ht)

end PlanarHom.MultiGraph

namespace SymPlGH.OrderedPortDrawing

open PlanarHom PlanarHom.MultiGraph

variable {n : ℕ} {V E : Type} [Finite V] [Finite E] {G : MultiGraph V E}
  {ports : Fin n ↪ V} {W F : E → Type} {K : ∀ e, TwoTerminal (W e) (F e)}

/-- The inserted graph has the same ordered boundary embeddings. -/
theorem exists_insertFamily (D : OrderedPortDrawing G ports)
    (k : ∀ e, TwoTerminal.StripDrawing (K e)) :
    Nonempty (OrderedPortDrawing (G.insertFamily K) (ports.trans Function.Embedding.inl)) := by
  obtain ⟨drawing, keep, newPositive, curves⟩ :=
    D.drawing.exists_insertFamilyDrawing_upperHalfPlane D.nonnegative D.curves k
  refine ⟨⟨drawing, ?_, curves, ?_, ?_⟩⟩
  · rintro (v | w)
    · rw [keep]
      exact D.nonnegative v
    · exact (newPositive w).le
  · intro i
    change (drawing.point (.inl (ports i))).2 = 0
    rw [keep]
    exact D.axis i
  · intro i j order
    change (drawing.point (.inl (ports i))).1 < (drawing.point (.inl (ports j))).1
    rw [keep, keep]
    exact D.order order

end SymPlGH.OrderedPortDrawing
