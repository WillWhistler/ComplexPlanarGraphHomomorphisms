module

public import SymPlGH.Problem.AdjacentPairGraph
public import PlanarHom.PlaneDrawingMap

/-!
# Attach a separate labelled stem at every port of an ordered disk

Move the old disk one unit into the upper half-plane. Vertical
stems then join the new exposed vertices to the old ports. Each
stem has its own occurrence and the order of the new ports is the
original order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph unitInterval

variable {n : ℕ} {V E : Type}

/-- The old ports become private vertices, each with one new exposed stem. -/
def portStemGraph (G : MultiGraph (Fin n ⊕ V) E) :
    MultiGraph (Fin n ⊕ (Fin n ⊕ V)) (E ⊕ Fin n) where
  src := Sum.elim (Sum.inr ∘ G.src) Sum.inl
  dst := Sum.elim (Sum.inr ∘ G.dst) (Sum.inr ∘ Sum.inl)

namespace OrderedBoundaryDrawing

variable {G : MultiGraph (Fin n ⊕ V) E} (D : OrderedBoundaryDrawing G)

def OrderedPortStemDrawing.raise : C(Plane,Plane) := ⟨fun p => (p.1,p.2+1),by fun_prop⟩
open OrderedPortStemDrawing

theorem raise_injective : Function.Injective raise := by
  intro p q h
  change (p.1,p.2+1) = (q.1,q.2+1) at h
  have horizontal := congrArg (fun x : Plane => x.1) h
  have vertical := congrArg (fun x : Plane => x.2) h
  exact Prod.ext horizontal (add_right_cancel vertical)

def raisedDrawing : PlaneDrawing G :=
  PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing D.drawing raise raise_injective

def stemPoint : Fin n ⊕ (Fin n ⊕ V) → Plane
  | .inl i => D.drawing.point (.inl i)
  | .inr v => D.raisedDrawing.point v

def stemCurve (i : Fin n) : C(I, Plane) :=
  ⟨fun t => ((D.drawing.point (.inl i)).1,(t : ℝ)), by fun_prop⟩

theorem stemPoint_old_height (v : Fin n ⊕ V) : 1 ≤ (D.stemPoint (.inr v)).2 := by
  change 1 ≤ (D.drawing.point v).2 + 1
  rcases v with v | v
  · rw [D.boundaryAxis,zero_add]
  · linarith [D.privateVertices v]

theorem raisedCurve_height (e : E) (t : I) (inside : Inside t) :
    1 < (D.raisedDrawing.curve e t).2 := by
  change 1 < (D.drawing.curve e t).2 + 1
  linarith [D.privateCurves e t inside]

theorem stemPoint_injective : Function.Injective D.stemPoint := by
  rintro (i | v) (j | w) eq
  · exact congrArg Sum.inl (D.boundaryOrder.injective (congrArg Prod.fst eq))
  · have heights : (D.stemPoint (.inl i)).2 = (D.stemPoint (.inr w)).2 := congrArg Prod.snd eq
    have high := D.stemPoint_old_height w
    change (D.drawing.point (.inl i)).2 = _ at heights
    rw [D.boundaryAxis] at heights
    linarith
  · have heights : (D.stemPoint (.inr v)).2 = (D.stemPoint (.inl j)).2 := congrArg Prod.snd eq
    have high := D.stemPoint_old_height v
    change _ = (D.drawing.point (.inl j)).2 at heights
    rw [D.boundaryAxis] at heights
    linarith
  · exact congrArg Sum.inr (D.raisedDrawing.point_injective eq)

/-- Adding all stems preserves the literal port indices in the enlarged
plane drawing. Their interiors lie between heights zero and one. -/
def portStems : OrderedBoundaryDrawing (portStemGraph G) := by
  let A := D.raisedDrawing
  let draw : PlaneDrawing (portStemGraph G) := {
    point := D.stemPoint
    point_injective := D.stemPoint_injective
    curve := Sum.elim A.curve D.stemCurve
    curve_zero := by
      rintro (e | i)
      · exact A.curve_zero e
      · apply Prod.ext
        · rfl
        · exact (D.boundaryAxis i).symm
    curve_one := by
      rintro (e | i)
      · exact A.curve_one e
      · apply Prod.ext
        · rfl
        · change 1 = (D.drawing.point (.inl i)).2 + 1
          rw [D.boundaryAxis,zero_add]
    interior_injective := by
      rintro (e | i) (f | j) s t hs ht same
      · obtain ⟨rfl,rfl⟩ := A.interior_injective e f s t hs ht same
        exact ⟨rfl,rfl⟩
      · have height : (A.curve e s).2 = t.val := congrArg Prod.snd same
        have high := D.raisedCurve_height e s hs
        linarith [ht.2]
      · have height : s.val = (A.curve f t).2 := congrArg Prod.snd same
        have high := D.raisedCurve_height f t ht
        linarith [hs.2]
      · have horizontal := congrArg (fun x : Plane => x.1) same
        have vertical := congrArg (fun x : Plane => x.2) same
        exact ⟨congrArg Sum.inr (D.boundaryOrder.injective horizontal), Subtype.ext vertical⟩
    interior_avoids := by
      rintro (e | i) t ht (j | v) same
      · have height : (A.curve e t).2 = (D.drawing.point (.inl j)).2 := congrArg Prod.snd same
        rw [D.boundaryAxis] at height
        have high := D.raisedCurve_height e t ht
        linarith
      · exact A.interior_avoids e t ht v same
      · have height : t.val = (D.drawing.point (.inl j)).2 := congrArg Prod.snd same
        rw [D.boundaryAxis] at height
        linarith [ht.1]
      · have height : t.val = (D.stemPoint (.inr v)).2 := congrArg Prod.snd same
        have high := D.stemPoint_old_height v
        linarith [ht.2] }
  refine ⟨draw,D.boundaryAxis,D.boundaryOrder,?_,?_⟩
  · intro v
    have height := D.stemPoint_old_height v
    change 0 < (D.stemPoint (.inr v)).2
    linarith
  · rintro (e | i) t inside
    · have height := D.raisedCurve_height e t inside
      change 0 < (A.curve e t).2
      linarith
    · exact inside.1

/-- Adding port stems keeps the boundary vertex positions. -/
@[simp] theorem portStems_boundary_position (i : Fin n) :
    D.portStems.drawing.point (.inl i) = D.drawing.point (.inl i) := rfl

end OrderedBoundaryDrawing
end SymPlGH
