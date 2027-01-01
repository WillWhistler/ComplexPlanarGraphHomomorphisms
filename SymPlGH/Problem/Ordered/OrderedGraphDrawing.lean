module

public import SymPlGH.Problem.AdjacentPairGraph
public import PlanarHom.PlanarTransport
public import PlanarHom.PlaneDrawingMap

/-!
# Exposing ordered vertices in a strict half-plane drawing

Enumerate the selected ports separately. A vertical shear fixes
those ports and puts every other vertex strictly inside the
upper half-plane.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph unitInterval
open scoped Classical

variable {n : ℕ} {Port V E : Type}

/-- Enumerate the ports and the complementary vertex set. -/
def orderedPortVertexEquiv (ports : Port ↪ V) :
    Port ⊕ {v : V // v ∉ Set.range ports} ≃ V :=
  ((Equiv.ofInjective ports ports.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (fun v : V => v ∈ Set.range ports))

/-- The ordered port vertex equivalence sends port `i` to its vertex. -/
@[simp] theorem orderedPortVertexEquiv_port (ports : Port ↪ V) (i : Port) :
    orderedPortVertexEquiv ports (.inl i) = ports i := rfl

/-- The ordered port vertex equivalence sends a private vertex to itself. -/
@[simp] theorem orderedPortVertexEquiv_private (ports : Port ↪ V)
    (v : {v : V // v ∉ Set.range ports}) :
    orderedPortVertexEquiv ports (.inr v) = v.val := rfl

/-- The same graph with the ports named by a first summand. -/
def reindexOrderedPorts (G : MultiGraph V E) (ports : Fin n ↪ V) :
    MultiGraph (Fin n ⊕ {v : V // v ∉ Set.range ports}) E :=
  G.reindex (orderedPortVertexEquiv ports).symm (Equiv.refl E)

def raiseHeight (xs : Fin n → ℝ) (x : ℝ) : ℝ := ∏ i, (x-xs i)^2

theorem raiseHeight_nonneg (xs : Fin n → ℝ) (x : ℝ) : 0 ≤ raiseHeight xs x :=
  Finset.prod_nonneg (fun i _ => sq_nonneg (x-xs i))

theorem raiseHeight_atPort (xs : Fin n → ℝ) (i : Fin n) :
    raiseHeight xs (xs i) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem raiseHeight_pos (xs : Fin n → ℝ) {x : ℝ} (off : ∀ i, x ≠ xs i) :
    0 < raiseHeight xs x :=
  Finset.prod_pos (fun i _ => sq_pos_of_ne_zero (sub_ne_zero.mpr (off i)))

def shearAbovePorts (xs : Fin n → ℝ) : C(Plane, Plane) where
  toFun p := (p.1,p.2 + raiseHeight xs p.1)
  continuous_toFun := by unfold raiseHeight; fun_prop

theorem shearAbovePorts_injective (xs : Fin n → ℝ) :
    Function.Injective (shearAbovePorts xs) := by
  intro p q h
  have horizontal : (shearAbovePorts xs p).1 = (shearAbovePorts xs q).1 :=
    congrArg Prod.fst h
  have x : p.1 = q.1 := horizontal
  have y : p.2 + raiseHeight xs p.1 = q.2 + raiseHeight xs q.1 :=
    congrArg Prod.snd h
  rw [x] at y
  exact Prod.ext x (add_right_cancel y)

/-- Private vertices on the axis are moved strictly inside, with
the incidence graph and the exposed port positions preserved. -/
def OrderedBoundaryDrawing.ofNonnegative
    {G : MultiGraph (Fin n ⊕ V) E} (D : PlaneDrawing G)
    (nonnegative : ∀ v, 0 ≤ (D.point v).2)
    (curves : ∀ e t, Inside t → 0 < (D.curve e t).2)
    (axis : ∀ i : Fin n, (D.point (.inl i)).2 = 0)
    (ordered : StrictMono (fun i : Fin n => (D.point (.inl i)).1)) :
    OrderedBoundaryDrawing G := by
  let xs (i : Fin n) := (D.point (.inl i)).1
  let S := shearAbovePorts xs
  let draw := PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing D S (shearAbovePorts_injective xs)
  refine ⟨draw,?_,ordered,?_,?_⟩
  · intro i
    change (D.point (.inl i)).2 + raiseHeight xs (xs i) = 0
    rw [axis,raiseHeight_atPort,add_zero]
  · intro v
    change 0 < (D.point (.inr v)).2 + raiseHeight xs (D.point (.inr v)).1
    rcases (nonnegative (.inr v)).eq_or_lt with onAxis | positive
    · have off (i : Fin n) : (D.point (.inr v)).1 ≠ xs i := by
        intro same
        have eq : D.point (.inr v) = D.point (.inl i) :=
          Prod.ext same (onAxis.symm.trans (axis i).symm)
        exact Sum.inr_ne_inl (D.point_injective eq)
      exact add_pos_of_nonneg_of_pos (nonnegative _) (raiseHeight_pos xs off)
    · exact add_pos_of_pos_of_nonneg positive (raiseHeight_nonneg _ _)
  · intro e t ht
    change 0 < (D.curve e t).2 + raiseHeight xs (D.curve e t).1
    exact add_pos_of_pos_of_nonneg (curves e t ht) (raiseHeight_nonneg _ _)

/-- Use a prescribed list of distinct vertices as the ordered ports. -/
def OrderedBoundaryDrawing.ofPorts {G : MultiGraph V E}
    (D : PlaneDrawing G) (ports : Fin n ↪ V)
    (nonnegative : ∀ v, 0 ≤ (D.point v).2)
    (curves : ∀ e t, Inside t → 0 < (D.curve e t).2)
    (axis : ∀ i, (D.point (ports i)).2 = 0)
    (ordered : StrictMono (fun i => (D.point (ports i)).1)) :
    OrderedBoundaryDrawing (reindexOrderedPorts G ports) :=
  (OrderedBoundaryDrawing.ofNonnegative
    (D.transport (G.reindexEquiv (orderedPortVertexEquiv ports).symm (Equiv.refl E)))
    (fun v => nonnegative (orderedPortVertexEquiv ports v))
    curves axis ordered)

end SymPlGH
