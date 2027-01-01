module

public import SymPlGH.Problem.ProductPendantNumbered
public import PlanarHom.PlanarRibbonExistence
public import PlanarHom.PlanarStretchDegree

/-!
# Thickening each occurrence of a numbered rooted macro

The product edge numbering uses one index for the original edge and
one index for its copy. The vertices and their private weights remain
the same.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.RootedBipartiteMacro

open PlanarHom MultiGraph
open scoped Classical BigOperators

variable {same opposite edges : ℕ}

/-- Replace each edge by a fixed number of its literal occurrences. -/
def repeatEdges (M : RootedBipartiteMacro same opposite edges) (copies : ℕ) :
    RootedBipartiteMacro same opposite (edges * copies) where
  sameEnd e := M.sameEnd (finProdFinEquiv.symm e).1
  oppositeEnd e := M.oppositeEnd (finProdFinEquiv.symm e).1

/-- The numbered macro has the incidence of the geometric thickening. -/
def repeatEdgesIncidence (M : RootedBipartiteMacro same opposite edges)
    (copies : ℕ) (side : Bool) :
    IncidenceEquiv ((VariableRootedBipartiteMacro.oriented ⟨_,M⟩ side).thicken copies)
      (VariableRootedBipartiteMacro.oriented ⟨_,M.repeatEdges copies⟩ side) where
  vertex := Equiv.refl _
  edge := finProdFinEquiv
  src_eq e := by
    cases side <;> simp only [VariableRootedBipartiteMacro.oriented, thicken, repeatEdges,
      Bool.false_eq_true, ite_false, ite_true, toLeftRootedGraph, toRightRootedGraph,
      Equiv.refl_apply, Equiv.symm_apply_apply]
  dst_eq e := by
    cases side <;> simp only [VariableRootedBipartiteMacro.oriented, thicken, repeatEdges,
      Bool.false_eq_true, ite_false, ite_true, toLeftRootedGraph, toRightRootedGraph,
      Equiv.refl_apply, Equiv.symm_apply_apply]

/-- Repeating the edges of a planar oriented macro keeps it planar. -/
theorem repeatEdges_plane (M : RootedBipartiteMacro same opposite edges)
    (copies : ℕ) (side : Bool) (plane : (VariableRootedBipartiteMacro.oriented ⟨_,M⟩ side).Planar) :
    (VariableRootedBipartiteMacro.oriented ⟨_,M.repeatEdges copies⟩ side).Planar :=
  (M.repeatEdgesIncidence copies side).planar_iff.mp (plane.thicken copies)

private theorem thickened_degree {V E : Type} [Fintype E]
    (G : MultiGraph V E) (copies : ℕ) (v : V) :
    (G.thicken copies).degree v = copies * G.degree v := by
  classical
  change (Finset.univ.filter (fun e : E × Fin copies => G.src e.1 = v)).card +
    (Finset.univ.filter (fun e : E × Fin copies => G.dst e.1 = v)).card =
      copies * ((Finset.univ.filter (fun e : E => G.src e = v)).card +
        (Finset.univ.filter (fun e : E => G.dst e = v)).card)
  have sumCopies (endpoint : E → V) :
      (∑ e : E × Fin copies, if endpoint e.1 = v then 1 else (0 : ℕ)) =
        copies * ∑ e : E, if endpoint e = v then 1 else 0 := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : endpoint e = v <;> simp [h]
  simp only [Finset.card_filter,Nat.mul_add]
  exact congrArg₂ Nat.add (sumCopies G.src) (sumCopies G.dst)

/-- Repeating the edges of a macro multiplies every degree by the number of copies. -/
theorem repeatEdges_degree (M : RootedBipartiteMacro same opposite edges)
    (copies : ℕ) (side : Bool) (v : PUnit ⊕ (Fin same ⊕ Fin opposite)) :
    (VariableRootedBipartiteMacro.oriented ⟨_,M.repeatEdges copies⟩ side).degree v =
      copies * (VariableRootedBipartiteMacro.oriented ⟨_,M⟩ side).degree v := by
  calc
    _ = ((VariableRootedBipartiteMacro.oriented ⟨_,M⟩ side).thicken copies).degree v :=
      (M.repeatEdgesIncidence copies side).degree_eq v
    _ = _ := thickened_degree _ copies v

/-- Counting all private colours packages the repeated occurrences
as a positive power of each old edge entry. -/
theorem repeatEdges_rootedValue (M : RootedBipartiteMacro same opposite edges)
    (copies : ℕ) (side : Bool) {C K : Type} [Fintype C] [CommSemiring K]
    (kernel : C → C → K) (field : (Fin same ⊕ Fin opposite) → C → K) (root : C) :
    rootedWeightedValue (VariableRootedBipartiteMacro.oriented ⟨_,M.repeatEdges copies⟩ side)
        kernel field root =
      rootedWeightedValue (VariableRootedBipartiteMacro.oriented ⟨_,M⟩ side)
        (fun x y => kernel x y ^ copies) field root := by
  unfold rootedWeightedValue
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  let i := M.repeatEdgesIncidence copies side
  let G := VariableRootedBipartiteMacro.oriented ⟨_,M⟩ side
  let colour : PUnit ⊕ (Fin same ⊕ Fin opposite) → C := Sum.elim (fun _ => root) a
  calc
    _ = ∏ t : Fin edges × Fin copies, kernel (colour (G.src t.1)) (colour (G.dst t.1)) := by
      refine Fintype.prod_equiv i.edge.symm _ _ ?_
      intro e
      have src := i.src_eq (i.edge.symm e)
      have dst := i.dst_eq (i.edge.symm e)
      rw [i.edge.apply_symm_apply] at src dst
      change _ = G.src (i.edge.symm e).1 at src
      change _ = G.dst (i.edge.symm e).1 at dst
      exact congrArg₂ kernel (congrArg colour src) (congrArg colour dst)
    _ = _ := by
      simp only [Fintype.prod_prod_type, Fin.prod_const]
      rfl

end SymPlGH.TwoSorted.RootedBipartiteMacro
