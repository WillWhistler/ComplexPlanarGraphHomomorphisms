module

public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroAssembly
public import SymPlGH.Problem.ProductPendantGraphRead

/-!
# Packing a fixed word of rooted mark attachments

The shared root is the original vertex. Each slot contributes one
same-shore private vertex and two opposite-shore vertices. Both
vertex and edge occurrence maps are bijections in slot order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ProductPendant

open PlanarHom PlanarHom.MultiGraph
open scoped BigOperators Classical

abbrev PackedRootedPendants.Site := Fin 1 ⊕ Fin 2
open PackedRootedPendants

variable {width size : ℕ} (cap : Fin width → RootedBipartiteMacro 1 2 size)

/-- The rooted bipartite macro packing a fixed word of rooted attachments, `size` copies at each of
    the `width` positions. -/
def packed : RootedBipartiteMacro width (width*2) (width*size) where
  sameEnd e :=
    let p := (finProdFinEquiv (m := width) (n := size)).symm e
    ((cap p.1).sameEnd p.2).map (fun _ => p.1)
  oppositeEnd e :=
    let p := (finProdFinEquiv (m := width) (n := size)).symm e
    finProdFinEquiv (p.1, (cap p.1).oppositeEnd p.2)

@[simp] theorem packed_read_same (i : Fin width) (e : Fin size) :
    (packed cap).sameEnd (finProdFinEquiv (i,e)) =
      ((cap i).sameEnd e).map (fun _ => i) := by
  simp only [packed, Equiv.symm_apply_apply]

@[simp] theorem packed_read_opposite (i : Fin width) (e : Fin size) :
    (packed cap).oppositeEnd (finProdFinEquiv (i,e)) =
      finProdFinEquiv (i, (cap i).oppositeEnd e) := by
  simp only [packed, Equiv.symm_apply_apply]

/-- The private numbering is the slot for a clone and the pair
of slot and junction index for an opposite-shore vertex. -/
def privateNumbering : (Σ _ : Fin width, Site) ≃ Fin width ⊕ Fin (width*2) :=
  (Equiv.sigmaSumDistrib _ _).trans
    (Equiv.sumCongr (Equiv.sigmaUnique _ _)
      ((Equiv.sigmaEquivProd _ _).trans finProdFinEquiv))

/-- The same-side private vertex of slot `i` is numbered `i`. -/
@[simp] theorem privateNumbering_same (i : Fin width) (v : Fin 1) :
    privateNumbering ⟨i,.inl v⟩ = .inl i := rfl

/-- The opposite-side private vertex `v` of slot `i` is numbered by the pair `(i, v)`. -/
@[simp] theorem privateNumbering_opposite (i : Fin width) (v : Fin 2) :
    privateNumbering ⟨i,.inr v⟩ = .inr (finProdFinEquiv (i,v)) := rfl

/-- The oriented graph of the attachment at position `i`. -/
abbrev localGraph (side : Bool) (i : Fin width) :=
  VariableRootedBipartiteMacro.oriented ⟨size,cap i⟩ side

/-- The oriented graph of the packed attachments. -/
abbrev packedGraph (side : Bool) :=
  VariableRootedBipartiteMacro.oriented ⟨width*size,packed cap⟩ side

private abbrev family (side : Bool) :=
  isolatedVertex.attachFamily (fun _ => PUnit.unit) (localGraph cap side)

private def incidence (side : Bool) : IncidenceEquiv (family cap side) (packedGraph cap side) where
  vertex := Equiv.sumCongr (Equiv.refl _) privateNumbering
  edge := (Equiv.emptySum _ _).trans ((Equiv.sigmaEquivProd _ _).trans finProdFinEquiv)
  src_eq := by
    rintro (e | ⟨i,e⟩)
    · exact e.elim
    · cases side <;> cases h : (cap i).sameEnd e <;>
        simp [family, localGraph, packedGraph, isolatedVertex, attachFamily,
          attachFamilyVertex, VariableRootedBipartiteMacro.oriented,
          RootedBipartiteMacro.toLeftRootedGraph, RootedBipartiteMacro.toRightRootedGraph,
          Equiv.emptySum, Equiv.sigmaEquivProd, h]
  dst_eq := by
    rintro (e | ⟨i,e⟩)
    · exact e.elim
    · cases side <;> cases h : (cap i).sameEnd e <;>
        simp [family, localGraph, packedGraph, isolatedVertex, attachFamily,
          attachFamilyVertex, VariableRootedBipartiteMacro.oriented,
          RootedBipartiteMacro.toLeftRootedGraph, RootedBipartiteMacro.toRightRootedGraph,
          Equiv.emptySum, Equiv.sigmaEquivProd, h]

private theorem isolatedVertex_planar : isolatedVertex.Planar := by
  refine ⟨{
    point := fun _ => (0,0)
    point_injective := fun _ _ _ => Subsingleton.elim _ _
    curve := Empty.elim
    curve_zero := fun e => e.elim
    curve_one := fun e => e.elim
    interior_injective := fun e => e.elim
    interior_avoids := fun e => e.elim }⟩

/-- If every local pendant graph is planar, so is the packed graph. -/
theorem packed_planar (side : Bool) (plane : ∀ i, (localGraph cap side i).Planar) :
    (packedGraph cap side).Planar :=
  (incidence cap side).planar_iff.mp
    (isolatedVertex_planar.attachFamily (fun _ => PUnit.unit) (localGraph cap side) plane)

/-- The root degree of the packed graph is the sum of the root degrees of the local graphs. -/
theorem packed_degree_root (side : Bool) :
    (packedGraph cap side).degree (.inl PUnit.unit) =
      ∑ slot, (localGraph cap side slot).degree (.inl PUnit.unit) := by
  rw [← show (family cap side).degree (.inl PUnit.unit) =
      (packedGraph cap side).degree (.inl PUnit.unit) from
      ((incidence cap side).degree_eq (.inl PUnit.unit)).symm]
  rw [attachFamily_degree_old]
  simp [MultiGraph.degree]

/-- A private vertex of the packed graph has its degree in its local graph. -/
theorem packed_degree_private (side : Bool) (slot : Fin width) (v : Site) :
    (packedGraph cap side).degree (.inr (privateNumbering ⟨slot,v⟩)) =
      (localGraph cap side slot).degree (.inr v) := by
  exact ((incidence cap side).degree_eq (.inr ⟨slot,v⟩)).trans
    (attachFamily_degree_new isolatedVertex (fun _ => PUnit.unit) (localGraph cap side) slot v)

end SymPlGH.TwoSorted.ProductPendant
