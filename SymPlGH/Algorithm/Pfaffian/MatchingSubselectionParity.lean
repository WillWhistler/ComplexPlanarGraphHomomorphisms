module

public import SymPlGH.Algorithm.Pfaffian.FiniteMatchingComponentParity
public import SymPlGH.Algorithm.Pfaffian.FaceRegionParity
public import SymPlGH.Algorithm.Pfaffian.RowVertexComponentCorrespondence

/-!
# Vertex parity of a matching subselection

A perfect edge selection has one selected flag at every vertex. Hence
any subset of its labelled rows covers an even number of vertices:
each row supplies its two flags, and the one-hot condition makes their
endpoints distinct from the endpoints of all other selected flags.

The result applies to the selected rows internal to a face region. It
does not assert a disk Euler identity or identify the selected interior
vertices with topological interior vertices; those are separate facts
needed for the planar Pfaffian theorem.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open SymPlGH.Source.Permutation
open scoped Classical

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Vertices touched by a set of labelled rows, counting both flags
even when the row is a loop. -/
def endpointVerticesOfRows (source target : E → V)
    (rows : Finset E) : Finset V :=
  (rows.product Finset.univ).image (endpointFlagVertex source target)

omit [Fintype V] [Fintype E] in
/-- Any subselection of a one-hot edge matching covers an even number
of vertices. The proof also shows that loops cannot occur in the
subselection, since their two selected flags would meet one vertex. -/
theorem even_card_endpointVerticesOfRows_of_oneHotFlags
    (source target : E → V) (selected rows : Finset E)
    (hone : ∀ vertex : V,
      ∃ flag : {flag : E × Fin 2 //
        endpointFlagVertex source target flag = vertex ∧
          flag.1 ∈ selected},
        ∀ other, other = flag)
    (hsubset : rows ⊆ selected) :
    Even (endpointVerticesOfRows source target rows).card := by
  classical
  have hinj : Set.InjOn (endpointFlagVertex source target)
      (rows.product (Finset.univ : Finset (Fin 2))) := by
    intro first hfirst second hsecond heq
    have hfirstSelected : first.1 ∈ selected :=
      hsubset (Finset.mem_product.mp hfirst).1
    have hsecondSelected : second.1 ∈ selected :=
      hsubset (Finset.mem_product.mp hsecond).1
    obtain ⟨unique, hunique⟩ :=
      hone (endpointFlagVertex source target first)
    have hfirstEq := hunique
      ⟨first, rfl, hfirstSelected⟩
    have hsecondEq := hunique
      ⟨second, heq.symm, hsecondSelected⟩
    exact congrArg Subtype.val (hfirstEq.trans hsecondEq.symm)
  rw [endpointVerticesOfRows,
    Finset.card_image_of_injOn hinj]
  change Even (rows ×ˢ (Finset.univ : Finset (Fin 2))).card
  rw [Finset.card_product]
  simp

/-- The vertices covered by selected rows internal to a face region.
This is a matching-theoretic count; its comparison with the strictly
interior vertices of the embedded region belongs to the disk lemma. -/
def faceRegionMatchedInteriorVertices
    (system : PermutationSystem (E × Fin 2))
    (region : Finset (FaceOrbit system))
    (selected : Finset E) : Finset (OrbitQuotient system.left) :=
  endpointVerticesOfRows
    (rowVertexSource system) (rowVertexTarget system)
    (selected ∩ faceRegionInternalRows system region)

omit [Fintype E] in
/-- The flag-endpoint map is the vertex orbit of the actual dart. -/
theorem endpointFlagVertex_rowVertex_eq_vertexOrbitOfDart
    (system : PermutationSystem (E × Fin 2))
    (dart : E × Fin 2) :
    endpointFlagVertex
        (rowVertexSource system) (rowVertexTarget system) dart =
      vertexOrbitOfDart system dart := by
  rcases dart with ⟨row, flag⟩
  fin_cases flag <;> rfl

/-- The matching-theoretic interior vertex count is even for every
face region, with no planarity assumption. -/
theorem even_card_faceRegionMatchedInteriorVertices
    (system : PermutationSystem (E × Fin 2))
    (region : Finset (FaceOrbit system))
    (selected : Finset E)
    (hone : ∀ vertex : OrbitQuotient system.left,
      ∃ flag : {flag : E × Fin 2 //
        endpointFlagVertex
          (rowVertexSource system) (rowVertexTarget system) flag = vertex ∧
          flag.1 ∈ selected},
        ∀ other, other = flag) :
    Even (faceRegionMatchedInteriorVertices system region selected).card := by
  unfold faceRegionMatchedInteriorVertices
  exact even_card_endpointVerticesOfRows_of_oneHotFlags
    (rowVertexSource system) (rowVertexTarget system)
    selected (selected ∩ faceRegionInternalRows system region)
    hone Finset.inter_subset_left

end
end SymPlGH.Algorithm.Pfaffian
