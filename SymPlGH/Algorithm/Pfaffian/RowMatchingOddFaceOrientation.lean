module

public import SymPlGH.Algorithm.Pfaffian.RowVertexComponentCorrespondence

/-!
# Odd-face orientations from exact-one edge selections

For a row/flag rotation system, one selected flag at every vertex
orbit is a perfect matching condition. The finite incidence theorem
makes each vertex component even. Vertex components coincide with dart
components, so componentwise Euler parity and the face incidence solver
produce an odd-face orientation across every component.

The result concerns orientation existence, not equality of Pfaffian
matching signs. It requires no planar embedding.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open SymPlGH.Source.Permutation
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]

/-- The generated dart component associated with a vertex orbit. -/
def dartComponentOfVertex
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (vertex : OrbitQuotient system.left) : system.ComponentQuotient :=
  rowVertexComponentEquivDartComponent system hflag
    (endpointComponent (rowVertexSource system) (rowVertexTarget system) vertex)

/-- A vertex orbit and any of its darts give the same component. -/
theorem dartComponentOfVertex_dart
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (dart : E × Fin 2) :
    dartComponentOfVertex system hflag (vertexOrbitOfDart system dart) =
      (Quotient.mk _ dart : system.ComponentQuotient) := by
  change (Quotient.mk _ (Quotient.out (vertexOrbitOfDart system dart)) :
    system.ComponentQuotient) = Quotient.mk _ dart
  apply Quotient.sound
  exact dartConnected_of_vertexOrbit_eq system
    (vertexOrbitOfDart_out system (vertexOrbitOfDart system dart))

/-- The local vertex-orbit count is the number of full vertex orbits
in the corresponding generated component. -/
theorem componentLeft_orbitCount_eq_vertexCard
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (component : system.ComponentQuotient) :
    orbitCount (system.componentLeft component) =
      Fintype.card {vertex : OrbitQuotient system.left //
        dartComponentOfVertex system hflag vertex = component} := by
  rw [system.componentLeft_orbitCount_eq_card_orbits]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro vertex
  refine Quotient.inductionOn vertex ?_
  intro dart
  rw [orbitProperty_mk]
  change system.ComponentOrbitPredicate component dart ↔
    dartComponentOfVertex system hflag (vertexOrbitOfDart system dart) = component
  rw [dartComponentOfVertex_dart]
  rfl

/-- One selected flag at every vertex orbit implies even local
vertex-orbit count in every generated component. -/
theorem even_componentVertices_of_oneHotFlags
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (selected : E → Prop)
    (hone : ∀ vertex : OrbitQuotient system.left,
      ∃ flag : {flag : E × Fin 2 //
        endpointFlagVertex
          (rowVertexSource system) (rowVertexTarget system) flag = vertex ∧
          selected flag.1},
        ∀ other, other = flag)
    (component : system.ComponentQuotient) :
    Even (orbitCount (system.componentLeft component)) := by
  let equiv := rowVertexComponentEquivDartComponent system hflag
  have hEven := even_card_endpointComponent_of_oneHotFlags
    (rowVertexSource system) (rowVertexTarget system) selected hone
      (equiv.symm component)
  rw [componentLeft_orbitCount_eq_vertexCard system hflag component]
  have hcard :
      Fintype.card {vertex : OrbitQuotient system.left //
        dartComponentOfVertex system hflag vertex = component} =
      (Finset.univ.filter (fun vertex : OrbitQuotient system.left =>
        endpointComponent (rowVertexSource system) (rowVertexTarget system)
          vertex = equiv.symm component)).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext vertex
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change equiv
      (endpointComponent (rowVertexSource system) (rowVertexTarget system)
        vertex) = component ↔
      endpointComponent (rowVertexSource system) (rowVertexTarget system)
        vertex = equiv.symm component
    exact Equiv.apply_eq_iff_eq_symm_apply equiv
  rw [hcard]
  exact hEven

/-- Every exact-one row selection on a row/flag rotation system gives
an orientation with odd count on every face, across all components. -/
theorem exists_oddFaceOrientation_of_oneHotFlags
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (selected : E → Prop)
    (hone : ∀ vertex : OrbitQuotient system.left,
      ∃ flag : {flag : E × Fin 2 //
        endpointFlagVertex
          (rowVertexSource system) (rowVertexTarget system) flag = vertex ∧
          selected flag.1},
        ∀ other, other = flag) :
    ∃ flip : E → ZMod 2,
      ∀ face : FaceOrbit system,
        orientedFaceParity system flip face = 1 := by
  exact exists_oddFaceOrientation_of_even_componentVertices
    system hflag
      (even_componentVertices_of_oneHotFlags system hflag selected hone)

end
end SymPlGH.Algorithm.Pfaffian
