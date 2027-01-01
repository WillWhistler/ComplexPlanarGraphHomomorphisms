module

public import SymPlGH.Problem.Matching.MatchingOddFaceOrientation
public import SymPlGH.Algorithm.Pfaffian.RowMatchingOddFaceOrientation

/-!
# Vertex orbits of the matching graph

The rotation orbits of the edge-row/flag presentation are precisely
the nonempty left rows of the original Holant code. This identifies
the abstract vertex-orbit matching condition with the actual exact-one
condition on left signatures.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

noncomputable section


/-- The edge-row/flag system's rotation orbits are the active left
vertex rows of the original matching code. -/
def rowVertexOrbitEquiv
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    OrbitQuotient (rowGraphSystem degrees weights code hcode).left ≃
      {vertex : Fin code.left.length //
        0 < (code.left.get vertex).ports.length} := by
  let graph := graphRotationSystem degrees weights code hcode
  let rows := rowGraphSystem degrees weights code hcode
  let iso := rowGraphSystemIsomorphism degrees weights code hcode
  let equiv := iso.pointEquiv.symm
  have hleft (point : Fin code.right.length × Fin 2) :
      equiv (rows.left point) = graph.left (equiv point) := by
    apply iso.pointEquiv.injective
    simpa [equiv, graph, rows] using
      (iso.left_commutes (equiv point)).symm
  exact
    (Quotient.congr equiv
      (fun first second => sameCycle_congr equiv hleft first second)).trans
      (rowOrbitEquiv code.left)

/-- A flag's vertex orbit maps to its actual left row index. -/
theorem rowVertexOrbitEquiv_flag_val
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) (flag : Fin 2) :
    (rowVertexOrbitEquiv degrees weights code hcode
      (vertexOrbitOfDart
        (rowGraphSystem degrees weights code hcode) (row, flag))).val =
      endpointVertex degrees weights code hcode row flag := by
  rfl

/-- The generic flag endpoint in the row-vertex graph is the rotation
orbit of that same flag. -/
theorem matching_rowVertexFlagOrbit
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (flag : Fin code.right.length × Fin 2) :
    endpointFlagVertex
      (rowVertexSource (rowGraphSystem degrees weights code hcode))
      (rowVertexTarget (rowGraphSystem degrees weights code hcode)) flag =
        vertexOrbitOfDart (rowGraphSystem degrees weights code hcode)
          flag := by
  rcases flag with ⟨row, flag⟩
  fin_cases flag <;> rfl

/-- An actual exact-one left assignment selects exactly one flag in
each rotation vertex orbit. -/
theorem matching_rowVertexOneHotFlags
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2)
    (hleft : LeftOneHot code
      (selectionAssignment degrees weights code hcode selection))
    (vertex : OrbitQuotient
      (rowGraphSystem degrees weights code hcode).left) :
    ∃ flag : {flag : Fin code.right.length × Fin 2 //
      endpointFlagVertex
        (rowVertexSource (rowGraphSystem degrees weights code hcode))
        (rowVertexTarget (rowGraphSystem degrees weights code hcode))
          flag = vertex ∧ selection flag.1 = 1},
      ∀ other, other = flag := by
  let system := rowGraphSystem degrees weights code hcode
  let equiv := rowVertexOrbitEquiv degrees weights code hcode
  have horbit (flag : Fin code.right.length × Fin 2) :
      endpointFlagVertex
        (rowVertexSource system) (rowVertexTarget system) flag = vertex ↔
      endpointVertex degrees weights code hcode flag.1 flag.2 =
        (equiv vertex).val := by
    rcases flag with ⟨row, flag⟩
    rw [matching_rowVertexFlagOrbit]
    constructor
    · intro heq
      have h := congrArg equiv heq
      have hval := congrArg Subtype.val h
      rw [rowVertexOrbitEquiv_flag_val] at hval
      exact hval
    · intro heq
      apply equiv.injective
      apply Subtype.ext
      rw [rowVertexOrbitEquiv_flag_val]
      exact heq
  have hcard :
      Fintype.card {flag : Fin code.right.length × Fin 2 //
        endpointFlagVertex
          (rowVertexSource system) (rowVertexTarget system) flag = vertex ∧
            selection flag.1 = 1} = 1 := by
    calc
      Fintype.card {flag : Fin code.right.length × Fin 2 //
          endpointFlagVertex
            (rowVertexSource system) (rowVertexTarget system) flag = vertex ∧
              selection flag.1 = 1} =
        Fintype.card {flag : Fin code.right.length × Fin 2 //
          endpointVertex degrees weights code hcode flag.1 flag.2 =
            (equiv vertex).val ∧ selection flag.1 = 1} := by
          apply Fintype.card_congr
          apply Equiv.subtypeEquivRight
          intro flag
          exact and_congr_left' (horbit flag)
      _ = 1 := selectedFlags_card_one_of_oneHot
        degrees weights code hcode selection (equiv vertex).val
          (hleft (code.left.get (equiv vertex).val)
            (List.get_mem code.left (equiv vertex).val))
  exact Fintype.card_eq_one_iff.mp hcard

end
end SymPlGH.Problem.Matching
