module

public import SymPlGH.Problem.Matching.MatchingIncidence

/-!
# A right flag and its shared left row

The matching graph endpoint is determined by the unique left row that
contains its physical incidence edge.  This statement is independent
of any source graph or scalar weight.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open scoped Classical

/-- Edges sharing a port share the corresponding endpoint. -/
theorem matchingEndpoint_eq_of_sharedPort
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) (flag : Fin 2)
    (vertex : Fin code.left.length)
    (hshared : (code.right.get row).ports.get
      ⟨flag.val, by
        rw [rightRow_arity_two degrees weights code hcode row]
        exact flag.isLt⟩ ∈
      (code.left.get vertex).ports) :
    endpointVertex degrees weights code hcode row flag = vertex := by
  obtain ⟨port, hport⟩ := List.mem_iff_get.mp hshared
  let left : RowPort code.left := ⟨vertex, port⟩
  let right : RowPort code.right :=
    rightFlagPortEquiv degrees weights code hcode (row, flag)
  have hright : right =
      ⟨row, ⟨flag.val, by
        rw [rightRow_arity_two degrees weights code hcode row]
        exact flag.isLt⟩⟩ := by
    rfl
  have hedge : edgeAt code.left left = edgeAt code.right right := by
    change (code.left.get vertex).ports.get port =
      (code.right.get right.1).ports.get right.2
    rw [hright]
    exact hport
  have hflag : leftPortFlagEquiv degrees weights code hcode left =
      (row, flag) := by
    change (rightFlagPortEquiv degrees weights code hcode).symm
      ((sidePortEquiv code.right hcode.2.2.2).symm
        ((sidePortEquiv code.left hcode.2.2.1) left)) = (row, flag)
    have hside : (sidePortEquiv code.left hcode.2.2.1) left =
        (sidePortEquiv code.right hcode.2.2.2) right := hedge
    rw [hside]
    simp [right]
  have h := endpointVertex_of_leftPort degrees weights code hcode left
  rw [hflag] at h
  exact h

end SymPlGH.Bridge
