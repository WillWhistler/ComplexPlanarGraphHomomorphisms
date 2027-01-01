module

public import SymPlGH.Problem.HolographicLocal
public import SymPlGH.Bridge.Challenge.ChallengeVertex
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Independent row ports as global edge assignments

Each edge occurs once on each side of a well-formed bipartite code. The
proved row-port incidence equivalence therefore turns a choice of one
colour at every local row port into one global edge assignment. This
equivalence is the reindexing needed to factor products of transformed
signature sums over all rows on one side.
-/

@[expose] public section

namespace SymPlGH.Problem.Holographic

open SymPlGH.Statement
open SymPlGH.Bridge

variable {K : Type} [Field K] {d e : ℕ}

/-- Independent assignments to every port of every row are exactly edge
assignments when each edge occurs once on this side. -/
def sideAssignmentsEquiv
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1) :
    (∀ row : Fin rows.length,
      Fin (rows.get row).ports.length → Fin d) ≃
        (Fin e → Fin d) where
  toFun choices edge :=
    let position := (sidePortEquiv rows hcount).symm edge
    choices position.1 position.2
  invFun assignment row port :=
    assignment ((sidePortEquiv rows hcount) ⟨row, port⟩)
  left_inv choices := by
    funext row port
    change choices
      ((sidePortEquiv rows hcount).symm
        ((sidePortEquiv rows hcount) ⟨row, port⟩)).1
      ((sidePortEquiv rows hcount).symm
        ((sidePortEquiv rows hcount) ⟨row, port⟩)).2 =
        choices row port
    rw [Equiv.symm_apply_apply]
  right_inv assignment := by
    funext edge
    change assignment
      ((sidePortEquiv rows hcount)
        ((sidePortEquiv rows hcount).symm edge)) =
          assignment edge
    rw [Equiv.apply_symm_apply]

/-- When every edge occurs once on the side, the inverse side assignments equivalence gives at
    `(row, port)` the assignment's value on the edge at that port. -/
@[simp]
theorem sideAssignmentsEquiv_symm_apply
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (assignment : Fin e → Fin d)
    (row : Fin rows.length)
    (port : Fin (rows.get row).ports.length) :
    ((sideAssignmentsEquiv rows hcount).symm assignment) row port =
      assignment (edgeAt rows ⟨row, port⟩) :=
  rfl

/-- A product of independent row-local transformation sums is one sum
over global edge assignments. Isolated zero-port rows contribute their
local scalar without any special case. -/
theorem side_kernel_factorization
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (kernel : Fin d → Fin d → K)
    (weight : ∀ row : Fin rows.length,
      (Fin (rows.get row).ports.length → Fin d) → K)
    (output : Fin e → Fin d) :
    (∏ row : Fin rows.length,
      ∑ colour : Fin (rows.get row).ports.length → Fin d,
        weight row colour *
          ∏ port : Fin (rows.get row).ports.length,
            kernel (colour port)
              (output (edgeAt rows ⟨row, port⟩))) =
      ∑ assignment : Fin e → Fin d,
        (∏ row : Fin rows.length,
          weight row (fun port =>
            assignment (edgeAt rows ⟨row, port⟩))) *
          ∏ edge : Fin e,
            kernel (assignment edge) (output edge) := by
  classical
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (sideAssignmentsEquiv rows hcount)
  intro choices
  let assignment := (sideAssignmentsEquiv rows hcount) choices
  have hlocal (row : Fin rows.length)
      (port : Fin (rows.get row).ports.length) :
      choices row port =
        assignment (edgeAt rows ⟨row, port⟩) := by
    have h := congrArg (fun choices => choices row port)
      ((sideAssignmentsEquiv rows hcount).symm_apply_apply choices)
    rw [sideAssignmentsEquiv_symm_apply] at h
    exact h.symm
  change (∏ row : Fin rows.length,
      weight row (choices row) *
        ∏ port : Fin (rows.get row).ports.length,
          kernel (choices row port)
            (output (edgeAt rows ⟨row, port⟩))) =
      (∏ row : Fin rows.length,
        weight row (fun port =>
          assignment (edgeAt rows ⟨row, port⟩))) *
        ∏ edge : Fin e,
          kernel (assignment edge) (output edge)
  rw [Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro row _
    congr 1
    funext port
    exact hlocal row port
  · calc
      (∏ row : Fin rows.length,
        ∏ port : Fin (rows.get row).ports.length,
          kernel (choices row port)
            (output (edgeAt rows ⟨row, port⟩))) =
          ∏ position : RowPort rows,
            kernel (choices position.1 position.2)
              (output (edgeAt rows position)) := by
        rw [Fintype.prod_sigma]
      _ = ∏ edge : Fin e,
            kernel (assignment edge) (output edge) := by
        apply Fintype.prod_equiv (sidePortEquiv rows hcount)
        intro position
        change kernel (choices position.1 position.2)
            (output (edgeAt rows position)) =
          kernel (assignment (edgeAt rows position))
            (output (edgeAt rows position))
        rw [hlocal]

end SymPlGH.Problem.Holographic
