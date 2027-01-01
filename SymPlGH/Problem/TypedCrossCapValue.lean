module

public import SymPlGH.Problem.Actual.ActualNeutralSchurUnary
public import SymPlGH.Problem.Source.SourceSchurCapGramWitness
public import PlanarHom.RootedSinglePendant

/-!
# The two rooted caps of an oriented cross table

The pendant with root on the first shore gives a row sum. Its
edge-reversed drawing has the root on the second shore and gives
a column sum. Both use the same ordered label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.PrescribedDomains SymPlGH.TypedPendant SymPlGH
open scoped Classical BigOperators

/-- The root of a cross cap on each side. -/
def crossCapRoot : Bool → Fin 2
  | false => 0
  | true => 1

/-- The single pendant edge, reversed for the right cap. -/
def crossCapGraph (onRight : Bool) : MultiGraph (Unit ⊕ Fin 1) (Fin 1) :=
  if onRight then RootedGraph.singlePendant.reverse else RootedGraph.singlePendant

/-- The cross cap graph is planar. -/
theorem crossCapGraph_planar (onRight : Bool) : (crossCapGraph onRight).Planar := by
  cases onRight
  · exact RootedGraph.singlePendant_planar
  · exact RootedGraph.singlePendant_planar.reverse

/-- The cross cap edge starts at domain 0. -/
theorem crossCapGraph_src (onRight : Bool) (e : Fin 1) :
    Sum.elim (fun _ => crossCapRoot onRight) (fun _ => crossCapRoot (!onRight))
      ((crossCapGraph onRight).src e) = 0 := by cases onRight <;> rfl

/-- The cross cap edge ends at domain 1. -/
theorem crossCapGraph_dst (onRight : Bool) (e : Fin 1) :
    Sum.elim (fun _ => crossCapRoot onRight) (fun _ => crossCapRoot (!onRight))
      ((crossCapGraph onRight).dst e) = 1 := by cases onRight <;> rfl

variable {q b : ℕ} {K : Type} [Field K]

/-- The value of a cross cap: the row or column sum of `N` over the domain of the other side. -/
def crossCapSum (D : Fin 2 → Set (Fin q)) (N : Matrix (Fin q) (Fin q) K)
    (onRight : Bool) (a : Fin q) : K :=
  match onRight with
  | false => ∑ j : D 1, N a j.val
  | true => ∑ i : D 0, N i.val a

/-- The rooted domain unary of the cross cap graph is the cross cap sum of the label's matrix. -/
theorem rootedDomainUnary_crossCapGraph (D : Fin 2 → Set (Fin q))
    (M : Fin b → Matrix (Fin q) (Fin q) K) (label : Fin b) (onRight : Bool) (a : Fin q) :
    rootedDomainUnary (crossCapGraph onRight) (fun _ => label) (fun _ => crossCapRoot (!onRight)) M D a =
      crossCapSum D (M label) onRight a := by
  let table (j : Fin q) : K := if onRight then M label j a else M label a j
  calc
    _ = ∑ j : Fin q, indicator (D (crossCapRoot (!onRight))) j * table j := by
      unfold rootedDomainUnary
      apply Finset.sum_equiv (Equiv.funUnique (Fin 1) (Fin q))
      · simp
      · intro η _
        cases onRight <;>
          simp [crossCapGraph, crossCapRoot, RootedGraph.singlePendant, MultiGraph.reverse, table]
    _ = _ := by
      rw [sum_indicator_domain]
      cases onRight <;> rfl

end SymPlGH.TwoSorted
