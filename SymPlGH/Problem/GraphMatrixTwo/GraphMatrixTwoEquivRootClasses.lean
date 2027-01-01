module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivNumberedGraphValue
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentCompactSemantics
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentLocalRenumber

/-!
# Canonical component roots as equality-class identifiers

The source-paid component machinery already computes the least root
of every equality component. The quotient by root equality is exactly
the list of fixed roots. This bridges the finite class-graph proof to
the physical root rows used by the public graph writer.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

variable {n : ℕ}

/-- Two variables belong to the same equality class precisely when
the executable undirected component algorithm gives the same root. -/
def componentRootSetoid
    (edges : List (Fin n × Fin n)) : Setoid (Fin n) where
  r u v := edgeComponentRoot edges u = edgeComponentRoot edges v
  iseqv := by
    constructor
    · intro _
      rfl
    · intro _ _ h
      exact h.symm
    · intro _ _ _ h₁ h₂
      exact h₁.trans h₂

/-- A quotient class is the fixed root of that component. -/
noncomputable def quotientFixedRootEquiv
    (edges : List (Fin n × Fin n)) :
    Quotient (componentRootSetoid edges) ≃
      {root : Fin n // root ∈ fixedComponentRoots edges} where
  toFun := fun q => Quotient.liftOn q
    (fun v => (⟨edgeComponentRoot edges v,
      (mem_fixedComponentRoots_iff edges _).mpr
        (edgeComponentRoot_active edges v)⟩ :
        {root : Fin n // root ∈ fixedComponentRoots edges}))
    (by
      intro u v huv
      apply Subtype.ext
      exact huv)
  invFun := fun root => Quotient.mk (componentRootSetoid edges) root.1
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro v
    apply Quotient.sound
    exact edgeComponentRoot_idempotent edges v
  right_inv := by
    intro root
    apply Subtype.ext
    have hroot : edgeComponentRoot edges root.1 = root.1 := by
      simpa [fixedComponentRoots] using root.2
    exact hroot

/-- The physical fixed-root list numbers quotient classes without
duplicates, in the same order as the source variables. -/
noncomputable def quotientFixedRootFinEquiv
    (edges : List (Fin n × Fin n)) :
    Quotient (componentRootSetoid edges) ≃
      Fin (fixedComponentRoots edges).length :=
  (quotientFixedRootEquiv edges).trans
    (List.Nodup.getEquiv
      (fixedComponentRoots edges)
      (fixedComponentRoots_nodup edges)).symm

/-- The concrete numeric class ID is the position of the canonical
root in the physically printable fixed-root list. -/
def componentRootIndex
    (edges : List (Fin n × Fin n)) (vertex : Fin n) :
    Fin (fixedComponentRoots edges).length :=
  ⟨(fixedComponentRoots edges).idxOf
      (edgeComponentRoot edges vertex),
    List.idxOf_lt_length_iff.mpr
      ((mem_fixedComponentRoots_iff edges _).mpr
        (edgeComponentRoot_active edges vertex))⟩

/-- The quotient numbering has the same numeric ID as the concrete
root-list index. -/
theorem quotientFixedRootFinEquiv_apply_mk
    (edges : List (Fin n × Fin n)) (vertex : Fin n) :
    quotientFixedRootFinEquiv edges
        (Quotient.mk (componentRootSetoid edges) vertex) =
      componentRootIndex edges vertex := by
  apply Fin.ext
  simp [quotientFixedRootFinEquiv, quotientFixedRootEquiv,
    componentRootIndex]

/-- The separate physical root lists form one bipartite numbered
vertex set. -/
noncomputable def twoRootVertexEquivFin
    (first second : List (Fin n × Fin n)) :
    (Quotient (componentRootSetoid first) ⊕
      Quotient (componentRootSetoid second)) ≃
      Fin ((fixedComponentRoots first).length +
        (fixedComponentRoots second).length) :=
  (Equiv.sumCongr (quotientFixedRootFinEquiv first)
    (quotientFixedRootFinEquiv second)).trans finSumFinEquiv

/-- Left root classes are numbered first. -/
@[simp] theorem twoRootVertexEquivFin_left
    (first second : List (Fin n × Fin n)) (v : Fin n) :
    twoRootVertexEquivFin first second
        (.inl (Quotient.mk (componentRootSetoid first) v)) =
      Fin.castAdd (fixedComponentRoots second).length
        (componentRootIndex first v) := by
  simp [twoRootVertexEquivFin,
    quotientFixedRootFinEquiv_apply_mk]

/-- Right root classes are numbered after the left ones. -/
@[simp] theorem twoRootVertexEquivFin_right
    (first second : List (Fin n × Fin n)) (v : Fin n) :
    twoRootVertexEquivFin first second
        (.inr (Quotient.mk (componentRootSetoid second) v)) =
      Fin.natAdd (fixedComponentRoots first).length
        (componentRootIndex second v) := by
  simp [twoRootVertexEquivFin,
    quotientFixedRootFinEquiv_apply_mk]

/-- This ordered edge list is computable from the two component-root
rows. It retains every source variable occurrence, including loops
inside either equality family and repeated constraints. -/
def twoRootPhysicalEdges
    (first second : List (Fin n × Fin n)) :
    List (Fin ((fixedComponentRoots first).length +
        (fixedComponentRoots second).length) ×
      Fin ((fixedComponentRoots first).length +
        (fixedComponentRoots second).length)) :=
  List.ofFn fun v : Fin n =>
    (Fin.castAdd (fixedComponentRoots second).length
        (componentRootIndex first v),
      Fin.natAdd (fixedComponentRoots first).length
        (componentRootIndex second v))

/-- There are `n` physical edges. -/
@[simp] theorem twoRootPhysicalEdges_length
    (first second : List (Fin n × Fin n)) :
    (twoRootPhysicalEdges first second).length = n := by
  simp [twoRootPhysicalEdges]

end SymPlGH.Problem.GraphMatrix
