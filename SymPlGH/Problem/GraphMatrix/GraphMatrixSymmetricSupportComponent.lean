module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRectangularSupportBlock

/-!
# Connected support components of symmetric matrices

The graph support uses one copy of the state set, while a rectangular
support block uses separate row and column copies. Every vertex reached
in the doubled support also lies in the one-copy component.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

/-- Nonzero adjacency on the one-copy state set. -/
def SymmetricSupportAdj
    {d : ℕ} {R : Type*} [Zero R]
    (B : Fin d → Fin d → R) (i j : Fin d) : Prop :=
  B i j ≠ 0

/-- The principal one-copy support component of a root state. -/
def symmetricSupportComponent
    {d : ℕ} {R : Type*} [Zero R]
    (B : Fin d → Fin d → R) (root : Fin d) : Set (Fin d) :=
  {i | Relation.ReflTransGen (SymmetricSupportAdj B) root i}

/-- `symmetricSupportComponent B root` is finite. -/
noncomputable instance symmetricSupportComponent_fintype
    {d : ℕ} {R : Type*} [Zero R]
    (B : Fin d → Fin d → R) (root : Fin d) :
    Fintype (symmetricSupportComponent B root) :=
  Fintype.ofFinite _

/-- Every selected component contains its root, including an isolated
zero state. Later rank statements separately require an incident edge. -/
theorem symmetricSupportComponent_root
    {d : ℕ} {R : Type*} [Zero R]
    (B : Fin d → Fin d → R) (root : Fin d) :
    root ∈ symmetricSupportComponent B root :=
  Relation.ReflTransGen.refl

/-- Symmetry of the table makes the support relation symmetric. -/
theorem symmetricSupportAdj_symmetric
    {d : ℕ} {R : Type*} [Zero R]
    (B : Fin d → Fin d → R)
    (hB : ∀ i j, B i j = B j i) :
    Std.Symm (SymmetricSupportAdj B) := by
  constructor
  intro i j hij
  rw [SymmetricSupportAdj, ← hB i j]
  exact hij

/-- Every two vertices in a symmetric support component are connected
by a support path. -/
theorem symmetricSupportComponent_connected
    {d : ℕ} {R : Type*} [Zero R]
    (B : Fin d → Fin d → R)
    (hB : ∀ i j, B i j = B j i)
    (root : Fin d)
    (i j : symmetricSupportComponent B root) :
    Relation.ReflTransGen (SymmetricSupportAdj B) i.val j.val := by
  letI : Std.Symm (SymmetricSupportAdj B) :=
    symmetricSupportAdj_symmetric B hB
  exact (symm i.property).trans j.property

/-- A two-colouring of the selected one-copy component, expressed
without an assumption about other components of the table. -/
def IsBipartiteSymmetricSupportComponent
    {d : ℕ} {R : Type*} [Zero R]
    (B : Fin d → Fin d → R) (root : Fin d) : Prop :=
  ∃ colour : Fin d → Bool,
    ∀ i j, i ∈ symmetricSupportComponent B root →
      j ∈ symmetricSupportComponent B root →
      B i j ≠ 0 → colour i ≠ colour j

end SymPlGH.Problem.GraphMatrix
