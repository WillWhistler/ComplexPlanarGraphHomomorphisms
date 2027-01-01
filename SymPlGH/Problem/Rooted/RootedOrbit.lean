module

public import SymPlGH.Problem.Degree.DegreeWeighted
public import SymPlGH.Statement.ConnectedBipartiteSides

/-!
# Rooted GH values and finite orbit witnesses

The construction uses rooted planar instances to distinguish colour
orbits. For a fixed matrix there are at most `q²` selected rooted
instances that separate every two different orbit classes: choose one
witness for each ordered colour pair that is not orbit-equivalent.
The witnesses are fixed with the matrix, not part of an input graph.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- The value with one specified vertex forced to one colour. -/
noncomputable def rootedValueAt {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput)
    (root : Fin input.val.vertices) (colour : Fin q) : P.field.K := by
  classical
  let G := input.val.toGraph (Classical.choose input.property)
  exact ∑ assignment : Fin input.val.vertices → Fin q,
    if assignment root = colour then
      ∏ edge : Fin input.val.edges.length,
        P.interaction.table
          (assignment (G.src edge)) (assignment (G.dst edge))
    else 0

/-- Summing the rooted values over all root colours restores the
ordinary GH value, including loops and isolated vertices. -/
theorem sum_rootedValueAt_eq_value {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput)
    (root : Fin input.val.vertices) :
    (∑ colour : Fin q, rootedValueAt P input root colour) =
      value P input := by
  classical
  unfold rootedValueAt value
  let G := input.val.toGraph (Classical.choose input.property)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro assignment _
  simp

/-- A rooted connected plane multigraph. The root makes the vertex
set nonempty; the drawing and connectedness remain proof data. -/
structure RootedConnectedInput where
  graph : PlaneGraphInput
  root : Fin graph.val.vertices
  connected : (graph.val.toGraph
    (Classical.choose graph.property)).Preconnected

/-- Two colours are orbit equivalent when every rooted connected planar input has the same rooted
    value at both. -/
def OrbitEquivalent {q : ℕ} (P : Presentation q)
    (a b : Fin q) : Prop :=
  ∀ input : RootedConnectedInput,
    rootedValueAt P input.graph input.root a =
      rootedValueAt P input.graph input.root b

/-- Orbit equivalence is reflexive. -/
theorem orbitEquivalent_refl {q : ℕ} (P : Presentation q)
    (a : Fin q) : OrbitEquivalent P a a :=
  fun _ => rfl

/-- Orbit equivalence is symmetric. -/
theorem orbitEquivalent_symm {q : ℕ} (P : Presentation q)
    {a b : Fin q} (h : OrbitEquivalent P a b) :
    OrbitEquivalent P b a :=
  fun input => (h input).symm

/-- Orbit equivalence is transitive. -/
theorem orbitEquivalent_trans {q : ℕ} (P : Presentation q)
    {a b c : Fin q}
    (hab : OrbitEquivalent P a b)
    (hbc : OrbitEquivalent P b c) :
    OrbitEquivalent P a c :=
  fun input => (hab input).trans (hbc input)

/-- The orbit equivalence on colours. -/
def orbitSetoid {q : ℕ} (P : Presentation q) : Setoid (Fin q) where
  r := OrbitEquivalent P
  iseqv := ⟨orbitEquivalent_refl P,
    orbitEquivalent_symm P, orbitEquivalent_trans P⟩

/-- The orbit classes of colours. -/
def OrbitClass {q : ℕ} (P : Presentation q) : Type :=
  Quotient (orbitSetoid P)

/-- `OrbitClass P` is finite. -/
noncomputable instance orbitClassFintype {q : ℕ}
    (P : Presentation q) : Fintype (OrbitClass P) := by
  classical
  exact Quotient.fintype (orbitSetoid P)

/-- The orbit class of a colour. -/
def orbitClassOf {q : ℕ} (P : Presentation q)
    (a : Fin q) : OrbitClass P :=
  Quotient.mk (orbitSetoid P) a

/-- Two colours have the same orbit class exactly when they are orbit equivalent. -/
theorem orbitClassOf_eq_iff {q : ℕ} (P : Presentation q)
    (a b : Fin q) :
    orbitClassOf P a = orbitClassOf P b ↔
      OrbitEquivalent P a b := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound h

/-- Any pair of colours in different orbit classes is separated by
some rooted connected plane instance. -/
theorem exists_rootedOrbitWitness {q : ℕ}
    (P : Presentation q) (a b : Fin q)
    (h : ¬ OrbitEquivalent P a b) :
    ∃ input : RootedConnectedInput,
      rootedValueAt P input.graph input.root a ≠
        rootedValueAt P input.graph input.root b := by
  by_contra hnone
  apply h
  intro input
  by_contra hneq
  exact hnone ⟨input, hneq⟩

/-- Select one fixed witness for a distinguishable ordered colour
pair. The finite family of all pairs has at most `q²` entries. -/
noncomputable def rootedOrbitWitness {q : ℕ}
    (P : Presentation q) (a b : Fin q)
    (h : ¬ OrbitEquivalent P a b) : RootedConnectedInput :=
  Classical.choose (exists_rootedOrbitWitness P a b h)

/-- The orbit witness separates two inequivalent colours. -/
theorem rootedOrbitWitness_separates {q : ℕ}
    (P : Presentation q) (a b : Fin q)
    (h : ¬ OrbitEquivalent P a b) :
    rootedValueAt P (rootedOrbitWitness P a b h).graph
        (rootedOrbitWitness P a b h).root a ≠
      rootedValueAt P (rootedOrbitWitness P a b h).graph
        (rootedOrbitWitness P a b h).root b :=
  Classical.choose_spec (exists_rootedOrbitWitness P a b h)

/-- One coordinate of a fixed `q × q` orbit-separating profile.
Equivalent index pairs contribute zero; inequivalent pairs use their
selected rooted witness. -/
noncomputable def orbitCoordinate {q : ℕ}
    (P : Presentation q) (pair : Fin q × Fin q)
    (colour : Fin q) : P.field.K := by
  classical
  exact if h : OrbitEquivalent P pair.1 pair.2 then 0
    else rootedValueAt P (rootedOrbitWitness P pair.1 pair.2 h).graph
      (rootedOrbitWitness P pair.1 pair.2 h).root colour

/-- Orbit equivalent colours have the same orbit coordinate at every pair. -/
theorem orbitCoordinate_eq_of_equivalent {q : ℕ}
    (P : Presentation q) (pair : Fin q × Fin q)
    {a b : Fin q} (hab : OrbitEquivalent P a b) :
    orbitCoordinate P pair a = orbitCoordinate P pair b := by
  classical
  unfold orbitCoordinate
  split_ifs with h
  · rfl
  · exact hab (rootedOrbitWitness P pair.1 pair.2 h)

/-- The orbit coordinate at `(a, b)` separates colours that are not orbit equivalent. -/
theorem orbitCoordinate_separates {q : ℕ}
    (P : Presentation q) (a b : Fin q)
    (h : ¬ OrbitEquivalent P a b) :
    orbitCoordinate P (a, b) a ≠
      orbitCoordinate P (a, b) b := by
  simpa only [orbitCoordinate, dite_eq_right h] using
    rootedOrbitWitness_separates P a b h

end SymPlGH.GHStatement
