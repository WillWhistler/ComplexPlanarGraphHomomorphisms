module

public import SymPlGH.Problem.Mixed.MixedTriangleProgram
public import SymPlGH.Problem.Balanced.BalancedClassFiniteQuery

/-!
# Exact single-query replacement of cyclic triangle tables

The source evaluates ternary tables on its ordered incidence ports.
Writing each ternary occurrence as a directed cycle preserves its
value. A common charge on the three sides of each occurrence and
zero charge on the old binary edges certify the output query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles.Code

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {b t : ℕ} {C K : Type} [Fintype C] [CommSemiring K]

/-- The cyclic table of a triangle label: the product of its three side matrices. -/
def cycleTable (M : Fin b → Matrix C C K) (labels : Fin t → Fin 3 → Fin b)
    (label : Fin t) (pins : Fin 3 → C) : K :=
  ∏ i, M (labels label i) (pins i) (pins (finRotate 3 i))

/-- The value of a triangle under a colouring. -/
def triangleValue (vertices : ℕ) (A : Fin t → (Fin 3 → C) → K)
    (σ : Fin vertices → C) (term : TriangleWord) : K :=
  if h : (∀ i, trianglePortIndex term i < vertices) ∧ triangleLabel term < t then
    A ⟨triangleLabel term,h.2⟩ (fun i => σ ⟨trianglePortIndex term i,h.1 i⟩)
  else 1

/-- The literal ordered binary and ternary partition sum. -/
def value (g : Code) (M : Fin b → Matrix C C K) (A : Fin t → (Fin 3 → C) → K) : K :=
  ∑ σ : Fin g.vertices → C, (g.binary.map (binaryValue g.vertices b M σ)).prod *
    (g.triangles.map (triangleValue g.vertices A σ)).prod

omit [Fintype C] in
private theorem expandedWord_value (M : Fin b → Matrix C C K)
    (labels : Fin t → Fin 3 → Fin b) {n : ℕ} (σ : Fin n → C)
    (term : TriangleWord)
    (h : (∀ i, trianglePortIndex term i < n) ∧ triangleLabel term < t) :
    ((expandedWord labels term).map (binaryValue n b M σ)).prod =
      triangleValue n (cycleTable M labels) σ term := by
  rw [triangleValue,dite_eq_left h,cycleTable,expandedWord,List.map_ofFn,List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply,expandedSide,lookup_sideTable labels i ⟨triangleLabel term,h.2⟩]
  exact dite_eq_left ⟨h.1 i,h.1 (finRotate 3 i),(labels ⟨triangleLabel term,h.2⟩ i).isLt⟩

end SymPlGH.MixedTriangles.Code

namespace SymPlGH.MixedTriangles.Code

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact

variable {b t dimension : ℕ} {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]

end SymPlGH.MixedTriangles.Code
