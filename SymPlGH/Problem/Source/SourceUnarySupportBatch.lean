module

public import SymPlGH.Problem.Source.SourceUnaryProductBatch
public import SymPlGH.Problem.Source.SourceLabelAliasBatch
public import PlanarHom.PrescribedDomainAliases

/-!
# Costed support indicator of a fixed unary

Product interpolation converts one available unary table to its
zero/nonzero indicator while retaining every binary label, every
other unary label and the vertex background. The construction works
over any fixed exact field; no order or conjugation is required.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.Complexity
open PlanarHom.ProductCompatibility
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K] [DecidableEq K]
variable {q dimension b u : ℕ}

/-- Replace a single unary label by its support indicator. -/
def supportUnaryTable (U : Fin u → Fin q → K) (selected : Fin u) :
    Fin u → Fin q → K :=
  fun label i =>
    if label = selected then
      if U selected i = 0 then 0 else 1
    else U label i

/-- The selected unary becomes its support indicator. -/
@[simp] theorem supportUnaryTable_selected
    (U : Fin u → Fin q → K) (selected : Fin u) (i : Fin q) :
    supportUnaryTable U selected selected i =
      (if U selected i = 0 then 0 else 1) := by
  simp [supportUnaryTable]

/-- Every nonzero source entry maps to one, so the unary support mask
preserves equal products of equal-length source words. -/
theorem supportUnary_hasProductMaps
    {I : Type} (A : I → K) :
    HasProductMaps A (fun i => if A i = 0 then 0 else 1) := by
  apply hasProductMaps_of_compatible
  intro xs ys _ hxs hys _
  have hp (zs : List I) (hz : ∀ i ∈ zs, A i ≠ 0) :
      (zs.map (fun i => if A i = 0 then (0 : K) else 1)).prod = 1 := by
    apply List.prod_eq_one
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    simp [hz i hi]
  rw [hp xs hxs, hp ys hys]

end PlanarHom.Complexity.MixedCode
