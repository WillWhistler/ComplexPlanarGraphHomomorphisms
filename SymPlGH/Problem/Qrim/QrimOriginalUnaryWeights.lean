module

public import PlanarHom.EdgeGadgetTemplateGeometry
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Group original unary occurrences at their literal old sites

The grouping is a proof about the same label and endpoint word,
including duplicate unary factors at a single vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity
open scoped Classical BigOperators

variable {X K : Type} [CommSemiring K] {b d : ℕ} (g : MixedCode) (valid : g.Valid b d)

/-- The vertex factor for the tagged palette keeps exactly the
old unary occurrences addressed at that site. -/
def qrimOriginalUnaryWeight (U : Fin d → X → K) (v : Fin g.vertices) (c : X) : K :=
  ∏ j : Fin g.unaries.length,
    if g.unaries[j.val].1 = v.val
    then U ⟨g.unaries[j.val].2,(valid.2 _ (List.getElem_mem j.isLt)).2⟩ c
    else 1

theorem qrim_original_unary_product (U : Fin d → X → K) (a : Fin g.vertices → X) :
    (g.unaries.map (MixedCode.unaryValue g.vertices d U a)).prod =
      ∏ v, qrimOriginalUnaryWeight g valid U v (a v) := by
  have fits (j : Fin g.unaries.length) := valid.2 _ (List.getElem_mem j.isLt)
  let site (j : Fin g.unaries.length) : Fin g.vertices := ⟨g.unaries[j.val].1,(fits j).1⟩
  let label (j : Fin g.unaries.length) : Fin d := ⟨g.unaries[j.val].2,(fits j).2⟩
  rw [← List.ofFn_getElem (xs := g.unaries),List.map_ofFn,List.prod_ofFn]
  unfold qrimOriginalUnaryWeight
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  have rewriteAt (v : Fin g.vertices) :
      (if g.unaries[j.val].1 = v.val then U (label j) (a v) else 1) =
      (if site j = v then U (label j) (a v) else 1) := by
    simp [Fin.ext_iff,site]
  change MixedCode.unaryValue g.vertices d U a g.unaries[j.val] = _
  rw [MixedCode.unaryValue,dite_eq_left (fits j)]
  change U (label j) (a (site j)) =
    ∏ v, if g.unaries[j.val].1 = v.val then U (label j) (a v) else 1
  simp_rw [rewriteAt]
  exact (Fintype.prod_ite_eq (site j) (fun v => U (label j) (a v))).symm

end SymPlGH.TwoSorted
