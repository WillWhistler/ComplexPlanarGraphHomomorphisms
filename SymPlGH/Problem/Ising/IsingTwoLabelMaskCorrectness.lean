module

public import SymPlGH.Problem.Ising.IsingTwoLabelMaskMachine

/-!
# Exact public edge-mask compilation

The mask compiler takes the public graph's ordinary source code and the
ordered Boolean mask. Its output is the same mixed code used by the
two-label Ising correctness and planarity theorems.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

/-- On a full ordered mask, the costed source code is exactly the
public two-label construction. -/
theorem twoLabelFromMaskCode_eq_public
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    twoLabelFromMaskCode
      (input.val.toPlanarHomCode, List.ofFn selected) =
      input.toTwoLabelIsingCode selected := by
  change (MixedCode.mk _ _ _) = MixedCode.mk _ _ _
  rw [MixedCode.mk.injEq]
  refine ⟨rfl, ?_, rfl⟩
  change (input.val.edges.zipIdx.map (fun item =>
    (item.1.1, (item.1.2,
      if (List.ofFn selected)[item.2]?.getD false then 1 else 0)))) =
    List.ofFn (fun edge : Fin input.val.edges.length =>
      ((input.val.edges.get edge).1,
        ((input.val.edges.get edge).2,
          if selected edge then 1 else 0)))
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    have hindex : index < input.val.edges.length := by
      simpa using hleft
    simp [List.getElem_map, List.getElem_zipIdx,
      List.getElem_ofFn, List.getElem?_ofFn, hindex]

end SymPlGH.GHStatement
