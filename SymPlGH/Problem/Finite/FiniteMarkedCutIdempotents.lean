module

public import SymPlGH.Problem.Marked.MarkedSerialPowerRays
public import SymPlGH.Core.OnePortGramProjection

/-!
# Finite support choices at a fixed marked cut

A complete encoder may have an arbitrarily long output word.
Its Gram returns to the same input cut. Finite raw type at that
cut bounds the idempotents across all such encoder outputs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH
open scoped Matrix

variable {l r a : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {word : Fin a → Bool} {current : Fin a → R.PortCurrent} {I : Type} [Fintype I] [DecidableEq I]
    (pins : I ↪ (Fin a → Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ)

/-- Idempotents read by actual returns on one word form a finite
set even when the returns are built from different internal words. -/
theorem finite_markedCutIdempotents
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    {Q : Matrix I I ℂ | IsIdempotentElem Q ∧
      ∃ G : MarkedRectangularOperator R word word current current,
        ∃ scale : ℂ, scale ≠ 0 ∧ (G.table.submatrix pins pins).map embed = scale • Q}.Finite := by
  let Cut := MarkedRectangularOperator R word word current current
  let read : ((Fin (a+a) → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] (I × I → P.field.K) :=
    { toFun := fun f ij => f (operatorContour (pins ij.2) (pins ij.1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let coefficients (G : Cut) := read G.gadget.tensor
  have finiteRead : (projectiveRay P.field.K '' Set.range coefficients).Finite :=
    ResidueBoundaryGadget.finite_linearRead_rays (fun G : Cut => G.gadget) read finite
  have embedded := finite_projectiveRays_coefficientMap embed (Set.range coefficients) finiteRead
  let assemble := (matrixFromEntries : (I × I → ℂ) ≃ₗ[ℂ] Matrix I I ℂ).toLinearMap
  let rays := Set.range fun G : Cut => projectiveRay ℂ ((G.table.submatrix pins pins).map embed)
  have finiteRays : rays.Finite := by
    apply (finite_projectiveRay_image ℂ assemble _ embedded).subset
    rintro _ ⟨G,rfl⟩
    exact ⟨assemble (embed ∘ coefficients G),⟨_,⟨coefficients G,Set.mem_range_self G,rfl⟩,rfl⟩,rfl⟩
  apply (finite_idempotents_of_finite_projectiveRays rays finiteRays).subset
  rintro Q ⟨idempotent,G,s,live,readG⟩
  refine ⟨idempotent,G,?_⟩
  change projectiveRay ℂ ((G.table.submatrix pins pins).map embed) = projectiveRay ℂ Q
  rw [readG,projectiveRay_smul_nonzero ℂ _ live]

end SymPlGH.TwoSorted.MarkedRectangularOperator
