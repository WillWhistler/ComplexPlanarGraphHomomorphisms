module

public import SymPlGH.Problem.ConstantDomainClassPalette
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch

/-!
# Collapsing a paid grid palette to one shore

With one copy of each grid site per component and physical twin
slot, the width of each grid fibre is the same known integer.
The prescribed-domain palette query removes that many colour choices
at every vertex and preserves the entire embedded input graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Classical

/-- A grid-site fibre has one index for a support component and
one index for a twin inside that component. -/
def gridSiteFibreEquiv {X A I : Type} {width : ℕ}
    (C : X ≃ A × (Fin width × I)) (site : I) :
    {x : X // (C x).2.2 = site} ≃ A × Fin width where
  toFun x := ((C x.val).1,(C x.val).2.1)
  invFun p := ⟨C.symm (p.1,p.2,site),by rw [Equiv.apply_symm_apply]⟩
  left_inv x := by
    apply Subtype.ext
    change C.symm ((C x.val).1,(C x.val).2.1,site) = x.val
    apply C.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (Prod.ext rfl x.property.symm)
  right_inv p := by
    change ((C (C.symm (p.1,p.2,site))).1,(C (C.symm (p.1,p.2,site))).2.1) = p
    rw [Equiv.apply_symm_apply]

/-- The colours above a grid site number the size of the first factor times the width. -/
theorem gridSiteFibre_card {X A I : Type} [Fintype A] {width : ℕ}
    (C : X ≃ A × (Fin width × I)) (site : I) :
    Nat.card {x : X // (C x).2.2 = site} = Fintype.card A * width := by
  rw [Nat.card_congr (gridSiteFibreEquiv C site),Nat.card_prod,
    Nat.card_eq_fintype_card,Nat.card_fin]

end SymPlGH.TwoSorted
