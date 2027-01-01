module

public import SymPlGH.Paper.Section14C8RawType
public import SymPlGH.Paper.Section14C8SideAlgebraEq
public import SymPlGH.Paper.Section14C8SideAlgebraRight

/-!
# The algebras of the sides of `C₈` at the route of a `C₈` datum

Section 14, the worked instance "The matrix `C₈` on two parallel edges", the paragraph on the algebras of the sides:
`𝒜_L = 𝒜_R = span{I, X, X², X³}`, with the parts `{x₁ = 0}`, `{x₁ = 1}`. The statements of `Section14C8SideAlgebraEq`
and `Section14C8SideAlgebraRight` assume finite type at the four-leg neutral contours; at an entrance of the route of
an even datum of finite raw type every contour has finitely many rays, so they hold at the code models of the
entrance:

* `sideAlgebra_eq_route`, `sideAlgebra_eq_right_route`, `classes_iff_part_route`: at every entrance of the route of a
  datum whose block reads `C₈`, with residue orders `2`, grades `0` and constant fields `1`, the algebra of the left
  side and that of the right side are `span{I, X, X², X³}`, and the bank classes of the left shore are the parts;
* `exists_c8_route_sideAlgebra`: such a datum with an entrance exists (`exists_c8_datum`), so that the statements are
  about actual objects.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.RouteC8

open SymPlGH.TwoSorted SymPlGH.Paper.ExamplesC8 SymPlGH.Record.Direct
open SymPlGH.TwoSorted.MarkedRectangularOperator (neutralChannelWord)

local notation "toC" => GaussianInt.toComplex

section Route

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {n : ℕ}
  {Cy : FramedCyclicPresentation D n} (E : EvenRouteEntrance D Cy)
  (hblock : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = toC (c8 x y))
  (hL2 : D.residuePalette.leftOrder = 2) (hR2 : D.residuePalette.rightOrder = 2)
  (gL : ∀ i, D.residuePalette.left_grade i = 0) (gR : ∀ i, D.residuePalette.right_grade i = 0)
  (fL : ∀ m x, D.presentation.leftFields.get m x = 1) (fR : ∀ m y, D.presentation.rightFields.get m y = 1)

include fL in
theorem fL_shift (i : Fin D.presentation.leftFields.length) (x : Fin 8) :
    D.presentation.field.complexEmbedding (D.presentation.leftFields.get i (x + 4)) =
      D.presentation.field.complexEmbedding (D.presentation.leftFields.get i x) := by
  rw [fL, fL]

include fR in
theorem fR_shift (i : Fin D.presentation.rightFields.length) (x : Fin 8) :
    D.presentation.field.complexEmbedding (D.presentation.rightFields.get i (x + 4)) =
      D.presentation.field.complexEmbedding (D.presentation.rightFields.get i x) := by
  rw [fR, fR]

include hblock hL2 hR2 gL gR fL fR in
/-- **The algebra of the left side at the route is `span{I, X, X², X³}`.** -/
theorem sideAlgebra_eq_route : E.L.codeAtoms.code = Submodule.span ℂ (Set.range XC) :=
  sideAlgebra_eq hL2 hR2 (fun i => by rw [gL]; exact ⟨0, rfl⟩) (fun i => by rw [gR]; exact ⟨0, rfl⟩)
    (fL_shift fL) (fR_shift fR) hblock (E.X.finite _ _) E.L

include hblock hL2 hR2 gL gR fL fR in
/-- **The algebra of the right side at the route is `span{I, X, X², X³}`.** -/
theorem sideAlgebra_eq_right_route : E.T.codeAtoms.code = Submodule.span ℂ (Set.range XC) :=
  sideAlgebra_eq_right hL2 hR2 (fun i => by rw [gL]; exact ⟨0, rfl⟩)
    (fun i => by rw [gR]; exact ⟨0, rfl⟩) (fL_shift fL) (fR_shift fR) (hblock := hblock) (E.X.finite _ _) E.T

include hblock hL2 hR2 gL gR fL fR in
/-- **The bank classes of the left shore at the route are the parts `{x₁ = 0}`, `{x₁ = 1}`.** -/
theorem classes_iff_part_route (i j : Fin 8) : E.DL.classes.r i j ↔ bitC i = bitC j :=
  classes_iff_part hL2 hR2 (fun i => by rw [gL]; exact ⟨0, rfl⟩) (fun i => by rw [gR]; exact ⟨0, rfl⟩)
    (fL_shift fL) (fR_shift fR) hblock E.L E.DL i j

end Route

/-- **A `C₈` datum with an entrance of its route at which the algebras of both sides are `span{I, X, X², X³}`** and
the bank classes of the left shore are the parts `{x₁ = 0}`, `{x₁ = 1}`. -/
theorem exists_c8_route_sideAlgebra :
    ∃ (P₀ : Presentation 8 8) (R₀ : ResiduePalette P₀) (D : FramedProductData P₀ R₀)
      (Cy : FramedCyclicPresentation D 4) (E : EvenRouteEntrance D Cy),
      (∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = toC (c8 x y)) ∧
      E.L.codeAtoms.code = Submodule.span ℂ (Set.range XC) ∧
      E.T.codeAtoms.code = Submodule.span ℂ (Set.range XC) ∧
      ∀ i j : Fin 8, E.DL.classes.r i j ↔ bitC i = bitC j := by
  obtain ⟨P₀, R₀, D, Cy, even, raw, roots, -, hblock, fL, fR, -, -, hL2, hR2, gL, gR⟩ := exists_c8_datum
  obtain ⟨-, ⟨E⟩⟩ := exists_evenRouteEntrance Cy even raw roots
  exact ⟨P₀, R₀, D, Cy, E, hblock, sideAlgebra_eq_route E hblock hL2 hR2 gL gR fL fR,
    sideAlgebra_eq_right_route E hblock hL2 hR2 gL gR fL fR, classes_iff_part_route E hblock hL2 hR2 gL gR fL fR⟩

end SymPlGH.Paper.RouteC8
