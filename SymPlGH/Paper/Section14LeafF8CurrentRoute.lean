module

public import SymPlGH.Paper.Section14LeafF8Current
public import SymPlGH.Paper.Section14LeafF8SideAlgebraEq
public import SymPlGH.Paper.Section14LeafF8Route

/-!
# The current `T` at the entrance of the route of an `F₈` datum

The statements of `Section14LeafF8SideAlgebra` and `Section14LeafF8Current` at the uniform code model `L` of the left
shore and its bank data `DL` at an entrance of the route of an even datum whose matrix is `F₈`, with framed orders `2`
(the weight is `1` at the even degree classes and `0` at the odd ones):

* `translations_le_code_route`: the algebra of the left side contains `X^{2k}` for every `k`;
* `sideAlgebra_eq_route`, `classes_iff_parity_route`: with fields `1` and even grades, the algebra of the left side is
  `span{I, X², X⁴, X⁶}` and the bank classes of the left shore are the parity classes;
* `exists_label_reaching_pieces_route`: a placed based current with representative `T` (the permutation matrix of
  `x ↦ 3x`) and a bank label whose chart reaches `T` and its two pieces `T (1 ± X⁴)/2`;
* `exists_leafF8_route_orders`: such a datum exists (the framed datum of `F₈` has framed orders `2`), so that the
  statements are about actual objects.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH
open scoped Matrix

section Route

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {n : ℕ}
  {Cy : FramedCyclicPresentation D n} (E : EvenRouteEntrance D Cy)
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))
  (hL : D.residuePalette.leftOrder ∣ 2) (hR : D.residuePalette.rightOrder ∣ 2)

include fourier hL hR in
/-- **The algebra of the left side contains `span{I, X², X⁴, X⁶}`** at every entrance of the route of an `F₈`
datum. -/
theorem translations_le_code_route : Submodule.span ℂ (Set.range X2) ≤ E.L.codeAtoms.code :=
  translations_le_code D.residuePalette hL hR fourier E.DL.finiteHost E.L

include fourier hL hR in
/-- **The current `T` and a bank label reaching its pieces** at every entrance of the route of an `F₈` datum: a
placed based current of the left shore with representative `T`, and for its bank label the carried chart of the
selected placement, an isometry whose range contains `T`, `T (1 + X⁴)/2` and `T (1 - X⁴)/2`. -/
theorem exists_label_reaching_pieces_route :
    ∃ M : NativeBasedCurrentPlacement E.L E.DL.root E.DL.classes, M.representative = matT ∧
      (E.L.carriedAtomProbeChart (ActualCurrentBank.label M).selected.representative E.DL.root)ᴴ *
          E.L.carriedAtomProbeChart (ActualCurrentBank.label M).selected.representative E.DL.root = 1 ∧
      (∃ y, E.L.carriedAtomProbeChart (ActualCurrentBank.label M).selected.representative E.DL.root *ᵥ y =
          fun p => matT p.1 p.2) ∧
      ∀ s : Bool, ∃ y, E.L.carriedAtomProbeChart (ActualCurrentBank.label M).selected.representative E.DL.root *ᵥ y =
        fun p => piece s p.1 p.2 :=
  exists_label_reaching_pieces hL hR fourier E.L E.DL

variable (hL2 : D.residuePalette.leftOrder = 2) (hR2 : D.residuePalette.rightOrder = 2)
  (gL : ∀ i, Even (D.residuePalette.left_grade i)) (gR : ∀ i, Even (D.residuePalette.right_grade i))
  (oneL : ∀ m x, D.presentation.leftFields.get m x = 1) (oneR : ∀ m y, D.presentation.rightFields.get m y = 1)

include fourier hL2 hR2 gL gR oneL oneR in
/-- **The algebra of the left side is `span{I, X², X⁴, X⁶}`** at every entrance of the route of an `F₈` datum with
fields `1`, even grades and framed orders `2`. -/
theorem sideAlgebra_eq_route : E.L.codeAtoms.code = Submodule.span ℂ (Set.range X2) :=
  sideAlgebra_eq hL2 hR2 gL gR (fun i x => by rw [oneL, oneL]) (fun i x => by rw [oneR, oneR]) fourier
    E.DL.finiteHost E.L

include fourier hL2 hR2 gL gR oneL oneR in
/-- **The bank classes of the left shore are the parity classes** at every entrance of the route of such a datum. -/
theorem classes_iff_parity_route (i j : Fin 8) : E.DL.classes.r i j ↔ bit8 i = bit8 j :=
  classes_iff_parity hL2 hR2 gL gR (fun i x => by rw [oneL, oneL]) (fun i x => by rw [oneR, oneR]) fourier
    E.L E.DL i j

end Route

/-- **The statements are about actual objects**: an even datum whose matrix is `F₈`, with framed orders `2`, fields
`1` of grade `0`, an entrance of its route, and the carrier `W^{(3)}` exist. -/
theorem exists_leafF8_route_orders :
    ∃ (P₀ : Presentation 8 8) (R₀ : ResiduePalette P₀) (D : FramedProductData P₀ R₀)
      (Cy : FramedCyclicPresentation D 8),
      (∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val)) ∧
      D.residuePalette.leftOrder = 2 ∧ D.residuePalette.rightOrder = 2 ∧
      (∀ m, D.residuePalette.left_grade m = 0) ∧ (∀ m, D.residuePalette.right_grade m = 0) ∧
      (∀ m x, D.presentation.leftFields.get m x = 1) ∧ (∀ m y, D.presentation.rightFields.get m y = 1) ∧
      Nonempty (EvenRouteEntrance D Cy) ∧
      ∃ tag : RightCarryLabel Cy.tagPeriod 8, tag.power.val = 1 ∧ tag.start.val.val = 3 ∧ tag.finish.val.val = 1 := by
  obtain ⟨F, z, hz, conj, roots⟩ := SymPlGH.Paper.LeafF8Datum.exists_fourierEight_field
  obtain ⟨Cy, hper, raw⟩ := SymPlGH.Paper.LeafF8Datum.exists_cyclic hz
  refine ⟨_, _, SymPlGH.Paper.LeafF8Datum.frameOf F z, Cy,
    fourier_of_exp (SymPlGH.Paper.LeafF8Datum.embed_frameOf_block hz), rfl, rfl,
    fun m => (SymPlGH.Paper.LeafF8Datum.leftField_eq_one F z m).2,
    fun m => (SymPlGH.Paper.LeafF8Datum.rightField_eq_one F z m).2,
    fun m x => by rw [(SymPlGH.Paper.LeafF8Datum.leftField_eq_one F z m).1, Pi.one_apply],
    fun m y => by rw [(SymPlGH.Paper.LeafF8Datum.rightField_eq_one F z m).1, Pi.one_apply],
    (exists_evenRouteEntrance Cy (SymPlGH.Paper.LeafF8Datum.frameOf_isEvenDatum F z) raw
      ⟨conj, fun n hn => roots n (by norm_num at hn; exact hn)⟩).2, ?_⟩
  rw [hper]
  exact ⟨⟨(⟨1, by norm_num⟩, ⟨⟨3, by norm_num⟩, by norm_num⟩, ⟨⟨1, by norm_num⟩, by norm_num⟩), by decide⟩,
    rfl, rfl, rfl⟩

end SymPlGH.Paper.LeafF8
