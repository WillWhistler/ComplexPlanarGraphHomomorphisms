module

public import SymPlGH.Paper.Section14C8PaperCells
public import SymPlGH.Paper.Section14C8CarrierCodesRoute
public import SymPlGH.Paper.Section14C8Table17Route
public import SymPlGH.Paper.Section14C8SideAlgebraRoute

/-!
# Table 17 at the route of a `C₈` datum: the columns of the algebras of the sides, and the full row of the left colour

Section 14, the worked instance "The matrix `C₈` on two parallel edges", Table 17, the columns `𝒜_L`, `𝒜_R`, at every
entrance of the route of a `C₈` datum, for the formal passages of the codes of the two sides, the atoms of the code
models being read by their labels (`P_a = E_g`):

* the ranges of the squares: `r₀` on every line (`carrierPass_left_C8`, `carrierPass_right_C8`);
* `N_L`, `N_R`: `1`;
* `M̂_{f'}`: `r₀ ⊗ id` for `𝒜_L` (Corollary 13.8: the passage of the colour on both legs, `paperCell`), `1` for `𝒜_R`;
  `M̂_f`: `1` for `𝒜_L`, `r₀ ⊗ id` for `𝒜_R`; the cable of the own passage on both legs of the matrices of the wire, with
  the mate on the second leg (the route's reading of a code through a current), is the translation `g' ↦ g' + 2g` at
  `X_g` (`ownInduced_ZX`), `r₀` on the labels `g' ≡ g (mod 2)`;
* the colour wire of the side: `g ↦ g - m`; the colour wire of the other side: `1` for even `m`, `r₀` for odd `m`.

`table17A_route` collects the rows at an entrance; `exists_c8_table17A_route`: a `C₈` datum with an entrance at which
the code models of both sides have the atoms `E_g` (four atoms spanning `span{I, X, X², X³}`).

The full row of the left colour wire for `D_{c₁}`, `D_{c₃}` (`leftColour_row`): on `χ_{p,m}` the copy `D_{c_t}` passes
by `passColour (t m)` on the part `{x₁ = 0}` and by `passColour (-t m)` on the part `{x₁ = 1}`, and the two copies
`D_{c₁}`, `D_{c₃}` pass by mutually inverse permutations (`passColour_neg_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.RouteC8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH SymPlGH.CopyPartition SymPlGH.Record.Direct
open SymPlGH.Paper.ExamplesC8 SymPlGH.Paper.Examples14
open scoped Matrix

local notation "toC" => GaussianInt.toComplex

/-! ## The full row of the left colour wire for the wires of the square classes -/

/-- **The translations `passColour x` and `passColour (-x)` are inverse.** -/
theorem passColour_neg_comp (x K : ZMod 4) : passColour (-x) (passColour x K) = K := by
  rw [passColour_eq, passColour_eq, pos_cyc, add_neg_cancel_right, cyc_pos]

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {n : ℕ}
  {Cy : FramedCyclicPresentation D n}

/-- **Table 17, the left colour wire, the column of `D_{c₁}`, `D_{c₃}`**: on `χ_{p,m}` the copy `D_{c_t}` passes by
the translation `passColour (t m)` in the cyclic order `0, 3, 1, 2` on the part `{x₁ = 0}` (`p = 0`), and by
`passColour (-t m)` on the part `{x₁ = 1}`, with the coefficient `1`. -/
theorem leftColour_row (E : EvenRouteEntrance D Cy)
    (hc8 : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = toC (c8 x y))
    (t : NativeSourceUnit Cy.tagPeriod n) (K J' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation)
      E.DR.control.conjugate 2)) (q : Fin 2 × ZMod 4) (f : Fin 8) :
    ∑ x : Fin 8, codeStrandL D E.DL E.DR E.C t .classCode (f, J') (K, x) * toC (chiC q x) =
      if classNum E.DR.control.conjugate J' =
          passColour (if q.1 = 0 then ((t.val.val : ℕ) : ZMod 4) * q.2 else -(((t.val.val : ℕ) : ZMod 4) * q.2))
            (classNum E.DR.control.conjugate K) then toC (chiC q f) else 0 := by
  rw [leftStrand_chi D E.DL E.DR E.C hc8 t K J' q f, sigL_eq_passColour]

/-! ## The columns of the algebras of the sides -/

/-- **Table 17, the columns `𝒜_L`, `𝒜_R`, at an entrance of the route of a `C₈` datum.** -/
theorem table17A_route (E : EvenRouteEntrance D Cy)
    (hc8 : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = toC (c8 x y))
    (hcodeL : E.L.codeAtoms.code = Submodule.span ℂ (Set.range XC)) (hcardL : E.L.codeAtoms.s = 4)
    (hcodeT : E.T.codeAtoms.code = Submodule.span ℂ (Set.range XC)) (hcardT : E.T.codeAtoms.s = 4) :
    -- the ranges of the squares
    (∀ (tag : RightCarryLabel Cy.tagPeriod n), tag.power.val = 1 → ∀ Y Y' k J,
      carrierPass D E.DL E.DR E.C tag .left (Y, k) (J, Y') =
        if Y = Y' ∧ lab hcodeL hcardL k = -lab hcodeL hcardL J then 1 else 0) ∧
    (∀ (tag : RightCarryLabel Cy.tagPeriod n), tag.power.val = 1 → ∀ Y Y' k J,
      carrierPass D E.DL E.DR E.C tag .right (Y, k) (J, Y') =
        if Y = Y' ∧ lab hcodeT hcardT k = -lab hcodeT hcardT J then 1 else 0) ∧
    -- the left colour wire
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) q k a f,
      ∑ x : Fin 8, codeStrandL D E.DL E.DR E.C t .left (f, k) (a, x) * toC (chiC q x) =
        if lab hcodeL hcardL k = lab hcodeL hcardL a - q.2 then toC (chiC q f) else 0) ∧
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) q k a f,
      ∑ x : Fin 8, codeStrandL D E.DL E.DR E.C t .right (f, k) (a, x) * toC (chiC q x) =
        if lab hcodeT hcardT k = sigOth q (lab hcodeT hcardT a) then toC (chiC q f) else 0) ∧
    -- the right colour wire
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) q k a f,
      ∑ x : Fin 8, codeStrandR D E.DL E.DR E.C t .left (f, k) (a, x) * toC (chiC q x) =
        if lab hcodeL hcardL k = sigOth q (lab hcodeL hcardL a) then toC (chiC q f) else 0) ∧
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) q k a f,
      ∑ x : Fin 8, codeStrandR D E.DL E.DR E.C t .right (f, k) (a, x) * toC (chiC q x) =
        if lab hcodeT hcardT k = lab hcodeT hcardT a - q.2 then toC (chiC q f) else 0) ∧
    -- `N_L` and `N_R`
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) (g : Fin 4) J J' u w,
      ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandL D E.DL E.DR E.C t .left)
          (codeStrandL D E.DL E.DR E.C t .left) ((u, w), J') (J, p) * toC (Fg g p.1 p.2) =
        if J' = J then toC (Fg g u w) else 0) ∧
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) (g : Fin 4) J J' u w,
      ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandL D E.DL E.DR E.C t .right)
          (codeStrandL D E.DL E.DR E.C t .right) ((u, w), J') (J, p) * toC (Fg g p.1 p.2) =
        if J' = J then toC (Fg g u w) else 0) ∧
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) (g : Fin 4) J J' u w,
      ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandR D E.DL E.DR E.C t .left)
          (codeStrandR D E.DL E.DR E.C t .left) ((u, w), J') (J, p) * toC (Fg g p.1 p.2) =
        if J' = J then toC (Fg g u w) else 0) ∧
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) (g : Fin 4) J J' u w,
      ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandR D E.DL E.DR E.C t .right)
          (codeStrandR D E.DL E.DR E.C t .right) ((u, w), J') (J, p) * toC (Fg g p.1 p.2) =
        if J' = J then toC (Fg g u w) else 0) ∧
    -- `M̂_{f'}` and `M̂_f`: the passage of Corollary 13.8 is `r₀ ⊗ id` for the algebra of the side of the wire
    (∀ (g : ZMod 4) A A' u w, ∑ p : Fin 8 × Fin 8,
      successiveCablePassage (currentPassage E.DL) (currentPassage E.DL) (A, (u, w)) (p, A') * Ec g p.1 p.2 =
        if A = A' then Ec (-g) u w else 0) ∧
    (∀ (g : ZMod 4) A A' u w, ∑ p : Fin 8 × Fin 8,
      successiveCablePassage (currentPassage E.DR) (currentPassage E.DR) (A, (u, w)) (p, A') * Ec g p.1 p.2 =
        if A = A' then Ec (-g) u w else 0) ∧
    -- and `1` for the algebra of the other side
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) (g : Fin 4) J J' u w,
      ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandL D E.DL E.DR E.C t .right)
          (codeStrandL D E.DL E.DR E.C t .right) ((u, w), J') (J, p) * toC (ZX g p.1 p.2) =
        if J' = J then toC (ZX g u w) else 0) ∧
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) (g : Fin 4) J J' u w,
      ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandR D E.DL E.DR E.C t .left)
          (codeStrandR D E.DL E.DR E.C t .left) ((u, w), J') (J, p) * toC (ZX g p.1 p.2) =
        if J' = J then toC (ZX g u w) else 0) ∧
    -- the route's cable of the own passage at `X_g`: the translation by `2g`
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) (g : Fin 4) J J' u w,
      ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandL D E.DL E.DR E.C t .left)
          (codeStrandL D E.DL E.DR E.C t .left) ((u, w), J') (J, p) * toC (ZX g p.1 p.2) =
        if lab hcodeL hcardL J' = lab hcodeL hcardL J + 2 * gz g then toC (ZX g u w) else 0) ∧
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) (g : Fin 4) J J' u w,
      ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandR D E.DL E.DR E.C t .right)
          (codeStrandR D E.DL E.DR E.C t .right) ((u, w), J') (J, p) * toC (ZX g p.1 p.2) =
        if lab hcodeT hcardT J' = lab hcodeT hcardT J + 2 * gz g then toC (ZX g u w) else 0) :=
  ⟨fun tag hk Y Y' k J => carrierPass_left_C8 D E.DL E.DR E.C hc8 hcodeL hcardL tag hk Y Y' k J,
    fun tag hk Y Y' k J => carrierPass_right_C8 D E.DL E.DR E.C hc8 hcodeT hcardT tag hk Y Y' k J,
    fun _ q k a f => own_chi E.DL hcodeL hcardL q k a f,
    fun t q k a f => otherL_chi D E.DL E.DR E.C hc8 hcodeT hcardT t q k a f,
    fun t q k a f => otherR_chi D E.DL E.DR E.C hc8 hcodeL hcardL t q k a f,
    fun _ q k a f => own_chi E.DR hcodeT hcardT q k a f,
    fun _ g J J' u w => ownInduced_Fg E.DL hcodeL hcardL g J J' u w,
    fun t g J J' u w => otherL_induced_Fg D E.DL E.DR E.C hc8 hcodeT hcardT t g J J' u w,
    fun t g J J' u w => otherR_induced_Fg D E.DL E.DR E.C hc8 hcodeL hcardL t g J J' u w,
    fun _ g J J' u w => ownInduced_Fg E.DR hcodeT hcardT g J J' u w,
    fun g A A' u w => paperCell E.DL hcodeL hcardL g A A' u w,
    fun g A A' u w => paperCell E.DR hcodeT hcardT g A A' u w,
    fun t g J J' u w => otherL_induced_ZX D E.DL E.DR E.C hc8 hcodeT hcardT t g J J' u w,
    fun t g J J' u w => otherR_induced_ZX D E.DL E.DR E.C hc8 hcodeL hcardL t g J J' u w,
    fun _ g J J' u w => ownInduced_ZX E.DL hcodeL hcardL g J J' u w,
    fun _ g J J' u w => ownInduced_ZX E.DR hcodeT hcardT g J J' u w⟩

/-- **A `C₈` datum with an entrance of its route at which the code models of both sides have four atoms spanning
`span{I, X, X², X³}`**, so that `table17A_route` is about actual objects. -/
theorem exists_c8_table17A_route :
    ∃ (P₀ : Presentation 8 8) (R₀ : ResiduePalette P₀) (D : FramedProductData P₀ R₀)
      (Cy : FramedCyclicPresentation D 4) (E : EvenRouteEntrance D Cy),
      (∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = toC (c8 x y)) ∧
      E.L.codeAtoms.code = Submodule.span ℂ (Set.range XC) ∧ E.L.codeAtoms.s = 4 ∧
      E.T.codeAtoms.code = Submodule.span ℂ (Set.range XC) ∧ E.T.codeAtoms.s = 4 := by
  obtain ⟨P₀, R₀, D, Cy, even, raw, roots, -, hblock, fL, fR, -, -, hL2, hR2, gL, gR⟩ := exists_c8_datum
  obtain ⟨-, ⟨E⟩⟩ := exists_evenRouteEntrance Cy even raw roots
  have evL : ∀ i, Even (D.residuePalette.left_grade i) := fun i => by rw [gL]; exact ⟨0, rfl⟩
  have evR : ∀ i, Even (D.residuePalette.right_grade i) := fun i => by rw [gR]; exact ⟨0, rfl⟩
  exact ⟨P₀, R₀, D, Cy, E, hblock, sideAlgebra_eq_route E hblock hL2 hR2 gL gR fL fR,
    card_atoms_eq_fourC8 hL2 hR2 evL evR (fL_shift fL) (fR_shift fR) hblock (E.X.finite _ _) E.L,
    sideAlgebra_eq_right_route E hblock hL2 hR2 gL gR fL fR,
    card_atoms_eq_fourC8_right hL2 hR2 evL evR (fL_shift fL) (fR_shift fR) (hblock := hblock) (E.X.finite _ _) E.T⟩

end SymPlGH.Paper.RouteC8
