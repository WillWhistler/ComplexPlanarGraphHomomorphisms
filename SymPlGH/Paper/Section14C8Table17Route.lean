module

public import SymPlGH.Paper.Section14C8StrandsRoute
public import SymPlGH.Paper.Section14C8RawType

/-!
# Table 17 at the route of a `C₈` datum

Section 14, the worked instance "The matrix `C₈` on two parallel edges", Table 17, the column of the wires `D_{c₁}`,
`D_{c₃}`: the formal passages of the class code of the route at an entrance of the route of a `C₈` datum are the
permutations of the table, each with the coefficient `1` on the basis vectors of the table:

* through a range of the squares at `e_J` (the class passage of a carrier of half-degree one): `passW J`, `(2 3)` if
  `J ∈ {0, 1}`, `(0 1)` if `J ∈ {2, 3}`;
* through `N_L` at `E_g`: `1`;
* through `M̂_{f'}` at `conj(V₀) E_g`: `passM g`, `1` if `g` is even, `(0 1)(2 3)` if `g` is odd;
* through `M̂_f` and `N_R` (the same matrices on the right side): `1`;
* through the left colour wire at `χ_{p,m}`: for the copy `D_{c_t}` the translation `passColour (±t m)` in the cyclic
  order `0, 3, 1, 2` (`sigL_eq_passColour`): `1` for `m = 0`, `(0 1)(2 3)` for `m = 2`, the cycle `0 → 3 → 1 → 2` or
  its inverse for odd `m`, and for `D_{c₃}` the inverse of that for `D_{c₁}`;
* through the right colour wire at `χ_{p,m}`: `1` for even `m`, `passRight p` for odd `m`: `(2 3)` on the part
  `{x₁ = 0}` and `(0 1)` on the other.

`table17_route` states these at every entrance; `exists_c8_table17_route`: a `C₈` datum with an entrance of its route
exists, so that the statements are about actual objects.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.RouteC8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.CopyPartition SymPlGH.Record.Direct
open SymPlGH.Paper.ExamplesC8
open scoped Matrix

local notation "toC" => GaussianInt.toComplex

/-- The left colour wire passes a label on `χ_{p,m}` by the translation by `t m` (`p = 0`) or `-t m` (`p = 1`) in the
cyclic order `0, 3, 1, 2`: the permutation `passColour` of Table 17. -/
theorem sigL_eq_passColour (τ : ZMod 4) (q : Fin 2 × ZMod 4) (K : ZMod 4) :
    sigL τ q K = passColour (if q.1 = 0 then τ * q.2 else -(τ * q.2)) K := by
  rw [passColour_eq]; rfl

/-- The right colour wire passes a label on `χ_{p,m}` by `1` for even `m` and by `passRight p` for odd `m`. -/
theorem sigR_eq (q : Fin 2 × ZMod 4) (K : ZMod 4) :
    sigR q K = if q.2.val % 2 = 0 then K else passRight q.1 K := rfl

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {n : ℕ}
  {Cy : FramedCyclicPresentation D n}

/-- **Table 17 at an entrance of the route of a `C₈` datum.** -/
theorem table17_route (E : EvenRouteEntrance D Cy)
    (hc8 : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = toC (c8 x y)) :
    -- the ranges of the squares
    (∀ (tag : RightCarryLabel Cy.tagPeriod n), tag.power.val = 1 → ∀ k o m k₂,
      rightCarryClassPassage (E.DR.control.hostPacketCut.chartᴴ * (E.C.originalNeutralCarryReader E.DL.control tag).chart)
        (E.C.packetAt E.DL.control tag).val.right.operator (k, o) (m, k₂) =
      if k = k₂ ∧ classNum E.DR.control.conjugate m =
        passW (classNum E.DR.control.conjugate k) (classNum E.DR.control.conjugate o) then 1 else 0) ∧
    -- the left colour wire
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) K J' q f,
      ∑ x : Fin 8, codeStrandL D E.DL E.DR E.C t .classCode (f, J') (K, x) * toC (chiC q x) =
        if classNum E.DR.control.conjugate J' =
          sigL ((t.val.val : ℕ) : ZMod 4) q (classNum E.DR.control.conjugate K) then toC (chiC q f) else 0) ∧
    -- the right colour wire
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) K c q u,
      ∑ u₂ : Fin 8, codeStrandR D E.DL E.DR E.C t .classCode (u, c) (K, u₂) * toC (chiC q u₂) =
        if classNum E.DR.control.conjugate c = sigR q (classNum E.DR.control.conjugate K) then
          toC (chiC q u) else 0) ∧
    -- `M̂_{f'}` and `N_L`
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) (g : Fin 4) J J' u w,
      ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandL D E.DL E.DR E.C t .classCode)
          (codeStrandL D E.DL E.DR E.C t .classCode) ((u, w), J') (J, p) * toC (ZX g p.1 p.2) =
        if classNum E.DR.control.conjugate J' = passM (g : ZMod 4) (classNum E.DR.control.conjugate J) then
          toC (ZX g u w) else 0) ∧
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) (g : Fin 4) J J' u w,
      ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandL D E.DL E.DR E.C t .classCode)
          (codeStrandL D E.DL E.DR E.C t .classCode) ((u, w), J') (J, p) * toC (Fg g p.1 p.2) =
        if J' = J then toC (Fg g u w) else 0) ∧
    -- `M̂_f` and `N_R`
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) (g : Fin 4) J J' u w,
      ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandR D E.DL E.DR E.C t .classCode)
          (codeStrandR D E.DL E.DR E.C t .classCode) ((u, w), J') (J, p) * toC (ZX g p.1 p.2) =
        if J' = J then toC (ZX g u w) else 0) ∧
    (∀ (t : NativeSourceUnit Cy.tagPeriod n) (g : Fin 4) J J' u w,
      ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandR D E.DL E.DR E.C t .classCode)
          (codeStrandR D E.DL E.DR E.C t .classCode) ((u, w), J') (J, p) * toC (Fg g p.1 p.2) =
        if J' = J then toC (Fg g u w) else 0) :=
  ⟨fun tag hk k o m k₂ => carrierClassPassage_C8 D E.DR.control hc8 E.DL.control E.C tag hk k o m k₂,
    fun t K J' q f => leftStrand_chi D E.DL E.DR E.C hc8 t K J' q f,
    fun t K c q u => rightStrand_chi D E.DL E.DR E.C hc8 t K c q u,
    fun t g J J' u w => inducedLeft_ZX D E.DL E.DR E.C hc8 t g J J' u w,
    fun t g J J' u w => inducedLeft_ZE D E.DL E.DR E.C hc8 t g J J' u w,
    fun t g J J' u w => inducedRight_ZX D E.DL E.DR E.C hc8 t g J J' u w,
    fun t g J J' u w => inducedRight_ZE D E.DL E.DR E.C hc8 t g J J' u w⟩

/-- **A `C₈` datum with an entrance of its route exists**, so that `table17_route` is about actual objects. -/
theorem exists_c8_table17_route :
    ∃ (P₀ : Presentation 8 8) (R₀ : ResiduePalette P₀) (D : FramedProductData P₀ R₀)
      (Cy : FramedCyclicPresentation D 4) (_ : EvenRouteEntrance D Cy),
      ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = toC (c8 x y) := by
  obtain ⟨P₀, R₀, D, Cy, -, -, -, -, hblock, ⟨E⟩⟩ := exists_c8_route
  exact ⟨P₀, R₀, D, Cy, E, hblock⟩

end SymPlGH.Paper.RouteC8
