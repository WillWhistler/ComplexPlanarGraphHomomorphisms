module

public import SymPlGH.Paper.Section14LeafF8
public import SymPlGH.Paper.Section14LeafF8Datum
public import SymPlGH.Even.Direct.Even.EvenRouteEntrance

/-!
# A leaf with two lists at the route of an `F₈` datum (Section 14)

The statement of `leadsRound_iff` at the entrance of the route of an even datum whose matrix is `F₈`, and its
instance: such a datum exists (`exists_fourierEight_datum`), its route has an entrance (`exists_evenRouteEntrance`),
and the carriers of half-degree one include the range of the squares `W^{(3)}` (the label from the source `3` to the
source `1`).

* `leadsRound_route`: at every entrance of the route of an `F₈` datum, two labels of `D_{c_t}` led round the leaf
  through the dual of a carrier of half-degree one return exactly under `r₀(K) = -K` or `r₁(K) = 2 - K`;
* `leadsRound_route_pair`: the pair `(0, 1)` returns exactly as `(0, 3)` or `(2, 1)`, never as `(0, 1)` or `(2, 3)`;
* `exists_leafF8_route`: an `F₈` datum with an entrance of its route and the carrier `W^{(3)}` exists, so that the
  statements are about actual objects.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.Record.Direct SymPlGH.CopyPartition
open scoped Matrix

theorem fourier_of_exp {P : Presentation 8 8} {embed : P.field.K →+* ℂ}
    (h : ∀ x y : Fin 8, embed (P.block x y) = Complex.exp (2 * Real.pi * Complex.I / 8) ^ (x.val * y.val))
    (x y : Fin 8) : embed (P.block x y) = e (x.val * y.val) := by
  rw [h, ← Nat.cast_mul, e_natCast]
  rfl

section Route

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {n : ℕ}
  {Cy : FramedCyclicPresentation D n} (E : EvenRouteEntrance D Cy)
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

include fourier in
/-- **A leaf with two lists at the route** (Section 14): at every entrance of the route of an `F₈` datum, two labels
of the copy `D_{c_t}` of the wire of the square classes, led round together through the dual of a carrier of
half-degree one, a piece of `T` and the right colour wire, return exactly under one of the reflections
`r₀(K) = -K`, `r₁(K) = 2 - K`. -/
theorem leadsRound_route (tag : RightCarryLabel Cy.tagPeriod n) (hk : tag.power.val = 1)
    (t : NativeSourceUnit Cy.tagPeriod n)
    (K₁ K₂ K₁' K₂' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) E.DR.control.conjugate 2)) :
    LeadsRound D E.DL E.DR E.C tag t K₁ K₂ K₁' K₂' ↔
      (classNum E.DR.control.conjugate K₁' = Examples14.r₀ (classNum E.DR.control.conjugate K₁) ∧
        classNum E.DR.control.conjugate K₂' = Examples14.r₀ (classNum E.DR.control.conjugate K₂)) ∨
      (classNum E.DR.control.conjugate K₁' = Examples14.r₁ (classNum E.DR.control.conjugate K₁) ∧
        classNum E.DR.control.conjugate K₂' = Examples14.r₁ (classNum E.DR.control.conjugate K₂)) :=
  leadsRound_iff D E.DL E.DR E.C fourier tag hk t K₁ K₂ K₁' K₂'

include fourier in
/-- **The pair `(0, 1)`**: led round together it returns exactly as `(0, 3)` or as `(2, 1)`, and so never as `(0, 1)`
or `(2, 3)`, which the two translations `K ↦ K`, `K ↦ K + 2` would give. -/
theorem leadsRound_route_pair (tag : RightCarryLabel Cy.tagPeriod n) (hk : tag.power.val = 1)
    (t : NativeSourceUnit Cy.tagPeriod n)
    (K₁ K₂ K₁' K₂' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) E.DR.control.conjugate 2))
    (h₁ : classNum E.DR.control.conjugate K₁ = 0) (h₂ : classNum E.DR.control.conjugate K₂ = 1) :
    (LeadsRound D E.DL E.DR E.C tag t K₁ K₂ K₁' K₂' ↔
      ((classNum E.DR.control.conjugate K₁', classNum E.DR.control.conjugate K₂') = (0, 3) ∨
        (classNum E.DR.control.conjugate K₁', classNum E.DR.control.conjugate K₂') = (2, 1))) ∧
    (LeadsRound D E.DL E.DR E.C tag t K₁ K₂ K₁' K₂' →
      (classNum E.DR.control.conjugate K₁', classNum E.DR.control.conjugate K₂') ≠ (0, 1) ∧
        (classNum E.DR.control.conjugate K₁', classNum E.DR.control.conjugate K₂') ≠ (2, 3)) := by
  rw [leadsRound_route E fourier tag hk t, h₁, h₂]
  simp only [Examples14.r₀, Examples14.r₁, Prod.mk.injEq]
  refine ⟨by constructor <;> intro h <;> rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> [left; right; left; right] <;>
    (rw [a, b]; constructor <;> decide), ?_⟩
  rintro (⟨a, b⟩ | ⟨a, b⟩) <;> rw [a, b] <;> decide

include fourier in
/-- **The passage through a displacement wire of the left side, read on its own chart**: for a letter whose chart `V`
(an isometry, such as the carried atom chart of a current of the bank of the left shore) reaches a piece of `T`, the
restriction to `V` of the induced passage of `c_t` (the form of the passage of the copy `D_{c_t}` through a letter
of the bank of the left shore) keeps every label on the coordinates of `T (1 + X⁴)/2` and displaces every label by
`2` on those of `T (1 - X⁴)/2`. -/
theorem restrictedPassage_pieces (t : NativeSourceUnit Cy.tagPeriod n) {A : Type} [Fintype A] [DecidableEq A]
    (V : Matrix (Fin 8 × Fin 8) A ℂ) (hV : Vᴴ * V = 1) (s : Bool) (y : A → ℂ)
    (hy : V *ᵥ y = fun p => piece s p.1 p.2)
    (J J' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) E.DR.control.conjugate 2)) :
    passageBlock (restrictProbePassage V (mixedProbePassage (leftClassPass D E.DL E.DR E.C t)
      (leftClassPass D E.DL E.DR E.C t))) J' J *ᵥ y =
      (if s then (if classNum E.DR.control.conjugate J' = classNum E.DR.control.conjugate J + 2 then 1 else 0)
        else (if J' = J then 1 else 0) : ℂ) • y := by
  rw [restrictProbePassage_block, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy]
  have hQ : passageBlock (mixedProbePassage (leftClassPass D E.DL E.DR E.C t) (leftClassPass D E.DL E.DR E.C t))
      J' J *ᵥ (fun p => piece s p.1 p.2) =
      (if s then (if classNum E.DR.control.conjugate J' = classNum E.DR.control.conjugate J + 2 then 1 else 0)
        else (if J' = J then 1 else 0) : ℂ) • (fun p => piece s p.1 p.2) := by
    funext ⟨u, w⟩
    simp only [Matrix.mulVec, dotProduct, passageBlock, Pi.smul_apply, smul_eq_mul]
    cases s
    · exact (inducedPassage_pieces D E.DL E.DR E.C fourier t J J' u w).1
    · exact (inducedPassage_pieces D E.DL E.DR E.C fourier t J J' u w).2
  rw [hQ, Matrix.mulVec_smul, ← hy, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]

end Route

/-- **The two lists agree at no number** (as (M5) requires). -/
theorem leafF8_lists_disagree : ∀ K : ZMod 4, Examples14.r₀ K ≠ Examples14.r₁ K :=
  Examples14.leaf_lists_disagree

/-- **The statements are about actual objects**: an even datum whose matrix is `F₈` exists, with a framed cyclic
presentation of finite raw type and the conjugation roots; its route has an entrance; and among its carriers of
half-degree one is the range of the squares `W^{(3)}`, the label of the source path `3 → 1`. -/
theorem exists_leafF8_route :
    ∃ (P₀ : Presentation 8 8) (R₀ : ResiduePalette P₀) (D : FramedProductData P₀ R₀)
      (Cy : FramedCyclicPresentation D 8),
      (∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val)) ∧
      Nonempty (EvenRouteEntrance D Cy) ∧
      ∃ tag : RightCarryLabel Cy.tagPeriod 8, tag.power.val = 1 ∧ tag.start.val.val = 3 ∧ tag.finish.val.val = 1 := by
  obtain ⟨P₀, R₀, D, Cy, even, raw, roots, hper, hblock, -, -, -, -⟩ :=
    SymPlGH.Paper.LeafF8Datum.exists_fourierEight_datum
  refine ⟨P₀, R₀, D, Cy, fourier_of_exp hblock, (exists_evenRouteEntrance Cy even raw roots).2, ?_⟩
  rw [hper]
  exact ⟨⟨(⟨1, by norm_num⟩, ⟨⟨3, by norm_num⟩, by norm_num⟩, ⟨⟨1, by norm_num⟩, by norm_num⟩), by decide⟩,
    rfl, rfl, rfl⟩

end SymPlGH.Paper.LeafF8
