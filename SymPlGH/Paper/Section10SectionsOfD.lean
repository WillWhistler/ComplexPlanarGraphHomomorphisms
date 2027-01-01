module

public import SymPlGH.Paper.Section10SectionsAtX

/-!
# Lemma 10.4 (sections of `D`), both halves

In the setting of Theorem 10.1: for every `α ∈ Ξ` the values of the gadgets of the section of
`D` at `α` with two distinct terminals on the right lie on finitely many lines; for every
`x ∈ [n]` the same holds for the section of `D` at `x`; and each of these values is torsion.

* `TwinnedHadamardBlock.sections_of_D`: Lemma 10.4 as one statement.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.TwoSorted
open scoped BigOperators Classical

namespace TwinnedHadamardBlock

/-- **Lemma 10.4, sections of `D`.** In the setting of Theorem 10.1: for every `α ∈ Ξ` the
values of the gadgets of the section at `α` (matrix `C`, period `2^t`) with two terminals on the
right lie on finitely many lines; for every `x ∈ [n]` the values of the gadgets of the section at
`x` (matrix `χ`, period the odd part of the period) with two terminals on the right lie on
finitely many lines; and each of these values has torsion ratios. -/
theorem sections_of_D {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)
    (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (outerRoots : ∀ i j, χ i j ^ oddPeriod = 1)
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2) :
    (∀ α : Fin m,
      ((fun f => Submodule.span Qbar {f}) ''
        T.sectionGadgetValues row Cm α (2 ^ t) (fun _ : Fin 2 => 1)).Finite) ∧
    (∀ x : Fin n,
      ((fun f => Submodule.span Qbar {f}) ''
        T.sectionGadgetValuesAtX row χ x oddPeriod (fun _ : Fin 2 => 1)).Finite) ∧
    (∀ α : Fin m, ∀ f ∈ T.sectionGadgetValues row Cm α (2 ^ t) (fun _ : Fin 2 => 1),
      HasTorsionRatios f) ∧
    (∀ x : Fin n, ∀ f ∈ T.sectionGadgetValuesAtX row χ x oddPeriod (fun _ : Fin 2 => 1),
      HasTorsionRatios f) :=
  ⟨fun α => (T.sections_finite ft hN oddPeriodOdd period χ Cm row column oddRows oddColumns oddG
      read outerRoots hadC innerRoots tensor α).1,
    fun x => (T.sectionsAtX_finite ft hN oddPeriodOdd period χ Cm row column oddRows oddColumns
      oddG read outerRoots hadC innerRoots tensor x).1,
    fun α => (T.sections_finite ft hN oddPeriodOdd period χ Cm row column oddRows oddColumns oddG
      read outerRoots hadC innerRoots tensor α).2,
    fun x => (T.sectionsAtX_finite ft hN oddPeriodOdd period χ Cm row column oddRows oddColumns
      oddG read outerRoots hadC innerRoots tensor x).2⟩

end TwinnedHadamardBlock

end SymPlGH.Paper
