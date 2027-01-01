module

public import SymPlGH.Structure.Fields
public import SymPlGH.Problem.TwoSorted.TwoSortedQuotientRank

/-!
# The rank test of a nonhard rectangular edge

Theorem 19.7 (last paragraph: the rank equals the number
of proportional-row classes, and by transposition the number of
proportional-column classes), as used in Theorem 20.2.

* `rowClassCount_eq_card`: the count `rowClassCount` of the rank test is
  the number of classes of `ProportionalRowClass`.
* `rectangularRank`: the proposition `RectangularRank` of
  `Structure/Fields`, from
  `zeroFreeTwoSorted_fullQuotientRank` (the normalized Gram of Theorem 19.7 on
  the row and the column shore, with the uniform class sizes of Theorem 26.1).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Assembly

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.TwoSorted
open scoped Matrix

/-- The number of proportional row classes is the cardinality of the
proportional-row quotient. -/
theorem rowClassCount_eq_card {l r : ℕ} (A : Fin l → Fin r → ℂ) :
    rowClassCount A = Fintype.card (ProportionalRowClass (Matrix.of A)) := by
  classical
  let f : ProportionalRowClass (Matrix.of A) → Fin l :=
    Quotient.lift (rowRep A) (fun _ _ h => rowRep_eq_of_proportional h)
  have injective : Function.Injective f := by
    intro c c'
    induction c using Quotient.inductionOn
    induction c' using Quotient.inductionOn
    intro h
    exact Quotient.sound ((rowsProportional_iff_rowRep_eq A _ _).mpr h)
  have image : Finset.univ.image (rowRep A) = Finset.univ.image f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨Quotient.mk _ a, rfl⟩
    · rintro ⟨c, rfl⟩
      induction c using Quotient.inductionOn with
      | h a => exact ⟨a, rfl⟩
  unfold rowClassCount
  rw [image, Finset.card_image_of_injective _ injective, Finset.card_univ]

/-- **RectangularRank** (Theorem 19.7): at a nonhard zero-free rectangular
edge the numbers of row and column classes agree and equal the rank. -/
theorem rectangularRank : RectangularRank := by
  intro l r F B hl hr live notHard
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨rank, colRank, -, -⟩ :=
    zeroFreeTwoSorted_fullQuotientRank (unmarkedPresentation F B) live notHard
  refine ⟨?_, ?_⟩
  · rw [rowClassCount_eq_card, rowClassCount_eq_card]
    exact rank.symm.trans colRank
  · rw [rowClassCount_eq_card]
    exact rank

end SymPlGH.Assembly
