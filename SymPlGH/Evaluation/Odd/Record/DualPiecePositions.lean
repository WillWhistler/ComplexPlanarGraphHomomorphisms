module

public import SymPlGH.Evaluation.Odd.Record.DualPieceMates

/-!
# The position law of a dual piece from that of its piece (Section 15)

Lemma 15.17, Theorem 15.20
(the genuine dual piece of a slot is the mate of its piece).

When the dual piece `P'` is the mate of `P` and self-adjoint, and the actions `T'` on it are, along a bijection `σ`,
the adjoints of the mates of the actions `T` on `P`, a position law `P ≫ T i = [i = pv] P` gives the position law
`P' ≫ T' k = [k = σ pv] P'` (`RecordDatum.dual_piece_posLaw`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

open Classical in
/-- **The position law of a dual piece from that of its piece** along a bijection of the actions. -/
theorem dual_piece_posLaw {X : WordCat laws} [HasRightDual X] {P : X ⟶ X} {P' : Xᘁ ⟶ Xᘁ} (hP' : P' = Pᘁ)
    (hsa : (wordDagger laws).adjoint P' = P') {ι ι' : Type*} (T : ι → (X ⟶ X)) (T' : ι' → (Xᘁ ⟶ Xᘁ)) (σ : ι ≃ ι')
    (hT : ∀ i, T' (σ i) = (wordDagger laws).adjoint ((T i)ᘁ)) (pv : ι)
    (h : ∀ i, P ≫ T i = if i = pv then P else 0) (k : ι') :
    P' ≫ T' k = if k = σ pv then P' else 0 := by
  have e := word_dual_piece_comp_eq_ite laws hP' hsa (hT (σ.symm k)) (σ.symm k = pv) (h (σ.symm k))
  rw [σ.apply_symm_apply] at e
  rw [e]
  exact if_congr σ.symm_apply_eq rfl rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
