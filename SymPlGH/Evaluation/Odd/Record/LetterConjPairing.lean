module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPairCups

/-!
# The pairing of a letter carried along isometric readings (Section 15)

Lemma 15.18 (the genuine dual piece is bent through the cup of the pair), Lemma 15.17.

An exact pairing carried along isomorphisms of both sides (`exists_pairing_conj`): the coevaluation followed by the
inverses, the evaluation preceded by the isomorphisms. For a letter with the pairing of its cup and cap
(`letterSnakePairing`) and readings `φ` of the letter and `φ'` of its dual on words, isometric with isometric
adjoints, the carried pairing of the two words has the coevaluation `cup (φ ⊗ φ')` and the evaluation
`(φ'† ⊗ φ†) cap` (`exists_letterConjPairing`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **An exact pairing carried along isomorphisms of both sides.** -/
theorem exists_pairing_conj {A B X Y : C} [ExactPairing A B] (i : X ≅ A) (j : Y ≅ B) :
    ∃ P : ExactPairing X Y, P.coevaluation' = η_ A B ≫ (i.inv ⊗ₘ j.inv) ∧
      P.evaluation' = (j.hom ⊗ₘ i.hom) ≫ ε_ A B := by
  refine ⟨exactPairingCongr i j, ?_, ?_⟩
  · show (η_ A B ≫ A ◁ j.inv) ≫ i.inv ▷ Y = _
    rw [MonoidalCategory.tensorHom_def', Category.assoc]
  · show Y ◁ i.hom ≫ (j.hom ▷ A ≫ ε_ A B) = _
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← MonoidalCategory.whisker_exchange_assoc]

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The isomorphism of a word with a letter given by an isometric reading with isometric adjoint. -/
def readingIso {e : Fin R.letters} {Z : List (Fin R.letters)} {φ : R.OMap [e] Z} (hφ : R.OBimod laws φ)
    (hiso : ocomp laws (oadj laws φ) φ = oid laws [e]) (hcoiso : ocomp laws φ (oadj laws φ) = oid laws Z) :
    (⟨Z⟩ : WordCat laws) ≅ ⟨[e]⟩ where
  hom := wordRd laws (oadj laws φ)
  inv := wordRd laws φ
  hom_inv_id := by rw [← wordRd_ocomp laws (obimod_oadj laws hφ) hφ, hcoiso, wordRd_oid]
  inv_hom_id := by rw [← wordRd_ocomp laws hφ (obimod_oadj laws hφ), hiso, wordRd_oid]

/-- **The pairing of a letter carried along isometric readings of the letter and of its dual** (Section 15). -/
theorem exists_letterConjPairing (snake : R.Snake) {e e' : Fin R.letters} (he : R.dual e = e')
    {Z Z' : List (Fin R.letters)} {φ : R.OMap [e] Z} {φ' : R.OMap [e'] Z'} (hφ : R.OBimod laws φ)
    (hφ' : R.OBimod laws φ') (hiso : ocomp laws (oadj laws φ) φ = oid laws [e])
    (hcoiso : ocomp laws φ (oadj laws φ) = oid laws Z) (hiso' : ocomp laws (oadj laws φ') φ' = oid laws [e'])
    (hcoiso' : ocomp laws φ' (oadj laws φ') = oid laws Z') :
    ∃ P : ExactPairing (⟨Z⟩ : WordCat laws) ⟨Z'⟩,
      P.coevaluation' = wordRd laws (ocast R rfl (congrArg (fun x => [e, x]) he) (ocup laws e)) ≫
        (wordRd laws φ ⊗ₘ wordRd laws φ') ∧
      P.evaluation' = (wordRd laws (oadj laws φ') ⊗ₘ wordRd laws (oadj laws φ)) ≫
        wordRd laws (ocast R (congrArg (fun x => [x, e]) he) rfl (ocap laws e)) := by
  subst he
  let _ : ExactPairing (⟨[e]⟩ : WordCat laws) ⟨[R.dual e]⟩ := letterSnakePairing laws snake e
  exact exists_pairing_conj (readingIso laws hφ hiso hcoiso) (readingIso laws hφ' hiso' hcoiso')

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
