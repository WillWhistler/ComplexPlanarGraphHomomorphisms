module

public import SymPlGH.Evaluation.Odd.Record.DualPieceMates

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mate of a map carried by isometries (Section 15)

Lemma 15.18 (the genuine dual piece of a slot is the mate of its piece), Lemma 15.18 (the genuine dual reader on a
dual pair is the mate `(cap_b ⊗ 1)(1 ⊗ Θ ⊗ 1)(1 ⊗ cup_b)` of the reader).

An exact pairing of `Z` with `Z'` whose coevaluation and evaluation are a cup `η₀` and a cap `ε₀` of `X` and `X'`
carried by `f : X → Z` and `g : X' → Z'` with left inverses `f'`, `g'` makes `(η₀, ε₀)` an exact pairing of `X` with
`X'` (`snake_left_of_conj`, `snake_right_of_conj`), and the mate of `f' ≫ Θ ≫ f` is `g' ≫ Θᘁ ≫ g`, the mate `Θᘁ` taken
for `(η₀, ε₀)` (`rightAdjointMate_conj`). At the opened words, for the cup and the cap of a letter carried by isometric
readings `φ`, `φ'` of the letter and of its dual, the mate of `φ† Θ φ` is `φ'† Θ^∨ φ'` with `Θ^∨` the mate of `Θ` on
the dual letter (`RecordDatum.wordRd_mate_conj`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

section Conj

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **The mate of a map carried by isometries**: for an exact pairing of `Z` with `Z'` with coevaluation
`η₀ ≫ (f ⊗ g)` and evaluation `(g' ⊗ f') ≫ ε₀`, `f ≫ f' = 1`, the mate of `f' ≫ Θ ≫ f` is `g'` followed by the mate of
`Θ` for `(η₀, ε₀)` and by `g`. -/
theorem rightAdjointMate_conj {X X' Z Z' : C} (η₀ : 𝟙_ C ⟶ X ⊗ X') (ε₀ : X' ⊗ X ⟶ 𝟙_ C) (f : X ⟶ Z) (f' : Z ⟶ X)
    (hf : f ≫ f' = 𝟙 X) (g : X' ⟶ Z') (g' : Z' ⟶ X') (P : ExactPairing Z Z')
    (hη : P.coevaluation' = η₀ ≫ (f ⊗ₘ g)) (hε : P.evaluation' = (g' ⊗ₘ f') ≫ ε₀) (Θ : X ⟶ X) :
    letI : HasRightDual Z := ⟨Z'⟩
    (f' ≫ Θ ≫ f)ᘁ =
      g' ≫ ((ρ_ _).inv ≫ X' ◁ η₀ ≫ X' ◁ Θ ▷ X' ≫ (α_ _ _ _).inv ≫ ε₀ ▷ X' ≫ (λ_ _).hom) ≫ g := by
  let _ : HasRightDual Z := ⟨Z'⟩
  unfold rightAdjointMate
  change (ρ_ _).inv ≫ _ ◁ P.coevaluation' ≫ _ ◁ (f' ≫ Θ ≫ f) ▷ _ ≫ (α_ _ _ _).inv ≫ P.evaluation' ▷ _ ≫
    (λ_ _).hom = _
  rw [hη, hε]
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
    Category.assoc]
  have inner : f ▷ X' ≫ Z ◁ g ≫ f' ▷ Z' ≫ Θ ▷ Z' ≫ f ▷ Z' = Θ ▷ X' ≫ X ◁ g ≫ f ▷ Z' := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, hf, id_whiskerRight, Category.id_comp,
      ← whisker_exchange_assoc]
  have outer : (Z' ◁ f) ▷ Z' ≫ g' ▷ Z ▷ Z' ≫ (X' ◁ f') ▷ Z' = g' ▷ X ▷ Z' := by
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, whisker_exchange, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, hf, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have inner' := congrArg (fun t => Z' ◁ t) inner
  simp only [MonoidalCategory.whiskerLeft_comp] at inner'
  rw [reassoc_of% inner', associator_inv_naturality_middle_assoc, reassoc_of% outer,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

/-- **The first snake identity of a carried cup and cap**, from that of the exact pairing carrying them. -/
theorem snake_left_of_conj {X X' Z Z' : C} (η₀ : 𝟙_ C ⟶ X ⊗ X') (ε₀ : X' ⊗ X ⟶ 𝟙_ C) (f : X ⟶ Z) (f' : Z ⟶ X)
    (hf : f ≫ f' = 𝟙 X) (g : X' ⟶ Z') (g' : Z' ⟶ X') (hg : g ≫ g' = 𝟙 X') (P : ExactPairing Z Z')
    (hη : P.coevaluation' = η₀ ≫ (f ⊗ₘ g)) (hε : P.evaluation' = (g' ⊗ₘ f') ≫ ε₀) :
    X' ◁ η₀ ≫ (α_ _ _ _).inv ≫ ε₀ ▷ X' = (ρ_ X').hom ≫ (λ_ X').inv := by
  have e1 : (𝟙_ C) ◁ g ≫ (𝟙_ C) ◁ g' = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, hg, MonoidalCategory.whiskerLeft_id]
  have e2 : (Z' ◁ f) ▷ X' ≫ (g' ▷ Z) ▷ X' ≫ (X' ◁ f') ▷ X' = (g' ▷ X) ▷ X' := by
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, whisker_exchange, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, hf, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have e3 : g ▷ 𝟙_ C ≫ g' ▷ 𝟙_ C = 𝟙 _ := by rw [← comp_whiskerRight, hg, id_whiskerRight]
  have key : g ▷ 𝟙_ C ≫ (Z' ◁ P.coevaluation' ≫ (α_ _ _ _).inv ≫ P.evaluation' ▷ Z') ≫ 𝟙_ C ◁ g' =
      X' ◁ η₀ ≫ (α_ _ _ _).inv ≫ ε₀ ▷ X' := by
    rw [hη, hε]
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
      whisker_exchange_assoc, e1, Category.comp_id, associator_inv_naturality_middle_assoc,
      reassoc_of% e2, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc, reassoc_of% e3]
  rw [← key, P.coevaluation_evaluation', Category.assoc, ← leftUnitor_inv_naturality,
    rightUnitor_naturality_assoc, reassoc_of% hg]

/-- **The second snake identity of a carried cup and cap**, from that of the exact pairing carrying them. -/
theorem snake_right_of_conj {X X' Z Z' : C} (η₀ : 𝟙_ C ⟶ X ⊗ X') (ε₀ : X' ⊗ X ⟶ 𝟙_ C) (f : X ⟶ Z) (f' : Z ⟶ X)
    (hf : f ≫ f' = 𝟙 X) (g : X' ⟶ Z') (g' : Z' ⟶ X') (hg : g ≫ g' = 𝟙 X') (P : ExactPairing Z Z')
    (hη : P.coevaluation' = η₀ ≫ (f ⊗ₘ g)) (hε : P.evaluation' = (g' ⊗ₘ f') ≫ ε₀) :
    η₀ ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε₀ = (λ_ X).hom ≫ (ρ_ X).inv := by
  have e1 : (Z ◁ g) ▷ Z ≫ (Z ◁ g') ▷ Z = 𝟙 _ := by
    rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, hg, MonoidalCategory.whiskerLeft_id,
      id_whiskerRight]
  have e2 : (𝟙_ C) ◁ f ≫ (𝟙_ C) ◁ f' = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, hf, MonoidalCategory.whiskerLeft_id]
  have e3 : f ▷ 𝟙_ C ≫ f' ▷ 𝟙_ C = 𝟙 _ := by rw [← comp_whiskerRight, hf, id_whiskerRight]
  have key : 𝟙_ C ◁ f ≫ (P.coevaluation' ▷ Z ≫ (α_ _ _ _).hom ≫ Z ◁ P.evaluation') ≫ f' ▷ 𝟙_ C =
      η₀ ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε₀ := by
    rw [hη, hε]
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [← associator_naturality_middle_assoc, reassoc_of% e1, ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc, ← whisker_exchange_assoc, reassoc_of% e2, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, e3, Category.comp_id]
  rw [← key, P.evaluation_coevaluation', Category.assoc, ← rightUnitor_inv_naturality,
    leftUnitor_naturality_assoc, reassoc_of% hf]

end Conj

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The mate of a map on a letter carried by isometric readings** (Section 15): for an exact pairing of `Z` with
`Z'` whose coevaluation is the cup of a letter `e` followed by readings `φ` of `e` on `Z` and `φ'` of its dual on `Z'`
and whose evaluation is the adjoints of the readings followed by the cap, `φ` and `φ'` isometries, the mate of
`φ† Θ φ` is `φ'† Θ^∨ φ'`, with `Θ^∨` the mate of `Θ` on the dual letter. -/
theorem wordRd_mate_conj {e e' : Fin R.letters} (he : R.dual e = e') {Z Z' : List (Fin R.letters)}
    {φ : R.OMap [e] Z} {φ' : R.OMap [e'] Z'} (hφ : R.OBimod laws φ) (hφ' : R.OBimod laws φ')
    (hiso : ocomp laws (oadj laws φ) φ = oid laws [e]) (hiso' : ocomp laws (oadj laws φ') φ' = oid laws [e'])
    (P : ExactPairing (⟨Z⟩ : WordCat laws) ⟨Z'⟩)
    (hη : P.coevaluation' = wordRd laws (ocast R rfl (congrArg (fun x => [e, x]) he) (ocup laws e)) ≫
      (wordRd laws φ ⊗ₘ wordRd laws φ'))
    (hε : P.evaluation' = (wordRd laws (oadj laws φ') ⊗ₘ wordRd laws (oadj laws φ)) ≫
      wordRd laws (ocast R (congrArg (fun x => [x, e]) he) rfl (ocap laws e)))
    {Θ : R.OMap [e] [e]} (hΘ : R.OBimod laws Θ) :
    letI : HasRightDual (⟨Z⟩ : WordCat laws) := ⟨⟨Z'⟩⟩
    (wordRd laws (oadj laws φ) ≫ wordRd laws Θ ≫ wordRd laws φ)ᘁ =
      wordRd laws (oadj laws φ') ≫
        wordRd laws (ocast R (congrArg (fun x => [x]) he) (congrArg (fun x => [x]) he) (mateLetter laws e Θ)) ≫
          wordRd laws φ' := by
  subst he
  have hf : wordRd laws φ ≫ wordRd laws (oadj laws φ) = 𝟙 _ := by
    rw [← wordRd_ocomp laws hφ (obimod_oadj laws hφ), hiso, wordRd_oid]
  have hg : wordRd laws φ' ≫ wordRd laws (oadj laws φ') = 𝟙 _ := by
    rw [← wordRd_ocomp laws hφ' (obimod_oadj laws hφ'), hiso', wordRd_oid]
  have hη' : P.coevaluation' = wordRd laws (ocup laws e) ≫ (wordRd laws φ ⊗ₘ wordRd laws φ') := hη
  have hε' : P.evaluation' = (wordRd laws (oadj laws φ') ⊗ₘ wordRd laws (oadj laws φ)) ≫ wordRd laws (ocap laws e) :=
    hε
  let P₀ : ExactPairing (⟨[e]⟩ : WordCat laws) ⟨[R.dual e]⟩ := wordLetterPairing laws e
    (snake_left_of_conj _ _ _ _ hf _ _ hg P hη' hε') (snake_right_of_conj _ _ _ _ hf _ _ hg P hη' hε')
  have hm := wordRd_mateLetter laws e P₀ rfl rfl hΘ
  let _ : HasRightDual (⟨Z⟩ : WordCat laws) := ⟨⟨Z'⟩⟩
  rw [rightAdjointMate_conj _ _ _ _ hf _ _ P hη' hε']
  congr 2
  exact hm.symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
