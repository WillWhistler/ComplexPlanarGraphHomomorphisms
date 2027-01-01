module

public import SymPlGH.Evaluation.Odd.Record.CableNestedCup

/-!
# The cable of a host through a word of two fused letters passes their cup

Lemma 15.17 (the passage through a fused letter is the transported cable of the passages through
its wire word), Lemma 15.16 (the passages of the host through the cups of the letters), Lemma 13.25.

On the opened words of a record: the cable through two letters regroups with the cable of the rest (`cab_regroup`,
`wcable_four`); a cable passing the cups of `[x, y']` and `[y, x']` passes their nested cup (`wcable_nested_cup`); and
when the passages through `c`, `c'` are carried along isometries onto `[x, y]`, `[x', y']` that carry the cup of
`[c, c']` to that nested cup, the cable passes the cup of `[c, c']` (`wcable_fused_cup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (cab cab_assoc)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {h : WordCat laws} {E : h ⟶ h}
  {p : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h}

/-- **The cable through a letter and a word is the cable through the letter regrouped with the first letter of the
word**: `x (y w)` and `(x y) w` are the same word. -/
theorem cab_regroup (x y : Fin R.letters) {w : List (Fin R.letters)} (G : h ⊗ (⟨w⟩ : WordCat laws) ⟶ ⟨w⟩ ⊗ h) :
    cab (p x) (cab (p y) G) = cab (A := (⟨[x]⟩ : WordCat laws) ⊗ ⟨[y]⟩) (cab (p x) (p y)) G := by
  rw [cab_assoc]
  have e1 : (α_ (⟨[x]⟩ : WordCat laws) ⟨[y]⟩ ⟨w⟩).inv = 𝟙 _ := rfl
  have e2 : (α_ (⟨[x]⟩ : WordCat laws) ⟨[y]⟩ ⟨w⟩).hom = 𝟙 _ := rfl
  rw [e1, e2, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]

/-- **The cable through four letters is the cable of the cables through the two pairs.** -/
theorem wcable_four (x y x' y' : Fin R.letters) :
    wcable laws E p [x, y, x', y'] =
      cab (A := (⟨[x]⟩ : WordCat laws) ⊗ ⟨[y]⟩) (cab (p x) (p y))
        (cab (A := (⟨[x']⟩ : WordCat laws) ⊗ ⟨[y']⟩) (cab (p x') (p y')) ((ρ_ h).hom ≫ E ≫ (λ_ h).inv)) := by
  change cab (p x) (cab (p y) (cab (p x') (cab (p y') ((ρ_ h).hom ≫ E ≫ (λ_ h).inv)))) = _
  rw [cab_regroup x' y', cab_regroup x y]

/-- **The cable through a nested cup of two letter cups** (Lemma 13.25): if the cable passes the cup `ηx` of `[x, y']`
and the cup `ηy` of `[y, x']`, it passes the nested cup `ηx ≫ x ◁ (ηy ▷ y')` of `[x, y, x', y']`. -/
theorem wcable_nested_cup (hE : E ≫ E = E) (hp : ∀ c, (E ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = p c)
    {x y x' y' : Fin R.letters} {ηx : 𝟙_ (WordCat laws) ⟶ ⟨[x, y']⟩} {ηy : 𝟙_ (WordCat laws) ⟶ ⟨[y, x']⟩}
    (hx : h ◁ ηx ≫ wcable laws E p [x, y'] = (ρ_ h).hom ≫ (λ_ h).inv ≫ (ηx ⊗ₘ E))
    (hy : h ◁ ηy ≫ wcable laws E p [y, x'] = (ρ_ h).hom ≫ (λ_ h).inv ≫ (ηy ⊗ₘ E)) :
    h ◁ (ηx ≫ (⟨[x]⟩ : WordCat laws) ◁ (ηy ▷ (⟨[y']⟩ : WordCat laws))) ≫ wcable laws E p [x, y, x', y'] =
      (ρ_ h).hom ≫ (λ_ h).inv ≫ ((ηx ≫ (⟨[x]⟩ : WordCat laws) ◁ (ηy ▷ (⟨[y']⟩ : WordCat laws))) ⊗ₘ E) := by
  have hc := cab_nested_cup (F := p x) (Wm := wcable laws E p [y, x']) (G := wcable laws E p [y'])
    (η₁ := ηx) (η₂ := ηy) (wcable_supp hE hp [y']) hx hy
  have hl : (λ_ (⟨[y']⟩ : WordCat laws)).inv = 𝟙 _ := rfl
  rw [hl, Category.id_comp] at hc
  have hw : wcable laws E p [x, y, x', y'] = cab (p x) (cab (wcable laws E p [y, x']) (wcable laws E p [y'])) := by
    change cab (p x) (wcable laws E p ([y, x'] ++ [y'])) = _
    rw [wcable_append hE hp]
  rw [hw]
  exact hc

/-- **The cable through a word of two fused letters passes a cup carried to a nested cup of wire
cups** (Lemmas 15.17 and 15.16): if the passages through `c` and `c'` are those through `[x, y]` and
`[x', y']` carried along isometries
`φ`, `φ'`, and `φ ⊗ φ'` carries the cup `η` of `[c, c']` to the nested cup of the cups `ηx` of `[x, y']` and `ηy` of
`[y, x']`, both passed by the cable, then the cable passes `η`. -/
theorem wcable_fused_cup (hE : E ≫ E = E) (hp : ∀ c, (E ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = p c)
    {c c' x y x' y' : Fin R.letters} {φ : (⟨[c]⟩ : WordCat laws) ⟶ ⟨[x, y]⟩}
    {φ' : (⟨[c']⟩ : WordCat laws) ⟶ ⟨[x', y']⟩} (hφ : φ ≫ (wordDagger laws).adjoint φ = 𝟙 _)
    (hφ' : φ' ≫ (wordDagger laws).adjoint φ' = 𝟙 _)
    (hpc : p c = passAlong (wordDagger laws) (cab (A := (⟨[x]⟩ : WordCat laws)) (B := ⟨[y]⟩) (p x) (p y)) φ)
    (hpc' : p c' = passAlong (wordDagger laws) (cab (A := (⟨[x']⟩ : WordCat laws)) (B := ⟨[y']⟩) (p x') (p y')) φ')
    {η : 𝟙_ (WordCat laws) ⟶ ⟨[c, c']⟩} {ηx : 𝟙_ (WordCat laws) ⟶ ⟨[x, y']⟩} {ηy : 𝟙_ (WordCat laws) ⟶ ⟨[y, x']⟩}
    (hη : η ≫ φ ▷ (⟨[c']⟩ : WordCat laws) ≫ (⟨[x, y]⟩ : WordCat laws) ◁ φ' =
      ηx ≫ (⟨[x]⟩ : WordCat laws) ◁ (ηy ▷ (⟨[y']⟩ : WordCat laws)))
    (hx : h ◁ ηx ≫ wcable laws E p [x, y'] = (ρ_ h).hom ≫ (λ_ h).inv ≫ (ηx ⊗ₘ E))
    (hy : h ◁ ηy ≫ wcable laws E p [y, x'] = (ρ_ h).hom ≫ (λ_ h).inv ≫ (ηy ⊗ₘ E)) :
    h ◁ η ≫ wcable laws E p [c, c'] = (ρ_ h).hom ≫ (λ_ h).inv ≫ (η ⊗ₘ E) := by
  have hN := wcable_nested_cup hE hp hx hy
  rw [wcable_four] at hN
  have hr : φ' ▷ 𝟙_ (WordCat laws) = φ' := by
    have e := MonoidalCategory.rightUnitor_naturality φ'
    rw [show (ρ_ (⟨[c']⟩ : WordCat laws)).hom = 𝟙 _ from rfl,
      show (ρ_ (⟨[x', y']⟩ : WordCat laws)).hom = 𝟙 _ from rfl] at e
    erw [Category.comp_id, Category.id_comp] at e
    exact e
  change h ◁ η ≫ cab (p c) (cab (p c') ((ρ_ h).hom ≫ E ≫ (λ_ h).inv)) = _
  rw [hpc, hpc']
  refine cab_passAlong_cup (wordDagger laws) hφ hφ' (N := ηx ≫ (⟨[x]⟩ : WordCat laws) ◁ (ηy ▷ ⟨[y']⟩)) ?_ hN
  rw [hr]
  exact hη

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
