module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftWords
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws

/-!
# A state passed literally through the letters passes the cable literally (Lemma 15.17)

Lemma 15.17 (the passage through a word is the cable of the passages through its letters),
Lemma 15.17 (the copies of the centre pass the letters literally on the opening).

`letterCable_state`: for an opened projection `e` and passages through the letters, all bimodule maps, a bimodule
state `κ` on the range of `e` that every passage carries across its letter literally is carried across every word
literally by the cable of the passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (cab)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A unit flipped by the passages through the letters of a word is flipped by the cable through the word.** -/
theorem wcable_unit_of_mem {h : WordCat laws} {E : h ⟶ h} {p : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h}
    {U : 𝟙_ (WordCat laws) ⟶ h} (hUE : U ≫ E = U) :
    ∀ x : List (Fin R.letters), (∀ c ∈ x, (U ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c =
      (λ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[c]⟩ : WordCat laws)).inv ≫ ((⟨[c]⟩ : WordCat laws) ◁ U)) →
      (U ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws E p x =
        (λ_ (⟨x⟩ : WordCat laws)).hom ≫ (ρ_ (⟨x⟩ : WordCat laws)).inv ≫ ((⟨x⟩ : WordCat laws) ◁ U)
  | [], _ => by
    change (U ▷ 𝟙_ (WordCat laws)) ≫ (ρ_ h).hom ≫ E ≫ (λ_ h).inv =
      (λ_ (𝟙_ (WordCat laws))).hom ≫ (ρ_ (𝟙_ (WordCat laws))).inv ≫ (𝟙_ (WordCat laws) ◁ U)
    rw [MonoidalCategory.rightUnitor_naturality_assoc, reassoc_of% hUE]
    monoidal
  | c :: x, hp => by
    change (U ▷ ((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩)) ≫ cab (p c) (wcable laws E p x) =
      (λ_ ((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩)).hom ≫ (ρ_ ((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩)).inv ≫
        (((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩) ◁ U)
    exact Structure.whiskerRight_cab_unit (hp c List.mem_cons_self)
      (wcable_unit_of_mem hUE x fun c' hc' => hp c' (List.mem_cons_of_mem _ hc'))

/-- **A state passed literally through the letters passes the cable literally**: if `e κ = κ` and every passage
`pass c` through a letter of `x` carries `κ ⊗ 1_c` to `1_c ⊗ κ`, the cable of the passages through `x` carries
`κ ⊗ 1_x` to `1_x ⊗ κ`. -/
theorem letterCable_state {h : List (Fin R.letters)} {e : R.OMap h h} {pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)}
    (he : R.OBimod laws e) (hp : ∀ c, R.OBimod laws (pass c)) {κ : R.OMap [] h} (hκ : R.OBimod laws κ)
    (hκe : ocomp laws e κ = κ)
    (x : List (Fin R.letters))
    (hpass : ∀ c ∈ x, ocomp laws (pass c) (otensor laws κ (oid laws [c])) = otensor laws (oid laws [c]) κ) :
    ocomp laws (letterCable laws e pass x) (otensor laws κ (oid laws x)) =
      ocast R (List.append_nil x) rfl (otensor laws (oid laws x) κ) := by
  have hL : R.OBimod laws (ocomp laws (letterCable laws e pass x) (otensor laws κ (oid laws x))) :=
    obimod_ocomp (obimod_letterCable laws he hp x) (obimod_otensor hκ (obimod_oid laws x))
  have hR : R.OBimod laws (ocast R (List.append_nil x) rfl (otensor laws (oid laws x) κ)) :=
    obimod_ocast _ _ (obimod_otensor (obimod_oid laws x) hκ)
  refine wordRd_injective laws hL hR ?_
  have hU : wordRd laws κ ≫ wordRd laws e = wordRd laws κ := by
    rw [← wordRd_ocomp laws hκ he, hκe]
  have hpc : ∀ c ∈ x, (wordRd laws κ ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (pass c) =
      (λ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[c]⟩ : WordCat laws)).inv ≫
        ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws κ) := by
    intro c hc
    have e1 := congrArg (wordRd laws) (hpass c hc)
    rw [wordRd_ocomp laws (obimod_otensor hκ (obimod_oid laws [c])) (hp c),
      wordRd_otensor laws hκ (obimod_oid laws [c]), wordRd_otensor laws (obimod_oid laws [c]) hκ, wordRd_oid,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] at e1
    rw [e1, show (λ_ (⟨[c]⟩ : WordCat laws)).hom = 𝟙 _ from rfl,
      show (ρ_ (⟨[c]⟩ : WordCat laws)).inv = 𝟙 _ from rfl, Category.id_comp, Category.id_comp]
  rw [wordRd_ocomp laws (obimod_otensor hκ (obimod_oid laws x)) (obimod_letterCable laws he hp x),
    wordRd_otensor laws hκ (obimod_oid laws x), wordRd_oid, MonoidalCategory.tensorHom_id,
    wordRd_letterCable laws he hp x, wcable_unit_of_mem hU x hpc, wordRd_ocast_append_nil,
    wordRd_otensor laws (obimod_oid laws x) hκ, wordRd_oid, MonoidalCategory.id_tensorHom,
    show (λ_ (⟨x⟩ : WordCat laws)).hom = 𝟙 _ from rfl, Category.id_comp]
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
