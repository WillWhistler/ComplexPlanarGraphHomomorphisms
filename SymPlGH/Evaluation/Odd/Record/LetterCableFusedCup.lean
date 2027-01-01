module

public import SymPlGH.Evaluation.Odd.Record.WordFusedCup
public import SymPlGH.Evaluation.Odd.Record.LetterCableBends

/-!
# The record cable of a host through two fused letters passes their cup

Lemmas 13.25 and 15.17.

The cup law of the record cable of a host through a word, read on the opened words (`wcable_cup_of_letterCable`,
`letterCable_cup_of_wcable`); and the cup
law through two fused letters whose identifications carry their cup to the nested cup of their wire word, from the cup
laws of the two wire letters (`letterCable_fused_cup`).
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

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

variable {laws} {h : List (Fin R.letters)} {e : R.OMap h h} {pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)}
  (he : R.OBimod laws e) (hp : ∀ c, R.OBimod laws (pass c))

include he hp in
/-- The record cup law of a host through a word, read on the opened words. -/
theorem wcable_cup_of_letterCable {w : List (Fin R.letters)} {η : R.OMap [] w} (hη : R.OBimod laws η)
    (hcup : ocomp laws (letterCable laws e pass w) (otensor laws (oid laws h) η) =
      ocast R (List.append_nil _).symm rfl (otensor laws η e)) :
    (⟨h⟩ : WordCat laws) ◁ wordRd laws η ≫ wcable laws (wordRd laws e) (fun c => wordRd laws (pass c)) w =
      (ρ_ (⟨h⟩ : WordCat laws)).hom ≫ (λ_ (⟨h⟩ : WordCat laws)).inv ≫ (wordRd laws η ⊗ₘ wordRd laws e) := by
  have H := congrArg (wordRd laws) hcup
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws h) hη) (obimod_letterCable laws he hp _),
    wordRd_otensor_oid_left laws h hη, wordRd_letterCable laws he hp, wordRd_ocast,
    wordRd_otensor laws hη he] at H
  rw [H, eqToHom_refl, Category.comp_id, show (λ_ (⟨h⟩ : WordCat laws)).inv = 𝟙 _ from rfl, Category.id_comp]
  rfl

include he hp in
/-- The record cup law of a host through a word, from its reading on the opened words. -/
theorem letterCable_cup_of_wcable {w : List (Fin R.letters)} {η : R.OMap [] w} (hη : R.OBimod laws η)
    (hcup : (⟨h⟩ : WordCat laws) ◁ wordRd laws η ≫ wcable laws (wordRd laws e) (fun c => wordRd laws (pass c)) w =
      (ρ_ (⟨h⟩ : WordCat laws)).hom ≫ (λ_ (⟨h⟩ : WordCat laws)).inv ≫ (wordRd laws η ⊗ₘ wordRd laws e)) :
    ocomp laws (letterCable laws e pass w) (otensor laws (oid laws h) η) =
      ocast R (List.append_nil _).symm rfl (otensor laws η e) := by
  refine wordRd_injective laws (obimod_ocomp (obimod_letterCable laws he hp _)
    (obimod_otensor (obimod_oid laws h) hη)) (obimod_ocast _ _ (obimod_otensor hη he)) ?_
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws h) hη) (obimod_letterCable laws he hp _),
    wordRd_otensor_oid_left laws h hη, wordRd_letterCable laws he hp, wordRd_ocast,
    wordRd_otensor laws hη he, hcup, eqToHom_refl, Category.comp_id,
    show (λ_ (⟨h⟩ : WordCat laws)).inv = 𝟙 _ from rfl, Category.id_comp]
  rfl

include he hp in
/-- **The host passes the cup of two fused letters** (Lemma 15.17): if the passages through `c`, `c'` are
the cables through `[x, y]`, `[y^v, x^v]` carried along isometries `φ`, `φ'`, and `φ ⊗ φ'` carries the cup `η` of
`[c, c']` to the nested cup of `[x, y]`, the cup laws of `x` and `y` give the cup law of `η`. -/
theorem letterCable_fused_cup (hEE : ocomp laws e e = e)
    (hs : ∀ c, ocomp laws (otensor laws (oid laws [c]) e) (ocomp laws (pass c) (otensor laws e (oid laws [c]))) =
      pass c)
    {c c' x y : Fin R.letters} {φ : R.OMap [c] [x, y]} {φ' : R.OMap [c'] [R.dual y, R.dual x]}
    (hφb : R.OBimod laws φ) (hφb' : R.OBimod laws φ') (hφu : ocomp laws (oadj laws φ) φ = oid laws [c])
    (hφu' : ocomp laws (oadj laws φ') φ' = oid laws [c'])
    (hpc : pass c = fusedPassO laws (pass x) (pass y) φ)
    (hpc' : pass c' = fusedPassO laws (pass (R.dual y)) (pass (R.dual x)) φ')
    {η : R.OMap [] [c, c']} (hη : R.OBimod laws η)
    (hcarry : ocomp laws (otensor laws φ φ') η =
      ocomp laws (otensor laws (oid laws [x]) (otensor laws (ocup laws y) (oid laws [R.dual x]))) (ocup laws x))
    (hx : ocomp laws (letterCable laws e pass [x, R.dual x]) (otensor laws (oid laws h) (ocup laws x)) =
      ocast R (List.append_nil _).symm rfl (otensor laws (ocup laws x) e))
    (hy : ocomp laws (letterCable laws e pass [y, R.dual y]) (otensor laws (oid laws h) (ocup laws y)) =
      ocast R (List.append_nil _).symm rfl (otensor laws (ocup laws y) e)) :
    ocomp laws (letterCable laws e pass [c, c']) (otensor laws (oid laws h) η) =
      ocast R (List.append_nil _).symm rfl (otensor laws η e) := by
  have cE := wordRd_idem laws he hEE
  have hpl : ∀ d, wordRd laws e ▷ (⟨[d]⟩ : WordCat laws) ≫ wordRd laws (pass d) = wordRd laws (pass d) :=
    fun d => pass_absorb_left cE (wordRd_pass_supp laws he hp (hs d))
  have iso : ∀ {a u v : List (Fin R.letters)} {f : R.OMap u v}, R.OBimod laws f →
      ocomp laws (oadj laws f) f = oid laws u →
      wordRd laws f ≫ (wordDagger laws).adjoint (wordRd laws f) = 𝟙 _ := fun {_ _ _ f} hf hu => by
    rw [← wordRd_oadj laws hf, ← wordRd_ocomp laws hf (obimod_oadj laws hf), hu, wordRd_oid]
  have hcw : wordRd laws η ≫ wordRd laws φ ▷ (⟨[c']⟩ : WordCat laws) ≫
      (⟨[x, y]⟩ : WordCat laws) ◁ wordRd laws φ' =
        wordRd laws (ocup laws x) ≫ (⟨[x]⟩ : WordCat laws) ◁
          (wordRd laws (ocup laws y) ▷ (⟨[R.dual x]⟩ : WordCat laws)) := by
    have H := congrArg (wordRd laws) hcarry
    have e1 := wordRd_ocomp laws (u := []) (v := [c] ++ [c']) (f := η) (g := otensor laws φ φ') hη
      (obimod_otensor hφb hφb')
    have e2 := wordRd_ocomp laws (u := []) (v := [x] ++ ([] ++ [R.dual x])) (f := ocup laws x)
      (g := otensor laws (oid laws [x]) (otensor laws (ocup laws y) (oid laws [R.dual x]))) (obimod_ocup laws x)
      (obimod_otensor (obimod_oid laws [x]) (obimod_otensor (obimod_ocup laws y) (obimod_oid laws [R.dual x])))
    rw [e1, e2, wordRd_otensor laws hφb hφb', MonoidalCategory.tensorHom_def,
      wordRd_otensor_oid_left laws [x] (obimod_otensor (obimod_ocup laws y) (obimod_oid laws [R.dual x])),
      wordRd_otensor_oid_right laws (obimod_ocup laws y)] at H
    exact H
  refine letterCable_cup_of_wcable he hp hη ?_
  refine wcable_fused_cup cE hpl (iso (a := []) hφb hφu) (iso (a := []) hφb' hφu') ?_ ?_ hcw
    (wcable_cup_of_letterCable he hp (obimod_ocup laws x) hx) (wcable_cup_of_letterCable he hp (obimod_ocup laws y) hy)
  · rw [hpc]
    exact wordRd_fusedPassO laws (hp x) (hp y) hφb
  · rw [hpc']
    exact wordRd_fusedPassO laws (hp _) (hp _) hφb'

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
