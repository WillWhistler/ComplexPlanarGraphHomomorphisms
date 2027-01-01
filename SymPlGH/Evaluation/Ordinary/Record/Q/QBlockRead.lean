module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBlockFib
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBendRead
public import SymPlGH.Evaluation.Ordinary.Record.BlockRead

/-!
# The split of a word at a reading

See Lemma 17.27.

At a generated reading the split of the word `ls ++ [x]` (`RegularFibre.splitH`) reads as the split of the reading of
the word into the readings of `ls` and of `[x]` through the tensor comparisons, the associators and the left unitor
(`splitC`, `G_splitH`). For a word equal, letter by letter, to the word of a block of the state palette, this is the
splitting of the reading of the word of the block (`Palette.splitR`) between the transports along the equalities
(`splitR_eq_splitC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {n : ℕ} (σ : Fin n → L)

/-- **The split of the reading of the word `ls ++ [x]`** into the readings of `ls` and of `[x]`. -/
def splitC (x : Fin n) : ∀ ls : List (Fin n), Rd.w (ofList σ (ls ++ [x])) ⟶ Rd.w (ofList σ ls) ⊗ Rd.w (ofList σ [x])
  | [] => (λ_ _).inv ≫ (Rd.e₀.inv ▷ _)
  | _ :: ls => (Rd.e _ _).hom ≫ (_ ◁ splitC x ls) ≫ (α_ _ _ _).inv ≫ ((Rd.e _ _).inv ▷ _)

/-- **The split of a word reads as the split of its reading.** -/
theorem G_splitH (x : Fin n) :
    ∀ ls : List (Fin n), Rd.G (RegularFibre.splitH σ x ls) = splitC Rd σ x ls ≫ (Rd.e _ _).inv
  | [] => by
    rw [RegularFibre.splitH]
    exact (G_unitLInv Rd _).trans (by rw [splitC, Category.assoc]; rfl)
  | l :: ls => by
    rw [RegularFibre.splitH]
    erw [Rd.G_comp (⟨(1 : Mat F.dim (.letter (σ l)) (.letter (σ l))) ⊗ₖ (RegularFibre.splitH σ x ls).1,
        F.tensor_mem (F.one_mem (.letter (σ l))) (RegularFibre.splitH σ x ls).2⟩ : F.homSpan
          (.tensor (.letter (σ l)) (ofList σ (ls ++ [x])))
          (.tensor (.letter (σ l)) (.tensor (ofList σ ls) (ofList σ [x]))))
      (RegularFibre.assocInv (.letter (σ l)) (ofList σ ls) (ofList σ [x]))]
    rw [G_oneKron, G_splitH x ls, G_assocInv, splitC]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_inv_hom_assoc]
    rfl

/-- The transport along an equality of tensor words is the tensor product of the transports. -/
theorem eqToHom_tensorW {P P' R' R'' : Word L} (h : Word.tensor P R' = Word.tensor P' R'') (hP : P = P')
    (hR : R' = R'') :
    eqToHom (congrArg Rd.w h) =
      (Rd.e P R').hom ≫ (eqToHom (congrArg Rd.w hP) ⊗ₘ eqToHom (congrArg Rd.w hR)) ≫ (Rd.e P' R'').inv := by
  subst hP hR
  simp

end SymPlGH.Evaluation.Ordinary.TypedRecord

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter splitC eqToHom_tensorW ofList)

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {n : ℕ} (σ : Fin n → PLetter L.period)
  (f : LineLetter L.period → Fin n) (hf : ∀ ℓ, σ (f ℓ) = some (CompiledLetter.ofLine ℓ))
  (x : Fin n) (hx : σ x = some CompiledLetter.even)

include hf in
/-- The word of a list of lines, letter by letter. -/
theorem ofList_lines : ∀ ls : List (LineLetter L.period),
    ofList σ (ls.map f) = roleWord (ls.map CompiledLetter.ofLine)
  | [] => rfl
  | ℓ :: ls => by
    show Word.tensor (.letter (σ (f ℓ))) _ = Word.tensor (.letter (some (CompiledLetter.ofLine ℓ))) _
    rw [hf ℓ, ofList_lines ls]

include hx in
/-- The word of the strand, letter by letter. -/
theorem ofList_strand : ofList σ [x] = roleWord [CompiledLetter.even] := by
  show Word.tensor (.letter (σ x)) .empty = Word.tensor (.letter (some CompiledLetter.even)) .empty
  rw [hx]

include hf hx in
/-- The word of a block, letter by letter. -/
theorem ofList_block : ∀ ls : List (LineLetter L.period), ofList σ (ls.map f ++ [x]) = blockOut ls
  | [] => ofList_strand σ x hx
  | ℓ :: ls => by
    show Word.tensor (.letter (σ (f ℓ))) _ = Word.tensor (.letter (some (CompiledLetter.ofLine ℓ))) _
    rw [hf ℓ]
    exact congrArg (Word.tensor _) (ofList_block ls)

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- The split of the empty word, transported along equalities. -/
theorem split_transport_nil {X X' : Word (PLetter L.period)} (h : X = X') (h0 : (Word.empty : Word (PLetter L.period)) =
    Word.empty) :
    eqToHom (congrArg R.w h) ≫ (λ_ (R.w X')).inv ≫ (R.e₀.inv ▷ R.w X') =
      ((λ_ (R.w X)).inv ≫ (R.e₀.inv ▷ R.w X)) ≫ (eqToHom (congrArg R.w h0) ⊗ₘ eqToHom (congrArg R.w h)) := by
  subst h
  simp

/-- The split of a nonempty word, transported along equalities. -/
theorem split_transport_cons {A A' U U' V V' X X' : Word (PLetter L.period)} (hA : A = A') (hU : U = U')
    (hV : V = V') (hX : X = X') (hAU : Word.tensor A U = Word.tensor A' U')
    (hAV : Word.tensor A V = Word.tensor A' V') (s : R.w U' ⟶ R.w V' ⊗ R.w X') (s' : R.w U ⟶ R.w V ⊗ R.w X)
    (ih : eqToHom (congrArg R.w hU) ≫ s = s' ≫ (eqToHom (congrArg R.w hV) ⊗ₘ eqToHom (congrArg R.w hX))) :
    eqToHom (congrArg R.w hAU) ≫ (R.e A' U').hom ≫ (𝟙 _ ⊗ₘ s) ≫ (α_ _ _ _).inv ≫ ((R.e A' V').inv ▷ R.w X') =
      ((R.e A U).hom ≫ (_ ◁ s') ≫ (α_ _ _ _).inv ≫ ((R.e A V).inv ▷ R.w X)) ≫
        (eqToHom (congrArg R.w hAV) ⊗ₘ eqToHom (congrArg R.w hX)) := by
  subst hA hU hV hX
  simp only [eqToHom_refl, Category.id_comp, tensorHom_id, id_whiskerRight, Category.comp_id] at ih ⊢
  subst ih
  simp

include hf hx in
/-- **The splitting of the reading of the word of a block is the split of the reading of an equal word.** -/
theorem splitR_eq_splitC : ∀ ls : List (LineLetter L.period),
    eqToHom (congrArg R.w (ofList_block σ f hf x hx ls)) ≫ splitR P words R ls =
      splitC R σ x (ls.map f) ≫
        (eqToHom (congrArg R.w (ofList_lines σ f hf ls)) ⊗ₘ eqToHom (congrArg R.w (ofList_strand σ x hx)))
  | [] => by
    rw [splitR_nil]
    exact split_transport_nil R (ofList_block σ f hf x hx []) rfl
  | ℓ :: ls => by
    rw [splitR_cons]
    exact split_transport_cons R (congrArg Word.letter (hf ℓ)) (ofList_block σ f hf x hx ls)
      (ofList_lines σ f hf ls) (ofList_strand σ x hx) (ofList_block σ f hf x hx (ℓ :: ls))
      (ofList_lines σ f hf (ℓ :: ls)) (splitR P words R ls) (splitC R σ x (ls.map f)) (splitR_eq_splitC ls)

end SymPlGH.Evaluation.Ordinary.Palette
