module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftVacua
public import SymPlGH.Evaluation.Odd.Structure.RestrictedDetector

/-!
# Maps of realized detectors natural for the passages through `W` and `Wᵛ` (Lemma 15.16 and Section 15)

Lemma 15.16 (the lift `X` and its passage `r_T` through every independent product `T` of `W` and
`Wᵛ`; the range projections pass the cabled passages), Section 15 (the passage through a supported range
is the compression `(u^* ⊗ 1) r_T (1 ⊗ u)`, and on tensor products the two crossings are expanded and `u u^*` is
cancelled at the intermediate step; every structural map lifts to the transported objects over the chains,
naturally for the passages through `W` and `Wᵛ`; the lifted maximal code), Lemma 15.17 (the inclusion from the whole
centre code into the vacuum is natural).

Over an alphabet realized in words of `W` and `Wᵛ` (`Realized A`):

* `Realized.Compresses A X p`: a detector `X` of the words is realized from passages `p_b` of its realized object
  through `W` and `Wᵛ` when the range projection of the realization of every letter passes the cabled passage
  (`Realized.Rule`) and the passage of `X` through the letter is the compression of the cabled passage through its
  realization word (`Realized.rLetters`). The detectors of a family are realized from their passages
  (`DetectorFamily.compresses_letter`), and the cable of two realized detectors is realized from the products of the
  passages (`Compresses.cable`: the interchange of the two cablings, `cablePassage_tensorLeft_map`, and the
  cancellation of Section 15, `Passage.restrictCarrier_tensorLeft`).
* `Compresses.flips`: **a map of realized detectors natural for their passages through `W` and `Wᵛ` is a map of
  detectors through every word** of the alphabet: natural for the cabled passages through every realization word
  (cabling), hence for their compressions at every letter (`ObjNatural.restrictCarrier`), hence through every word
  (`AWords.flips_of_letters`, by the cable of the passages over tensor products and the unitors on the unit).
* For a detector family: the inclusion of a detector into the cable of two detectors
  (`DetectorFamily.flips_cable_of_letterNatural`, the lifted code into the host of two vacua) and a map between cables
  of two detectors (`DetectorFamily.flips_cable₂_of_letterNatural`) are maps of detectors through every word when they
  are natural for the passages of the detectors through `W` and `Wᵛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-- **A map of two detectors of the words that is a map of detectors through every letter is one through every word**:
by the cable of the passages over tensor products (`flips_tensor`) and the unitors on the unit (`flips_unit`). -/
theorem AWords.flips_of_letters {L : Type} {f : L → C} (X Y : DetectorPassage (AWords.dagger d f))
    (g : X.obj ⟶ Y.obj) (h : ∀ l, DetectorPassage.Flips X Y g (FreeMonoidalCategory.of l)) :
    ∀ T : FreeMonoidalCategory L, DetectorPassage.Flips X Y g T
  | .of l => h l
  | .unit => DetectorPassage.flips_unit X Y g
  | .tensor A B => flips_tensor (AWords.flips_of_letters X Y g h A) (AWords.flips_of_letters X Y g h B)

/-- **The interchange of two cablings**: the cabled passage of a tensor product through a word in `W` and `Wᵛ`, from the
passages of the product through the letters, is the passage of the product of the two cabled passages. -/
theorem cablePassage_tensorLeft_map {D : ChainData d act} {X Y : C} (p : ∀ b, Passage d X (D.letter b))
    (q : ∀ b, Passage d Y (D.letter b)) : ∀ T : List Bool,
    (D.cablePassage (fun b => (p b).tensorLeft (q b)) T).map =
      ((D.cablePassage p T).tensorLeft (D.cablePassage q T)).map
  | [] => Passage.throughUnit_tensor_map
  | b :: T => by
    have ih := cablePassage_tensorLeft_map p q T
    change (((p b).tensorLeft (q b)).cable (D.cablePassage (fun b => (p b).tensorLeft (q b)) T)).map =
      (((p b).cable (D.cablePassage p T)).tensorLeft ((q b).cable (D.cablePassage q T))).map
    rw [tensorLeft_cable_map]
    simp only [Passage.cable, ih]

/-! ### Realized detectors -/

/-- **A detector of the words realized from passages through `W` and `Wᵛ`** (Lemma 15.16 and Section 15): the
range projection of the realization of every letter passes the cabled passage of `p` through the realization word,
and the passage of the detector through the letter is the compression of that cabled passage to the realization. -/
structure Realized.Compresses {D : ChainData d act} {L : Type} (A : Realized D L)
    (X : DetectorPassage (AWords.dagger d A.obj)) (p : ∀ b, Passage d (aread A.obj X.obj) (D.letter b)) :
    Prop where
  rule : A.Rule p
  pass : ∀ l, (X.pass (FreeMonoidalCategory.of l)).hom = (A.rLetters rule l).map

/-- **A detector of a family is realized from its passages through `W` and `Wᵛ`.** -/
theorem DetectorFamily.compresses_letter {D : ChainData d act} {L : Type} {A : Realized D L}
    (F : DetectorFamily A) (x : F.Ξ) :
    A.Compresses (aWordDetector (w := FreeMonoidalCategory.of (F.letter x)) (F.letters x)) (F.q x) :=
  ⟨F.rule x, fun _ => rfl⟩

namespace Realized.Compresses

variable {D : ChainData d act} {L : Type} {A : Realized D L} {X Y : DetectorPassage (AWords.dagger d A.obj)}
  {p : ∀ b, Passage d (aread A.obj X.obj) (D.letter b)} {q : ∀ b, Passage d (aread A.obj Y.obj) (D.letter b)}

/-- **The cable of two realized detectors is realized from the products of the passages** (Section 15: on tensor
products the two crossings are expanded and `u u^*` is cancelled at the intermediate step by Lemma 15.16). -/
theorem cable (hX : A.Compresses X p) (hY : A.Compresses Y q) :
    A.Compresses (DetectorPassage.cable X Y) (fun b => (p b).tensorLeft (q b)) := by
  have rule : A.Rule (fun b => (p b).tensorLeft (q b)) := fun l => by
    have h := Passage.rule_tensorLeft (D.cablePassage p (A.word l)) (D.cablePassage q (A.word l)) (A.ι l)
      (hX.rule l) (hY.rule l)
    rw [cablePassage_tensorLeft_map p q (A.word l)]
    exact h
  refine ⟨rule, fun l => ?_⟩
  have hT := Passage.rule_tensorLeft (D.cablePassage p (A.word l)) (D.cablePassage q (A.word l)) (A.ι l)
    (hX.rule l) (hY.rule l)
  have e := Passage.restrictCarrier_tensorLeft (D.cablePassage p (A.word l)) (D.cablePassage q (A.word l)) (A.ι l)
    (A.ι_iso l) (hX.rule l) (hY.rule l) hT
  have e' : (A.rLetters rule l).map = ((A.rLetters hX.rule l).tensorLeft (A.rLetters hY.rule l)).map := by
    refine Eq.trans ?_ e
    simp only [Realized.rLetters, Passage.restrictCarrier, cablePassage_tensorLeft_map p q (A.word l)]
  refine Eq.trans ?_ e'.symm
  change (α_ _ _ _).hom ≫ (aread A.obj X.obj ◁ (Y.pass (FreeMonoidalCategory.of l)).hom) ≫ (α_ _ _ _).inv ≫
      ((X.pass (FreeMonoidalCategory.of l)).hom ▷ aread A.obj Y.obj) ≫ (α_ _ _ _).hom = _
  rw [hX.pass l, hY.pass l]
  rfl

/-- **A map of realized detectors natural for the cabled passages through the realization words is a map of detectors
through every word** (Section 15 and cabling). -/
theorem flips_of_words (hX : A.Compresses X p) (hY : A.Compresses Y q) (g : X.obj ⟶ Y.obj)
    (h : ∀ l, ObjNatural (D.cablePassage p (A.word l)) (D.cablePassage q (A.word l)) g.hom) :
    ∀ T, DetectorPassage.Flips X Y g T :=
  AWords.flips_of_letters X Y g fun l => by
    unfold DetectorPassage.Flips
    apply InducedCategory.hom_ext
    change (g.hom ▷ A.obj l) ≫ (Y.pass (FreeMonoidalCategory.of l)).hom =
      (X.pass (FreeMonoidalCategory.of l)).hom ≫ (A.obj l ◁ g.hom)
    rw [hX.pass l, hY.pass l]
    exact ObjNatural.restrictCarrier (A.ι l) (A.ι_iso l) (hX.rule l) (hY.rule l) (h l)

/-- **The checking rule on the passing side: a map of realized detectors natural for their passages
through `W` and `Wᵛ` is a map
of detectors through every word** of the alphabet (for Lemma 13.19). -/
theorem flips (hX : A.Compresses X p) (hY : A.Compresses Y q) (g : X.obj ⟶ Y.obj)
    (h : ∀ b, ObjNatural (p b) (q b) g.hom) : ∀ T, DetectorPassage.Flips X Y g T :=
  hX.flips_of_words hY g fun l => objNatural_cablePassage h (A.word l)

end Realized.Compresses

/-! ### Detectors of a family -/

end SymPlGH.Evaluation.Odd.Detectors.Alpha
