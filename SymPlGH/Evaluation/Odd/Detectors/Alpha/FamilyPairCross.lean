module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.FamilyWordSymmTwo
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossRealized
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedFlips
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftDualPass
public import SymPlGH.Evaluation.Odd.Detectors.Supported

/-!
# The realized double passage of two words of two detectors (Section 21)

Lemma 15.16 (the realizations of the letters in words of `W`, `Wᵛ`), Lemma 15.16 and Section 15 (the
crossings of the codes on their ranges are
the crossings of the lifts).

For a detector family whose letters have trivial double passages and two words `a b`, `a' b'` of two detectors,
realized in words of `W`, `Wᵛ` by `K = ι_a ⊗ ι_b` with range projection `Π = Kᴴ K`:

* `DetectorFamily.pairQ`, `DetectorFamily.pairQ_rule`: the passages of the word `a b` through the letters `W`, `Wᵛ`,
  pass `b`, then `a`, and the range projections of the realizations pass their cables;
* `DetectorFamily.pairLetters_word_eq`: the passage of the word `a b` through a word of detectors is the cable of
  these passages through its realization word, compressed by the realization;
* `DetectorFamily.pairRealPass`: the passage of the realized word `a b` through a word `T` of `W`, `Wᵛ`,
  `(Kᴴ ▷ T) r_T (T ◁ K)`;
* `DetectorFamily.pairRealPass_symm`: **the passage of the realized `a b` through the realization word of `a' b'`,
  followed by the passage back, is the identity on the ranges**,
  `(Π ⊗ Π') l (Π' ⊗ Π) l' (Π ⊗ Π') = Π ⊗ Π'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-- The maps of the cabled passages of two families of letter passages with equal maps are equal. -/
theorem ALetters.word_map_congr {L : Type} {f : L → C} {X : C} {p p' : ALetters d f X}
    (h : ∀ l, (p l).map = (p' l).map) : ∀ w, (p.word w).map = (p'.word w).map
  | .of l => h l
  | .unit => rfl
  | .tensor U V => by
    change ((p.word U).cable (p.word V)).map = ((p'.word U).cable (p'.word V)).map
    simp only [Passage.cable, ALetters.word_map_congr h U, ALetters.word_map_congr h V]

/-- An idempotent cut on the first factor absorbs the same cut on the right whiskering. -/
theorem tensorHom_whiskerLeft_idem {X Y : C} {e : X ⟶ X} {f : Y ⟶ Y} (hf : f ≫ f = f) :
    (e ⊗ₘ f) ≫ (X ◁ f) = e ⊗ₘ f := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← whiskerLeft_comp, hf]

/-- An idempotent cut on the first factor absorbs the same cut before it. -/
theorem whiskerRight_tensorHom_idem {X Y : C} {e : X ⟶ X} {f : Y ⟶ Y} (he : e ≫ e = e) :
    (e ▷ Y) ≫ (e ⊗ₘ f) = e ⊗ₘ f := by
  rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← comp_whiskerRight, he]

/-- The range projection of an isometry is idempotent. -/
theorem range_idem {X Y : C} {k : X ⟶ Y} (h : k ≫ d.adjoint k = 𝟙 X) :
    (d.adjoint k ≫ k) ≫ (d.adjoint k ≫ k) = d.adjoint k ≫ k := by
  rw [Category.assoc, ← Category.assoc k, h, Category.id_comp]

namespace DetectorFamily

variable {D : ChainData d act} {L : Type} {A : Realized D L} (F : DetectorFamily A)

/-- **The passages of the word `a b` of two detectors through the letters `W`, `Wᵛ`**: pass `b`, then `a`. -/
abbrev pairQ (a b : F.Ξ) (c : Bool) : Passage d (A.obj (F.letter a) ⊗ A.obj (F.letter b)) (D.letter c) :=
  (F.q a c).tensorLeft (F.q b c)

/-- The range projections of the realizations of the letters pass the cables of the passages of a word of two
detectors. -/
theorem pairQ_rule (a b : F.Ξ) : A.Rule (F.pairQ a b) := fun l => by
  rw [cablePassage_tensorLeft_map]
  exact Passage.rule_tensorLeft _ _ (A.ι l) (F.rule a l) (F.rule b l)

/-- The passages of the word `a b` through the letters of the alphabet are the compressions of the cables of its
passages through the letters `W`, `Wᵛ`. -/
theorem pairLetters_map (a b : F.Ξ) (l : L) :
    (F.pairLetters a b l).map = (A.rLetters (F.pairQ_rule a b) l).map := by
  have h := Passage.restrictCarrier_tensorLeft (D.cablePassage (F.q a) (A.word l))
    (D.cablePassage (F.q b) (A.word l)) (A.ι l) (A.ι_iso l) (F.rule a l) (F.rule b l)
    (Passage.rule_tensorLeft _ _ (A.ι l) (F.rule a l) (F.rule b l))
  refine h.symm.trans ?_
  change (_ ◁ A.ι l) ≫ ((D.cablePassage (F.q a) (A.word l)).tensorLeft (D.cablePassage (F.q b) (A.word l))).map ≫
      (d.adjoint (A.ι l) ▷ _) = (_ ◁ A.ι l) ≫ (D.cablePassage (F.pairQ a b) (A.word l)).map ≫ (d.adjoint (A.ι l) ▷ _)
  rw [cablePassage_tensorLeft_map]

/-- **The passage of the word `a b` through a word of the alphabet** is the cable of its passages through the letters
`W`, `Wᵛ` along the realization word, compressed by the realization. -/
theorem pairLetters_word_eq (a b : F.Ξ) (w : FreeMonoidalCategory L) :
    ((F.pairLetters a b).word w).map =
      (_ ◁ A.rincl w) ≫ (D.cablePassage (F.pairQ a b) (A.rword w)).map ≫ (d.adjoint (A.rincl w) ▷ _) :=
  (ALetters.word_map_congr (F.pairLetters_map a b) w).trans
    (A.word_map (F.pairQ_rule a b) w)

/-- The word of two detectors in the alphabet. -/
abbrev pairW (a b : F.Ξ) : FreeMonoidalCategory L :=
  FreeMonoidalCategory.of (F.letter a) ⊗ FreeMonoidalCategory.of (F.letter b)

/-- The realization of the word of two detectors. -/
abbrev pairIncl (a b : F.Ξ) : A.obj (F.letter a) ⊗ A.obj (F.letter b) ⟶ D.wordObj (A.rword (F.pairW a b)) :=
  A.rincl (F.pairW a b)

/-- The range projection of the realization of the word of two detectors, `Kᴴ K`. -/
abbrev pairRange (a b : F.Ξ) : D.wordObj (A.rword (F.pairW a b)) ⟶ D.wordObj (A.rword (F.pairW a b)) :=
  d.adjoint (F.pairIncl a b) ≫ F.pairIncl a b

/-- **The passage of the realized word of two detectors through a word** `T` in `W`, `Wᵛ`: `(Kᴴ ▷ T) r_T (T ◁ K)`. -/
def pairRealPass (a b : F.Ξ) (T : List Bool) :
    D.wordObj (A.rword (F.pairW a b)) ⊗ D.wordObj T ⟶ D.wordObj T ⊗ D.wordObj (A.rword (F.pairW a b)) :=
  (d.adjoint (F.pairIncl a b) ▷ D.wordObj T) ≫ (D.cablePassage (F.pairQ a b) T).map ≫
    (D.wordObj T ◁ F.pairIncl a b)

/-- The pair range projection of two detectors is idempotent. -/
theorem pairRange_idem (a b : F.Ξ) : F.pairRange a b ≫ F.pairRange a b = F.pairRange a b :=
  range_idem (A.rincl_iso (F.pairW a b))

/-- **(Section 15) on two realized words of two detectors**: the passage of the realized word `a b` through the
realization word of `a' b'`, followed by the passage back, is the identity on the ranges of the realizations,
`(Π ⊗ Π') l (Π' ⊗ Π) l' (Π ⊗ Π') = Π ⊗ Π'`, when the double passages of the letters of the family are trivial. -/
theorem pairRealPass_symm
    (cross : ∀ x y, (F.letters x (F.letter y)).map ≫ (F.letters y (F.letter x)).map = 𝟙 _) (a b a' b' : F.Ξ) :
    (F.pairRange a b ⊗ₘ F.pairRange a' b') ≫ F.pairRealPass a b (A.rword (F.pairW a' b')) ≫
        (F.pairRange a' b' ⊗ₘ F.pairRange a b) ≫ F.pairRealPass a' b' (A.rword (F.pairW a b)) ≫
          (F.pairRange a b ⊗ₘ F.pairRange a' b') =
      F.pairRange a b ⊗ₘ F.pairRange a' b' := by
  have hab₀ := congrArg InducedCategory.Hom.hom (F.pairWord_symm₂ cross a b a' b')
  have hab : ((F.pairLetters a b).word (F.pairW a' b')).map ≫ ((F.pairLetters a' b').word (F.pairW a b)).map =
      𝟙 _ := hab₀
  have hs := crossConj_symm (A.rincl_iso (F.pairW a' b')) (A.rincl_iso (F.pairW a b)) hab
  have sh₁ : (d.adjoint (F.pairIncl a b) ⊗ₘ d.adjoint (F.pairIncl a' b')) ≫
      ((F.pairLetters a b).word (F.pairW a' b')).map ≫ (F.pairIncl a' b' ⊗ₘ F.pairIncl a b) =
        (_ ◁ F.pairRange a' b') ≫ F.pairRealPass a b (A.rword (F.pairW a' b')) ≫ (F.pairRange a' b' ▷ _) :=
    (congrArg (fun t => (d.adjoint (F.pairIncl a b) ⊗ₘ d.adjoint (F.pairIncl a' b')) ≫ t ≫
      (F.pairIncl a' b' ⊗ₘ F.pairIncl a b)) (F.pairLetters_word_eq a b (F.pairW a' b'))).trans
      (crossConj_shape _ _ _ _ _)
  have sh₂ : (d.adjoint (F.pairIncl a' b') ⊗ₘ d.adjoint (F.pairIncl a b)) ≫
      ((F.pairLetters a' b').word (F.pairW a b)).map ≫ (F.pairIncl a b ⊗ₘ F.pairIncl a' b') =
        (_ ◁ F.pairRange a b) ≫ F.pairRealPass a' b' (A.rword (F.pairW a b)) ≫ (F.pairRange a b ▷ _) :=
    (congrArg (fun t => (d.adjoint (F.pairIncl a' b') ⊗ₘ d.adjoint (F.pairIncl a b)) ≫ t ≫
      (F.pairIncl a b ⊗ₘ F.pairIncl a' b')) (F.pairLetters_word_eq a' b' (F.pairW a b))).trans
      (crossConj_shape _ _ _ _ _)
  have e₁ := tensorHom_whiskerLeft_idem (e := F.pairRange a b) (F.pairRange_idem a' b')
  have e₂ := whiskerRight_tensorHom_idem (f := F.pairRange a b) (F.pairRange_idem a' b')
  have e₃ := tensorHom_whiskerLeft_idem (e := F.pairRange a' b') (F.pairRange_idem a b)
  have e₄ := whiskerRight_tensorHom_idem (f := F.pairRange a' b') (F.pairRange_idem a b)
  have step : (F.pairRange a b ⊗ₘ F.pairRange a' b') ≫ F.pairRealPass a b (A.rword (F.pairW a' b')) ≫
      (F.pairRange a' b' ⊗ₘ F.pairRange a b) ≫ F.pairRealPass a' b' (A.rword (F.pairW a b)) ≫
        (F.pairRange a b ⊗ₘ F.pairRange a' b') =
      (F.pairRange a b ⊗ₘ F.pairRange a' b') ≫
        ((_ ◁ F.pairRange a' b') ≫ F.pairRealPass a b (A.rword (F.pairW a' b')) ≫ (F.pairRange a' b' ▷ _)) ≫
        (F.pairRange a' b' ⊗ₘ F.pairRange a b) ≫
        ((_ ◁ F.pairRange a b) ≫ F.pairRealPass a' b' (A.rword (F.pairW a b)) ≫ (F.pairRange a b ▷ _)) ≫
        (F.pairRange a b ⊗ₘ F.pairRange a' b') := by
    simp only [Category.assoc]
    rw [reassoc_of% e₁, reassoc_of% e₂, reassoc_of% e₃, e₄]
  exact step.trans ((congrArg₂ (fun s t => (F.pairRange a b ⊗ₘ F.pairRange a' b') ≫ s ≫
    (F.pairRange a' b' ⊗ₘ F.pairRange a b) ≫ t ≫ (F.pairRange a b ⊗ₘ F.pairRange a' b')) sh₁.symm sh₂.symm).trans hs)

end DetectorFamily

end SymPlGH.Evaluation.Odd.Detectors.Alpha
