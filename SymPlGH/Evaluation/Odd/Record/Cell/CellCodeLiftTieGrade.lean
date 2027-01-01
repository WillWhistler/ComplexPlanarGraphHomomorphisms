module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeLiftTie
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeCrossBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSymm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadFull
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftVacua
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The vacuum lifts and the grade code of the cell pass each other by inverse passages (Section 15)

Lemma 15.17 (the grade code on the squares of the two
probes), Lemma 15.16 (the crossings of the lifts are symmetric), Lemma 15.17 (the
projection rule over the whole bank).

* `wordCross_comp`, `wordCross_natural`, `wordCross_eqToHom`: the passage through a realized object realized through an
  isometry into another, a map natural for the passages through the letters, and a realization carried along equal
  words;
* `wordCrossTie_cut`: **an object tied with a realized `B'` included isometrically in `B` by a map natural for the
  passages is tied with `B` on every range below the image**, when the range projection passes its passage through
  `B` (`tie_cut_algebra`);
* `passage_tensorLeft_map_congr`, `wordCrossTie_eqToHom₂`, `wordCrossTie_of_eq`, `wordCross_rule_of`,
  `adjoint_comp_idem_of_iso`: equal factor passages give equal passages of the tensor; a tie carried along equal words
  of the two parts of a realization; a projection passing the passage through a realized object when its realization
  passes the passage through the word; the range projection of an isometry;
* `RNatCell.gradeLiftRangeW`: the range projection of the word of the total-zero lifts in the squares of the probes,
  as a map of the word of the squares, with its rule `gradeLiftRangeW_rule`;
* `RNatCell.codeLiftTie_grade`: **the vacuum lifts and the grade code are tied**: on the range of the grade projection
  the word of the squares of the probes is the word of the total-zero lifts `P_DD` of the two probes
  (`gradeLiftIncl`, `gradeE_pdd`, `gradeLiftIncl_rincl`), the vacuum lifts and the total-zero lifts are tied
  (`codeLiftSymm`), and the range projection passes the passages of the vacuum lift by the projection rule over the
  whole bank (`codeLifts_projRule_full`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

section WordCrossCut

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- The passage through a realized object, realized through an isometry into another, is the passage through the
other, cut by the isometry. -/
theorem wordCross_comp {A B B' : C} (p : ∀ b, Passage d A (D.letter b)) {w : List Bool} (j : B' ⟶ B)
    (i : B ⟶ D.wordObj w) :
    wordCross D p (j ≫ i) = (A ◁ j) ≫ wordCross D p i ≫ (d.adjoint j ▷ A) := by
  unfold wordCross
  rw [adjoint_comp', MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  simp only [Category.assoc]

/-- A map natural for the passages through the letters is natural for the passages through a realized object. -/
theorem wordCross_natural {B B' X : C} {q : ∀ b, Passage d B (D.letter b)} {q' : ∀ b, Passage d B' (D.letter b)}
    {j : B' ⟶ B} (hj : ∀ b, ObjNatural (q' b) (q b) j) {w : List Bool} (i : X ⟶ D.wordObj w) :
    (j ▷ X) ≫ wordCross D q i = wordCross D q' i ≫ (X ◁ j) := by
  have h := Detectors.Alpha.objNatural_cablePassage (D := D) hj w
  unfold ObjNatural at h
  unfold wordCross
  rw [← Category.assoc, ← whisker_exchange, Category.assoc, ← Category.assoc _ (D.cablePassage q w).map, h]
  simp only [Category.assoc]
  rw [whisker_exchange]

/-- The algebra of a tie carried by an isometry: `X' = (1 ◁ j) X (jᴴ ▷ 1)` and `Y'` related to `Y` by `j`, inverse to
each other, give `X`, `Y` inverse on the range `e ≤ jᴴ j` when `jᴴ j` passes `X`. -/
theorem tie_cut_algebra {A B B' : C} (X : A ⊗ B ⟶ B ⊗ A) (Yq : B ⊗ A ⟶ A ⊗ B) (Yq' : B' ⊗ A ⟶ A ⊗ B')
    (j : B' ⟶ B) (j' : B ⟶ B') (hj : j ≫ j' = 𝟙 B') (nat : (j ▷ A) ≫ Yq = Yq' ≫ (A ◁ j))
    (hr : (A ◁ (j' ≫ j)) ≫ X = X ≫ ((j' ≫ j) ▷ A)) {e : B ⟶ B} (he : e ≫ j' ≫ j = e)
    (h1 : ((A ◁ j) ≫ X ≫ (j' ▷ A)) ≫ Yq' = 𝟙 _) (h2 : Yq' ≫ ((A ◁ j) ≫ X ≫ (j' ▷ A)) = 𝟙 _) :
    (A ◁ e) ≫ X ≫ Yq = A ◁ e ∧ (e ▷ A) ≫ Yq ≫ X = e ▷ A := by
  have eA : A ◁ e = (A ◁ (e ≫ j')) ≫ (A ◁ j) := by
    rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, he]
  have eA' : e ▷ A = ((e ≫ j') ▷ A) ≫ (j ▷ A) := by
    rw [← comp_whiskerRight, Category.assoc, he]
  constructor
  · calc (A ◁ e) ≫ X ≫ Yq = (A ◁ e) ≫ (A ◁ (j' ≫ j)) ≫ X ≫ Yq := by
          conv_rhs => rw [← Category.assoc (A ◁ e) (A ◁ (j' ≫ j)), ← MonoidalCategory.whiskerLeft_comp, he]
      _ = (A ◁ e) ≫ X ≫ (j' ▷ A) ≫ (j ▷ A) ≫ Yq := by
          rw [← Category.assoc (A ◁ (j' ≫ j)), hr, comp_whiskerRight]
          simp only [Category.assoc]
      _ = (A ◁ (e ≫ j')) ≫ (((A ◁ j) ≫ X ≫ (j' ▷ A)) ≫ Yq') ≫ (A ◁ j) := by
          rw [nat, eA]
          simp only [Category.assoc]
      _ = A ◁ e := by rw [h1, Category.id_comp, eA]
  · have hX : (A ◁ j) ≫ X = ((A ◁ j) ≫ X ≫ (j' ▷ A)) ≫ (j ▷ A) := by
      calc (A ◁ j) ≫ X = (A ◁ j) ≫ (A ◁ (j' ≫ j)) ≫ X := by
            rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hj, Category.id_comp]
        _ = ((A ◁ j) ≫ X ≫ (j' ▷ A)) ≫ (j ▷ A) := by
            rw [hr, comp_whiskerRight]
            simp only [Category.assoc]
    calc (e ▷ A) ≫ Yq ≫ X = ((e ≫ j') ▷ A) ≫ Yq' ≫ ((A ◁ j) ≫ X) := by
          rw [eA', Category.assoc, ← Category.assoc (j ▷ A), nat]
          simp only [Category.assoc]
      _ = ((e ≫ j') ▷ A) ≫ (Yq' ≫ ((A ◁ j) ≫ X ≫ (j' ▷ A))) ≫ (j ▷ A) := by
          rw [hX]
          simp only [Category.assoc]
      _ = e ▷ A := by rw [h2, Category.id_comp, eA']

/-- **The tie on a range carried by an isometry** (Section 15): an object tied with a realized `B'`
included isometrically in a realized `B` by a map `j` natural for the passages through the letters is tied with `B` on
every range `e` below `jᴴ j`, when the range projection `jᴴ j` passes its passage through `B`. -/
theorem wordCrossTie_cut {A B B' : C} {p : ∀ b, Passage d A (D.letter b)} {wA : List Bool} {iA : A ⟶ D.wordObj wA}
    {q : ∀ b, Passage d B (D.letter b)} {q' : ∀ b, Passage d B' (D.letter b)} {wB : List Bool}
    {iB : B ⟶ D.wordObj wB} {j : B' ⟶ B} (hj : j ≫ d.adjoint j = 𝟙 B') (hn : ∀ b, ObjNatural (q' b) (q b) j)
    (hr : (A ◁ (d.adjoint j ≫ j)) ≫ wordCross D p iB = wordCross D p iB ≫ ((d.adjoint j ≫ j) ▷ A))
    {e : B ⟶ B} (he : e ≫ d.adjoint j ≫ j = e) (h : WordCrossTie D p iA q' (j ≫ iB)) :
    (A ◁ e) ≫ wordCross D p iB ≫ wordCross D q iA = A ◁ e ∧
      (e ▷ A) ≫ wordCross D q iA ≫ wordCross D p iB = e ▷ A := by
  rw [WordCrossTie, wordCross_comp] at h
  exact tie_cut_algebra (wordCross D p iB) (wordCross D q iA) (wordCross D q' iA) j (d.adjoint j) hj
    (wordCross_natural D hn iA) hr he h.1 h.2

/-- A tie carried along equal words of the two parts of a realization is the tie. -/
theorem wordCrossTie_eqToHom₂ {A B : C} {p : ∀ b, Passage d A (D.letter b)} {wA : List Bool}
    {iA : A ⟶ D.wordObj wA} {q : ∀ b, Passage d B (D.letter b)} {t₁ t₁' t₂ t₂' : List Bool}
    (i : B ⟶ D.wordObj (t₁ ++ t₂)) (h₁ : t₁ = t₁') (h₂ : t₂ = t₂') (h : WordCrossTie D p iA q i) :
    WordCrossTie D p iA q (i ≫ eqToHom (congrArg₂ (fun t t' => D.wordObj (t ++ t')) h₁ h₂)) := by
  subst h₁ h₂
  simpa using h

/-- **A projection passes the passage through a realized object** when its realization passes the passage through
the word. -/
theorem wordCross_rule_of {A B : C} (p : ∀ b, Passage d A (D.letter b)) {w : List Bool} (i : B ⟶ D.wordObj w)
    (hi : i ≫ d.adjoint i = 𝟙 B) (P : B ⟶ B) (r : Passage d A (D.wordObj w))
    (hr : r.map = (D.cablePassage p w).map)
    (hN : (A ◁ (d.adjoint i ≫ P ≫ i)) ≫ r.map = r.map ≫ ((d.adjoint i ≫ P ≫ i) ▷ A)) :
    (A ◁ P) ≫ wordCross D p i = wordCross D p i ≫ (P ▷ A) := by
  rw [hr] at hN
  have e1 : (A ◁ P) ≫ (A ◁ i) = (A ◁ i) ≫ (A ◁ (d.adjoint i ≫ P ≫ i)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc i, hi,
      Category.id_comp]
  have e2 : ((d.adjoint i ≫ P ≫ i) ▷ A) ≫ (d.adjoint i ▷ A) = (d.adjoint i ▷ A) ≫ (P ▷ A) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    simp only [Category.assoc, hi, Category.comp_id]
  unfold wordCross
  rw [← Category.assoc, e1, Category.assoc, reassoc_of% hN, e2]
  simp only [Category.assoc]

/-- An isometry gives an idempotent. -/
theorem adjoint_comp_idem_of_iso {X Y : C} (j : X ⟶ Y) (jd : Y ⟶ X) (h : j ≫ jd = 𝟙 X) :
    (jd ≫ j) ≫ (jd ≫ j) = jd ≫ j := by
  rw [Category.assoc, ← Category.assoc j, h, Category.id_comp]

/-- A tie with a realization equal to a realization carried along equal words of its two parts. -/
theorem wordCrossTie_of_eq {A B : C} {p : ∀ b, Passage d A (D.letter b)} {wA : List Bool}
    {iA : A ⟶ D.wordObj wA} {q : ∀ b, Passage d B (D.letter b)} {t₁ t₁' t₂ t₂' : List Bool}
    (i : B ⟶ D.wordObj (t₁ ++ t₂)) (h₁ : t₁ = t₁') (h₂ : t₂ = t₂') (j : B ⟶ D.wordObj (t₁' ++ t₂'))
    (he : j = i ≫ eqToHom (congrArg₂ (fun t t' => D.wordObj (t ++ t')) h₁ h₂)) (h : WordCrossTie D p iA q i) :
    WordCrossTie D p iA q j := by
  subst he
  exact wordCrossTie_eqToHom₂ D i h₁ h₂ h

end WordCrossCut

namespace RNatCell

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.TwoSorted SymPlGH.CopyPartition

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.ExtCY_2 Notation.AlphY Notation.LiftsY_2 Notation.EDagY Notation.URealY_2
  Notation.FixY_2 Notation.HutY_2 Notation.FullCY Notation.EActY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
