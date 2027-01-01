module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeLiftTwist
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeCutBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeCrossBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPassRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The self-crossing of the lift word is the cable of the crossings of the two lifts (Lemma 15.16)

Lemma 15.16 (the passage of a realized detector through a word is the cabled passage
through its realization word, restricted to the realization), Lemma 15.16 (the realized alphabet).

* `selfCross_of_rincl`, `comp_eqToHom_of`: the compression of a cabled passage along a realization carried to a word
  is the passage through the word related to it by the realization;
* `transport_cablePassage`, `cablePassage_map_congr`: cabled passages through equal lists, and with equal letter maps;
* `RNatCell.treeList_eq`, `RNatCell.gradeLiftTreeCab_list`: the cable of the lift word through the tree of a list is
  its cabled passage through the list; `RNatCell.gradeLiftTreeCab_eq`: it is the cable `liftCab` of the word of the
  two lifts;
* `RNatCell.gradeLift_rule`: **the range projection of the inclusion of the lift word into the word of the
  realization list passes the cable of the lift word** (the projection rule over the whole bank,
  `liftPairCab_natural`);
* `RNatCell.pairLetter_map`, `RNatCell.pairWord_map`, `RNatCell.gradeLiftSelf_eq`: **the crossing of the lift word
  through itself, compressed from its passage through the realization word of the grade code, is the cable of the
  four crossings of the total-zero lifts of the two probes**;
* `RNatCell.gradeSortCode_selfPassMul`: **the passage of the grade code through its own word fixes its product on the
  range**, given that the product of the code of each probe absorbs the self-crossing of its total-zero lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

section SelfTransport

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {dg : MonoidalDagger 𝒞}

/-- **The compression of a cabled passage along a realization carried to a word** is the passage through the word
related to it by the realization. -/
theorem selfCross_of_rincl {A Wc Ww Wl : 𝒞} (r : A ⟶ Wc) (hr : r ≫ dg.adjoint r = 𝟙 A) (H : Wc = Ww)
    (H2 : Ww = Wl) (cabl : A ⊗ Wl ⟶ Wl ⊗ A) (cabc : A ⊗ Wc ⟶ Wc ⊗ A)
    (hcc : cabc = transportCross (H.trans H2) cabl) (Wd : A ⊗ A ⟶ A ⊗ A)
    (hrel : (A ◁ r) ≫ cabc = Wd ≫ (r ▷ A)) {ι : A ⟶ Ww} {L : A ⊗ Ww ⟶ Ww ⊗ A} (hι : ι = r ≫ eqToHom H)
    (hL : L = transportCross H2 cabl) :
    (A ◁ ι) ≫ L ≫ (dg.adjoint ι ▷ A) = Wd := by
  subst hι hL H H2
  simp only [transportCross, eqToHom_refl, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
    Category.comp_id] at hcc ⊢
  subst hcc
  rw [← Category.assoc, hrel, Category.assoc, ← comp_whiskerRight, hr, id_whiskerRight, Category.comp_id]

/-- A realization followed by a coherence, carried by a further coherence. -/
theorem comp_eqToHom_of {A B Wc Wm Ww : 𝒞} {a : A ⟶ B} {b : B ⟶ Wm} {c : A ⟶ Wc} {e1 : Wc = Wm} {e2 : Wm = Ww}
    (h : a ≫ b = c ≫ eqToHom e1) : a ≫ (b ≫ eqToHom e2) = c ≫ eqToHom (e1.trans e2) := by
  rw [← Category.assoc, h, Category.assoc, eqToHom_trans]

/-- The map of a cable of passages with given maps. -/
theorem cable_map_of {X Z₁ Z₂ : 𝒞} {p : Passage dg X Z₁} {q : Passage dg X Z₂} {P : X ⊗ Z₁ ⟶ Z₁ ⊗ X}
    {Q : X ⊗ Z₂ ⟶ Z₂ ⊗ X} (hp : p.map = P) (hq : q.map = Q) :
    (p.cable q).map = (α_ X Z₁ Z₂).inv ≫ (P ▷ Z₂) ≫ (α_ Z₁ X Z₂).hom ≫ (Z₁ ◁ Q) ≫ (α_ Z₁ Z₂ X).inv := by
  subst hp hq
  rfl

end SelfTransport

section ListTransport

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {d : MonoidalDagger 𝒞} {act : ActualClass d}

/-- **A cabled passage through a list carried to an equal list.** -/
theorem transport_cablePassage (D : ChainData d act) {A : 𝒞} (p : ∀ b, Passage d A (D.letter b))
    {l₁ l₂ : List Bool} (h : l₁ = l₂) (e : D.wordObj l₁ = D.wordObj l₂) :
    (D.cablePassage p l₁).map = transportCross e (D.cablePassage p l₂).map := by
  subst h
  simp [transportCross]

/-- Cabled passages with equal letter maps have equal maps. -/
theorem cablePassage_map_congr (D : ChainData d act) {A : 𝒞} {p p' : ∀ b, Passage d A (D.letter b)}
    (h : ∀ b, (p b).map = (p' b).map) : ∀ T, (D.cablePassage p T).map = (D.cablePassage p' T).map
  | [] => rfl
  | b :: T => by
    change (α_ _ _ _).inv ≫ ((p b).map ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ (D.cablePassage p T).map) ≫ (α_ _ _ _).inv =
      (α_ _ _ _).inv ≫ ((p' b).map ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ (D.cablePassage p' T).map) ≫ (α_ _ _ _).inv
    rw [h b, cablePassage_map_congr D h T]

end ListTransport

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.UReal Notation.CrossY_2 Notation.AlphY Notation.FullCY
  Notation.EActY Notation.RY Notation.LObjY

/-- The word of a tree of a list is the word of the list. -/
theorem treeList_eq : ∀ l : List Bool, Y.selfTreeObj (WireTree.ofList l) = (ExtCY).wordObj l
  | [] => rfl
  | _ :: l => congrArg₂ (· ⊗ ·) rfl (treeList_eq l)

set_option hygiene false in
local notation "WL" => ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range)

/-- **The cable of the lift word through the tree of a list is its cabled passage through the list**, carried along
the identification of the words. -/
theorem gradeLiftTreeCab_list (l : List Bool) :
    Y.gradeLiftTreeCab (WireTree.ofList l) =
      transportCross (Y.treeList_eq l) ((ExtCY).cablePassage (fun b => Y.gradeLiftPass b) l).map := by
  induction l with
  | nil => exact (transportCross_refl _).symm
  | cons b l ih =>
    have h := transport_cable (w := (Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range)
      (rfl : (ExtCY).letter b = (ExtCY).letter b) (Y.treeList_eq l) (Y.gradeLiftPass b).map
      ((ExtCY).cablePassage (fun b => Y.gradeLiftPass b) l).map
    have h₀ := transportCross_refl (w := WL) (Y.gradeLiftPass b).map
    have e : Y.gradeLiftTreeCab (WireTree.ofList (b :: l)) = (α_ _ _ _).inv ≫ ((Y.gradeLiftPass b).map ▷ _) ≫
        (α_ _ _ _).hom ≫ ((ExtCY).letter b ◁ Y.gradeLiftTreeCab (WireTree.ofList l)) ≫ (α_ _ _ _).inv := rfl
    have m := congrArg₂ (fun (A : (WL) ⊗ (ExtCY).letter b ⟶ (ExtCY).letter b ⊗ (WL))
        (B : (WL) ⊗ Y.selfTreeObj (WireTree.ofList l) ⟶ Y.selfTreeObj (WireTree.ofList l) ⊗ (WL)) =>
        (α_ (WL) ((ExtCY).letter b) (Y.selfTreeObj (WireTree.ofList l))).inv ≫
          (A ▷ Y.selfTreeObj (WireTree.ofList l)) ≫
          (α_ ((ExtCY).letter b) (WL) (Y.selfTreeObj (WireTree.ofList l))).hom ≫ ((ExtCY).letter b ◁ B) ≫
          (α_ ((ExtCY).letter b) (Y.selfTreeObj (WireTree.ofList l)) (WL)).inv) h₀.symm ih
    exact e.trans (m.trans h)

/-- The passages of the lift word through the letters are the products of the passages of the two lifts. -/
theorem gradeLiftPass_map (b : Bool) :
    (Y.gradeLiftPass b).map =
      (((Y.codeLifts (.inr true)).letterPassage b).tensorLeft ((Y.codeLifts (.inr false)).letterPassage b)).map :=
  Structure.tensorLeft_maps_congr (Y.codeLetters_inl_map (.inr true) b) (Y.codeLetters_inl_map (.inr false) b)

/-- The cable of the lift word through a tree of letters is the cable of the passages of the word of the two lifts. -/
theorem gradeLiftTreeCab_eq : ∀ x : WireTree,
    Y.gradeLiftTreeCab x = Y.liftCab (Y.liftPairPass (.inr true) (.inr false)) x
  | .unit => rfl
  | .letter _ => rfl
  | .tensor x y => by
    have e1 : Y.gradeLiftTreeCab (.tensor x y) = (α_ _ _ _).inv ≫ (Y.gradeLiftTreeCab x ▷ Y.selfTreeObj y) ≫
        (α_ _ _ _).hom ≫ (Y.selfTreeObj x ◁ Y.gradeLiftTreeCab y) ≫ (α_ _ _ _).inv := rfl
    have e2 : Y.liftCab (Y.liftPairPass (.inr true) (.inr false)) (.tensor x y) = (α_ _ _ _).inv ≫
        (Y.liftCab (Y.liftPairPass (.inr true) (.inr false)) x ▷ Y.selfTreeObj y) ≫ (α_ _ _ _).hom ≫
        (Y.selfTreeObj x ◁ Y.liftCab (Y.liftPairPass (.inr true) (.inr false)) y) ≫ (α_ _ _ _).inv := rfl
    have m := congrArg₂ (fun (A : (WL) ⊗ Y.selfTreeObj x ⟶ Y.selfTreeObj x ⊗ (WL))
        (B : (WL) ⊗ Y.selfTreeObj y ⟶ Y.selfTreeObj y ⊗ (WL)) =>
        (α_ (WL) (Y.selfTreeObj x) (Y.selfTreeObj y)).inv ≫ (A ▷ Y.selfTreeObj y) ≫
          (α_ (Y.selfTreeObj x) (WL) (Y.selfTreeObj y)).hom ≫ (Y.selfTreeObj x ◁ B) ≫
          (α_ (Y.selfTreeObj x) (Y.selfTreeObj y) (WL)).inv) (gradeLiftTreeCab_eq x) (gradeLiftTreeCab_eq y)
    exact e1.trans (m.trans e2.symm)

variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)

set_option maxHeartbeats 270000 in
/-- **The range projection of the inclusion of the lift word passes the cable of the lift word through the word of
the realization list** (the projection rule over the whole bank). -/
theorem gradeLift_rule :
    (_ ◁ ((EDagY).adjoint (Y.gradeLiftAnchor Hd) ≫ Y.gradeLiftAnchor Hd)) ≫
        Y.gradeLiftTreeCab (WireTree.ofList (Y.sortList (Y.gradeSortCode Hd))) =
      Y.gradeLiftTreeCab (WireTree.ofList (Y.sortList (Y.gradeSortCode Hd))) ≫
        (((EDagY).adjoint (Y.gradeLiftAnchor Hd) ≫ Y.gradeLiftAnchor Hd) ▷ _) := by
  have hι : Y.gradeLiftAnchor Hd ∈ (EActY).actual :=
    (EActY).comp_mem Y.gradeLiftIncl_actual (Y.sortIota_actual _)
  let ψ : (RY).evalTree (WireTree.ofList (Y.sortList (Y.gradeSortCode Hd))) ⟶
      (RY).evalTree (WireTree.ofList (Y.sortList (Y.gradeSortCode Hd))) :=
    ObjectProperty.homMk (InducedCategory.homMk ((EDagY).adjoint (Y.gradeLiftAnchor Hd) ≫ Y.gradeLiftAnchor Hd))
  have hact : ψ.hom.hom ∈ (EActY).actual := (EActY).comp_mem ((EActY).adjoint_mem hι) hι
  have hA : (AlphY).realize ψ.hom.hom ∈ (FullCY).actual :=
    rangeLetterAct_mono (fun hf => Fine.pairOpenedAct_le _ hf) _ _
      (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hact)
  have hidem : ψ.hom.hom ≫ ψ.hom.hom = ψ.hom.hom :=
    (Category.assoc _ _ _).trans (congrArg ((EDagY).adjoint (Y.gradeLiftAnchor Hd) ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.gradeLiftAnchor Hd) (Y.gradeLiftAnchor_iso Hd)).trans
        (Category.id_comp _))))
  have hI : (AlphY).realize ψ.hom.hom ≫ (AlphY).realize ψ.hom.hom = (AlphY).realize ψ.hom.hom :=
    (Detectors.Alpha.Realized.realize_comp (AlphY) ψ.hom.hom ψ.hom.hom).symm.trans
      (congrArg (AlphY).realize hidem)
  have h := Y.liftPairCab_natural (.inr true) (.inr false) _ _ ψ
    (fun y _ => Y.codeLifts_projRule_full y _ _ hA hI)
  have q := Y.gradeLiftTreeCab_eq (WireTree.ofList (Y.sortList (Y.gradeSortCode Hd)))
  exact (congrArg (fun C => (_ ◁ ((EDagY).adjoint (Y.gradeLiftAnchor Hd) ≫ Y.gradeLiftAnchor Hd)) ≫ C =
    C ≫ (((EDagY).adjoint (Y.gradeLiftAnchor Hd) ≫ Y.gradeLiftAnchor Hd) ▷ _)) q).mpr h

open scoped Notation.HCY

/-- **The passage of the word of the two lifts through a lift is the pair of crossings of the two lifts through it.**
-/
theorem pairLetter_map (y : Bool ⊕ Bool) :
    (((Y.cellCodeAlphabet).rLetters (HCY).rule) (.inr (.inr y))).map =
      Codes.pairCross ((CrossY) (.inr true) y) ((CrossY) (.inr false) y) := by
  have rT := Passage.rule_tensorLeft _ _ _ ((Y.cellCodeFamily).rule (.inr true) (.inr (.inr y)))
    ((Y.cellCodeFamily).rule (.inr false) (.inr (.inr y)))
  have h1 : (((Y.cellCodeAlphabet).rLetters (HCY).rule) (.inr (.inr y))).map =
      ((((ExtCY).cablePassage ((Y.cellCodeFamily).q (.inr true)) ((Y.cellCodeAlphabet).word (.inr (.inr y)))).tensorLeft
        ((ExtCY).cablePassage ((Y.cellCodeFamily).q (.inr false)) ((Y.cellCodeAlphabet).word (.inr (.inr
            y))))).restrictCarrier
          ((Y.cellCodeAlphabet).ι (.inr (.inr y))) ((Y.cellCodeAlphabet).ι_iso (.inr (.inr y))) rT).map := by
    exact congrArg (fun z => (_ ◁ (Y.cellCodeAlphabet).ι (.inr (.inr y))) ≫ z ≫
      ((EDagY).adjoint ((Y.cellCodeAlphabet).ι (.inr (.inr y))) ▷ _))
      (Detectors.Alpha.cablePassage_tensorLeft_map (D := ExtCY) ((Y.cellCodeFamily).q (.inr true))
        ((Y.cellCodeFamily).q (.inr false)) _)
  exact h1.trans (Passage.restrictCarrier_tensorLeft _ _ _ _ ((Y.cellCodeFamily).rule (.inr true) (.inr (.inr y)))
    ((Y.cellCodeFamily).rule (.inr false) (.inr (.inr y))) rT)

/-- **The passage of the word of the two lifts through itself is the cable of the four crossings of the lifts.** -/
theorem pairWord_map :
    (((Y.cellCodeAlphabet).rLetters (HCY).rule).word gradeLiftWord).map =
      Codes.pairSelfCross ((CrossY) (.inr true) (.inr true)) ((CrossY) (.inr false) (.inr true))
        ((CrossY) (.inr true) (.inr false)) ((CrossY) (.inr false) (.inr false)) :=
  cable_map_of (Y.pairLetter_map (.inr true)) (Y.pairLetter_map (.inr false))

set_option maxRecDepth 4000 in
/-- **The crossing of the lift word through itself is the cable of the four crossings of the total-zero lifts of the
two probes** (Lemma 15.16 preamble): the inclusion of the lift word into the word of the realization list is its
realization over the alphabet of the lifts, along which the cabled passage through the realization word is related
to the passage of the word of the two lifts through itself. -/
theorem gradeLiftSelf_eq :
    Y.gradeLiftSelf Hd = Codes.pairSelfCross ((CrossY) (.inr true) (.inr true)) ((CrossY) (.inr false) (.inr true))
      ((CrossY) (.inr true) (.inr false)) ((CrossY) (.inr false) (.inr false)) :=
  by
  have hlist : (Y.cellCodeAlphabet).rword gradeLiftWord = Y.sortList (Y.gradeSortCode Hd) :=
    congrArg₂ (· ++ ·) (pw_two ((UReal) true).toReal.word) (pw_two ((UReal) false).toReal.word)
  have H : (ExtCY).wordObj ((Y.cellCodeAlphabet).rword gradeLiftWord) =
      Detectors.Alpha.aread (LObjY) ((RY).wire (Y.sortList (Y.gradeSortCode Hd))).obj :=
    (congrArg (ExtCY).wordObj hlist).trans (Y.sortWire_aread (Y.gradeSortCode Hd))
  have H2 : Detectors.Alpha.aread (LObjY) ((RY).wire (Y.sortList (Y.gradeSortCode Hd))).obj =
      (ExtCY).wordObj (Y.sortList (Y.gradeSortCode Hd)) := Y.treeList_eq _
  have hι : Y.gradeLiftAnchor Hd = (Y.cellCodeAlphabet).rincl gradeLiftWord ≫ eqToHom H :=
    comp_eqToHom_of Y.gradeLiftIncl_rincl
  have hcc : ((ExtCY).cablePassage (fun b => ((Y.cellCodeFamily).q (.inr true) b).tensorLeft
        ((Y.cellCodeFamily).q (.inr false) b)) ((Y.cellCodeAlphabet).rword gradeLiftWord)).map =
      transportCross (H.trans H2)
        ((ExtCY).cablePassage (fun b => Y.gradeLiftPass b) (Y.sortList (Y.gradeSortCode Hd))).map :=
    (transport_cablePassage (ExtCY) _ hlist (H.trans H2)).trans
      (congrArg (transportCross (H.trans H2))
        (cablePassage_map_congr (ExtCY) (fun b => (Y.gradeLiftPass_map b).symm) _))
  have hrel := (Y.cellCodeAlphabet).relates_rincl (HCY).rule gradeLiftWord
  unfold Passage.Relates at hrel
  have hL := Y.gradeLiftTreeCab_list (Y.sortList (Y.gradeSortCode Hd))
  have key := selfCross_of_rincl ((Y.cellCodeAlphabet).rincl gradeLiftWord) ((Y.cellCodeAlphabet).rincl_iso _) H H2
    _ _ hcc _ hrel hι hL
  exact key.trans Y.pairWord_map

/-- **The passage of the grade code through its own word fixes its product on the range** (Lemma 15.17), given that the
product of the code of each probe absorbs the self-crossing of its total-zero lift. -/
theorem gradeSortCode_selfPassMul (hR : Y.CodeSelfAbsorb true) (hL : Y.CodeSelfAbsorb false) :
    (Y.gradeSortCode Hd).SelfPassMul :=
  Y.gradeSortCode_selfPassMul_of Hd (Y.gradeLift_rule Hd)
    (Y.gradeLift_comm_of Hd hR hL (Y.gradeLiftMul_twist Hd) (congrArg _ (Y.gradeLiftSelf_eq Hd)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
