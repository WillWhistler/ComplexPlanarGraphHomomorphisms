module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortRealized
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterMem
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of a code of the cell read at the pair (R5) (Section 15)

Lemma 15.17 (a code of the cell read at the pair of slots of the cell on the word of its
realization list), Section 15 (the half-passage of a new code at a letter of charge `±1`: the passage of the code
through the letter `W` or `Wᵛ` of its charge read at the pair, after the pins pass the letter).

For a code `c` of the cell (`CellSortCode`) and a period above `2`:

* `realize_sortPass`: the realization of the passage of `c` through a letter on the word of its realization list is
  the realization of the passage of its word, between the coherences of the realization words;
* `sortPass_cabRead`: its reading at the pair, in the coordinates of the opened word, is the reading `r̂ π` of the
  passage of the word of the code (`rhatPass`);
* `sortPass_read`: **(R5)**: the half-passage of the code at its opened word through a left letter of charge `±1` is
  the passage of the pins through the letter of its charge after the reading of the passage of the code;
* `sortRealized`: the code realized on the word of its realization list (`RealizedCode`), with its projection as its
  range and its projection, and its passages through the letters.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {dg : MonoidalDagger 𝒞} {act : ActualClass dg} (Dc : ChainData dg act)

/-- **A passage carried along a realization and conjugated by the realization of a word equal to a list**: the
realization through a letter of the passage carried along `f` followed by a coherence, at a word realized by a
coherence, is the realization of the passage at the realization of `f`, between the coherences of the words. -/
theorem realize_conj_letter {X Wc L : 𝒞} {T T' : List Bool} (b : Bool) (f : X ⟶ Dc.wordObj T)
    (gW : Wc ⟶ Dc.wordObj T') (e1 : Dc.wordObj T = Wc) (e2 : Wc = Dc.wordObj T') (hT : T' = T)
    (hg : gW = eqToHom e2) (u : L ⟶ Dc.wordObj [b]) (π : X ⊗ L ⟶ L ⊗ X) :
    dg.adjoint ((gW ⊗ₘ u) ≫ (Dc.appendIso T' [b]).inv) ≫
        (((dg.adjoint (f ≫ eqToHom e1) ▷ L) ≫ π ≫ (L ◁ (f ≫ eqToHom e1))) ≫
          ((u ⊗ₘ gW) ≫ (Dc.appendIso [b] T').inv)) =
      eqToHom (congrArg (fun T₀ => Dc.wordObj (T₀ ++ [b])) hT) ≫
        (dg.adjoint ((f ⊗ₘ u) ≫ (Dc.appendIso T [b]).inv) ≫ π ≫ ((u ⊗ₘ f) ≫ (Dc.appendIso [b] T).inv)) ≫
        eqToHom (congrArg (fun T₀ => Dc.wordObj ([b] ++ T₀)) hT.symm) := by
  subst hg
  subst hT
  subst e2
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, LiftDagger.adjoint_comp',
    bridge_adjoint_tensorHom, LiftDagger.adjoint_id', Category.assoc]
  rw [MonoidalCategory.tensorHom_def' (dg.adjoint f), MonoidalCategory.tensorHom_def' u f,
    MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
  simp only [Category.assoc]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.RY Notation.CRY_2 Notation.RngY Notation.BWY Notation.YB Notation.EWY
  Notation.WTY Notation.ExtCY_2 Notation.WAY

/-! ### The charges of the letters of the cell -/

/-- The charges of the letters `W`, `Wᵛ` of the cell: the left letters of charge `1` and `−1`. -/
theorem letterEquiv_wire (b : Bool) :
    Charged.letterEquiv period (Charged.chargeOf period (wireDLetter period b)) = (false, cond b (-1) 1) := by
  cases b
  · show Charged.letterEquiv period (Charged.chargeOf period (Charged.dletter period false Degree.one)) = _
    rw [Charged.chargeOf_dletter, Degree.charge_one, Charged.letter, Equiv.apply_symm_apply]
    rfl
  · show Charged.letterEquiv period (Charged.chargeOf period (Charged.dletter period false Degree.negOne)) = _
    rw [Charged.chargeOf_dletter, Degree.charge_negOne, Charged.letter, Equiv.apply_symm_apply]
    rfl

/-- **The letters `W`, `Wᵛ` of the cell have different charges**, at a period above `2`. -/
theorem wireDLetter_charge_inj (hper : 2 < period) {b₁ b₂ : Bool}
    (h : Charged.chargeOf period (wireDLetter period b₁) = Charged.chargeOf period (wireDLetter period b₂)) :
    b₁ = b₂ := by
  have key := congrArg (fun x => ((Charged.letterEquiv period x).2).val) h
  simp only [letterEquiv_wire] at key
  have h1 : 1 % period = 1 := Nat.mod_eq_of_lt (by omega)
  cases b₁ <;> cases b₂
  · rfl
  · exfalso
    simp only [Bool.cond_false, Bool.cond_true, ZMod.val_one_eq_one_mod, Charged.negOne_val, h1] at key
    omega
  · exfalso
    simp only [Bool.cond_false, Bool.cond_true, ZMod.val_one_eq_one_mod, Charged.negOne_val, h1] at key
    omega
  · rfl

/-- **The letter of the kept grade of a left letter of the charge of a letter of the cell is that letter.** -/
theorem letterOf_of_charge (hper : 2 < period) {a : Fin (Charged.dLetters period)} (ha : Charged.IsKeptD period a)
    {b : Bool} (hch : Charged.chargeOf period a = Charged.chargeOf period (wireDLetter period b)) :
    letterOf (Charged.keptGradeOf period (Charged.chargeOf period a) ha) = b := by
  have hl : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false := by
    rw [hch, letterEquiv_wire]
  exact wireDLetter_charge_inj hper ((chargeOf_left_wire ha hl).symm.trans hch)

/-- The carrier of a letter depends on its charge only. -/
theorem chargedDCarrier_of_charge {a a' : Fin (Charged.dLetters period)}
    (h : Charged.chargeOf period a = Charged.chargeOf period a') :
    chargedDCarrier period S.V S.W a = chargedDCarrier period S.V S.W a' := by
  unfold chargedDCarrier
  rw [h]

/-! ### The realization of the passages of a code on the word of its realization list -/

variable (c : CellSortCode Y)

/-- The realization list of the word of the realization list is the realization list. -/
theorem sortList_rword : (AlphY).rword ((RY).wire (Y.sortList c)).obj = Y.sortList c :=
  (congrArg (AlphY).rword (Y.sortWire_obj c)).trans (Record.rword_wire _ _ _ _ _ (Y.sortList c))

/-- **The realization of the passage of a code through a letter on the word of its realization list** is the
realization of the passage of the word of the code, between the coherences of the realization words. -/
theorem realize_sortPass (b : Bool) :
    (AlphY).realize (Y.sortPass c b).hom.hom =
      eqToHom (congrArg (fun T₀ => (ExtCY).wordObj (T₀ ++ [b])) (Y.sortList_rword c)) ≫
        (AlphY).realize (wordPass Y c.Pw b).hom ≫
        eqToHom (congrArg (fun T₀ => (ExtCY).wordObj ([b] ++ T₀)) (Y.sortList_rword c).symm) :=
  realize_conj_letter (ExtCY) b ((AlphY).rincl c.U) ((AlphY).rincl ((RY).wire (Y.sortList c)).obj)
    (Y.sortWire_aread c) (Y.sortWire_rword c) (Y.sortList_rword c) (Y.rincl_sortWire c) _ _

/-- The reading of a map between coherences of equal words is the reading of the map, reindexed. -/
theorem cellRead_eqToHom_conj' {A A' B B' : EWY} (h₁ : A' = A) (X : A ⟶ B) (h₂ : B = B') :
    (CRY) (eqToHom h₁ ≫ X ≫ eqToHom h₂) =
      ((CRY) X).submatrix (Prod.map id (cast (congrArg (fun Z : EWY => WTY Z) h₂).symm))
        (Prod.map id (cast (congrArg (fun Z : EWY => WTY Z) h₁))) := by
  subst h₁
  subst h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- **The reading of the passage of a code through a letter on the word of its realization list** is the reading of
the passage of the word of the code, reindexed along the coherences of the realization words. -/
theorem cellRead_sortPass (b : Bool) :
    (CRY) ((AlphY).realize (Y.sortPass c b).hom.hom) =
      ((CRY) ((AlphY).realize (wordPass Y c.Pw b).hom)).submatrix
        (Prod.map id (cast (congrArg (fun Z : EWY => WTY Z)
          (congrArg (fun T₀ => (ExtCY).wordObj ([b] ++ T₀)) (Y.sortList_rword c).symm)).symm))
        (Prod.map id (cast (congrArg (fun Z : EWY => WTY Z)
          (congrArg (fun T₀ => (ExtCY).wordObj (T₀ ++ [b])) (Y.sortList_rword c))))) :=
  (congrArg (CRY) (Y.realize_sortPass c b)).trans (Y.cellRead_eqToHom_conj' _ _ _)

/-- Concatenated coordinates of equal lists, with heterogeneously equal coordinates of the lists, are heterogeneously
equal: the letter first. -/
theorem wireAppend_letter_heq (b : Bool) {l₁ l₂ : List Bool} (hl : l₁ = l₂)
    (y : WTY ((ExtCY).wordObj [b])) (x₁ : WTY ((ExtCY).wordObj l₁)) (x₂ : WTY ((ExtCY).wordObj l₂))
    (hx : HEq x₁ x₂) : HEq ((WAY [b] l₁).symm (y, x₁)) ((WAY [b] l₂).symm (y, x₂)) := by
  subst hl
  rw [eq_of_heq hx]

/-- Concatenated coordinates of equal lists, with heterogeneously equal coordinates of the lists, are heterogeneously
equal: the letter last. -/
theorem wireAppend_letter_heq' (b : Bool) {l₁ l₂ : List Bool} (hl : l₁ = l₂)
    (y : WTY ((ExtCY).wordObj [b])) (x₁ : WTY ((ExtCY).wordObj l₁)) (x₂ : WTY ((ExtCY).wordObj l₂))
    (hx : HEq x₁ x₂) : HEq ((WAY l₁ [b]).symm (x₁, y)) ((WAY l₂ [b]).symm (x₂, y)) := by
  subst hl
  rw [eq_of_heq hx]

/-- The coordinates of the word of the realization list are heterogeneously the coordinates of the opened word. -/
theorem sortCoords_heq' (x : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y c.U)) :
    HEq ((Y.sortCoords c).symm x) (cellKeptEquiv Y c.U x) :=
  (cast_heq _ _).symm.trans (heq_of_eq (Y.sortCoords_cast c x))

/-- **The reading of the passage of a code through a letter, cabled at the letter, is the reading `r̂ π` of the
passage of its word** (for Lemma 15.17), in the coordinates of the opened word. -/
theorem sortPass_cabRead (b : Bool) :
    (RY).cabRead (Y.sortCoords c) (Y.sortPass c) (.letter b) = rhatPass Y c.Pw b := by
  ext ⟨p, y, w⟩ ⟨⟨p', w'⟩, y'⟩
  have h := congrFun (congrFun (Y.cellRead_sortPass c b)
    (cellPairEquiv Y p, ((WAY) [b] ((AlphY).rword ((RY).wire (Y.sortList c)).obj)).symm
      ((cellWireLetterEquiv Y b).symm y, (Y.sortCoords c).symm w)))
    (cellPairEquiv Y p', ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) [b]).symm
      ((Y.sortCoords c).symm w', (cellWireLetterEquiv Y b).symm y'))
  have hr : cast (congrArg (fun Z : EWY => WTY Z)
        (congrArg (fun T₀ => (ExtCY).wordObj ([b] ++ T₀)) (Y.sortList_rword c).symm)).symm
        (((WAY) [b] ((AlphY).rword ((RY).wire (Y.sortList c)).obj)).symm
          ((cellWireLetterEquiv Y b).symm y, (Y.sortCoords c).symm w)) =
      ((WAY) [b] (Y.sortList c)).symm ((cellWireLetterEquiv Y b).symm y, cellKeptEquiv Y c.U w) :=
    eq_of_heq ((cast_heq _ _).trans (Y.wireAppend_letter_heq b (Y.sortList_rword c) _ _ _ (Y.sortCoords_heq' c w)))
  have hc : cast (congrArg (fun Z : EWY => WTY Z)
        (congrArg (fun T₀ => (ExtCY).wordObj (T₀ ++ [b])) (Y.sortList_rword c)))
        (((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) [b]).symm
          ((Y.sortCoords c).symm w', (cellWireLetterEquiv Y b).symm y')) =
      ((WAY) (Y.sortList c) [b]).symm (cellKeptEquiv Y c.U w', (cellWireLetterEquiv Y b).symm y') :=
    eq_of_heq ((cast_heq _ _).trans
      (Y.wireAppend_letter_heq' b (Y.sortList_rword c) _ _ _ (Y.sortCoords_heq' c w')))
  refine h.trans ?_
  exact congrArg₂ ((CRY) ((AlphY).realize (wordPass Y c.Pw b).hom)) (Prod.ext rfl hr) (Prod.ext rfl hc)

/-- **The opened code of a code of the cell given at its left letters**, at a period above `2`. -/
abbrev sortOpened (hper : 2 < period) : OpenedCode S := (c.leftCode hper).toOpenedCode Y.M Y.conj Y.keep Y.xfer

/-- The opened word of the code is the word of its realization list. -/
theorem sortOpened_word (hper : 2 < period) : (Y.sortOpened c hper).word = wireKept period (Y.sortList c) :=
  rfl

/-- **(R5): the half-passage of a code of the cell at a letter of charge `±1`** (for Lemma 15.17):
the half-passage of the
code at its opened word through a left letter of the charge of the letter `W` or `Wᵛ` is the passage of the pins
through the letter after the reading of the passage of the code through the letter on the word of its realization
list. -/
theorem sortPass_read (hper : 2 < period) (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (b : Bool) (hch : Charged.chargeOf period a = Charged.chargeOf period (wireDLetter period b)) :
    (Y.sortOpened c hper).passA a ha =
      Fine.passInMat (wireTreePass S (.letter b))
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (Y.sortOpened c hper).word) *
        (RY).cabRead (wireWordCoords (RY) (Y.sortList c) (Y.sortOpened_word c hper)) (Y.sortPass c) (.letter b) := by
  have hl : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false := by
    rw [hch, letterEquiv_wire]
  have e1 : (Y.sortOpened c hper).passA a ha = letterPassA Y c.Pw b a := by
    refine ((c.leftCode hper).passAt_left a ha hl).trans ?_
    change letterPassA Y c.Pw (letterOf (Charged.keptGradeOf period (Charged.chargeOf period a) ha)) a = _
    rw [letterOf_of_charge hper ha hch]
  have e2 : letterPassA Y c.Pw b a =
      Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W a))
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y c.U)) * rhatPass Y c.Pw b :=
    rfl
  have e3 := congrArg (fun M => Fine.passInMat (pairPassage M)
    (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y c.U)) * rhatPass Y c.Pw b)
    (chargedDCarrier_of_charge (S := S) hch)
  have e4 := congrArg (fun M => Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b)))
    (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y c.U)) * M) (Y.sortPass_cabRead c b).symm
  exact e1.trans (e2.trans (e3.trans e4))

/-! ### The code realized on the word of its realization list -/

open scoped Notation.EActY

/-- The realization of the word of a code in the word of its realization list is actual. -/
theorem sortIota_actual : (Y.sortIota c).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((AlphY).rincl_actual c.U) (ReadWords.eqToHom_mem (EActY) _)

/-- The sort projection is actual. -/
theorem sortProj_actual : (Y.sortProj c).hom.hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).adjoint_mem (Y.sortIota_actual c)) ((EActY).comp_mem c.K.he (Y.sortIota_actual c))

/-- The sort passages are actual. -/
theorem sortPass_actual (b : Bool) : (Y.sortPass c b).hom.hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerRight_mem _ ((EActY).adjoint_mem (Y.sortIota_actual c)))
    ((EActY).comp_mem (c.Pw.pass_actual b) ((EActY).whiskerLeft_mem _ (Y.sortIota_actual c)))

/-- **(R2): the projection of the code read at the pair** (Lemma 15.17): the projection of the code on the word of its
realization list reads, in the coordinates of the opened word, as the projection of the code on its range. -/
theorem sort_proj_read : c.K.embR * c.K.codeR.P * c.K.embRᴴ =
    ((RY).read (Y.sortProj c)).submatrix (Prod.map id (Y.sortCoords c).symm)
      (Prod.map id (Y.sortCoords c).symm) :=
  (Y.cellWordCode_projR_eq c.K).trans (c.K.embR_range.symm.trans (Y.sort_range_read c))

/-- **A code of the cell realized on the word of its realization list** (for Lemma 15.17), at a
period above `2`: its projection carried to the word of the list as its range and its projection, its passages
through the letters carried to the word of the list, read at the pair as the range, the projection and the
half-passages of the code. -/
def sortRealized (hper : 2 < period) :
    RealizedCode (RY) (Y.sortOpened c hper) where
  l := Y.sortList c
  word := Y.sortOpened_word c hper
  range := Y.sortProj c
  proj := Y.sortProj c
  pass := Y.sortPass c
  range_act := Y.sortProj_actual c
  proj_act := Y.sortProj_actual c
  pass_act := Y.sortPass_actual c
  range_read := Y.sort_range_read c
  proj_read := Y.sort_proj_read c
  pass_read a ha b h := Y.sortPass_read c hper a ha b h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
