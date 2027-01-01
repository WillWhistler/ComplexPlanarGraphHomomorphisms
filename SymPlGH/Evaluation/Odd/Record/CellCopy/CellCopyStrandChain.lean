module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyIdsPair
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotWhisker
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The realized passage of a letter through a letter, transported to the base words, wire by wire
(Lemmas 15.16 and 15.17)

Lemma 15.16 (the passage of a lift through a letter is the range projection, the cable of its
passages through the wires of the word of the letter, and the range projection), Lemma 15.17 (at the
pair of the cell the transported lift is the lift).

* `realizedLetterCable`, `letterProjLeft`, `letterProjRight`, `letterCore`, `realize_rLetters_letter`: **the
  realization of the passage of a letter `lx` through a letter `l` is the range projection of `l` beside `lx`, the
  realized cable of `lx` through the word of `l`, and the range projection on the other side**;
* `realizedWireCable`, `realizedLetterCable_cons`: the realized cable through `b :: T` is the realized passage through
  `b` beside `T`, then `b` beside the realized cable through `T`;
* `extHom_associator_inv_of_coiso`, `extHom_realizedLetterCable_cons`, `extHom_realize_rLetters`: their transports to
  the base words;
* `heq_cons_shape`, `heq_comp5`, `submatrix_cast_self₂`: heterogeneous equalities of cables and composites, and casts
  of coordinates;
* `heq_strandWire_*`, `heq_strandNil_*`: at the pair of the cell the transported realized passages of each vacuum lift
  through the wires and through the empty word are those of the cell;
* `carriedAt_pair₀_strandWireChain_*`: **the passage of the strand of each vacuum lift through a letter of the wire is
  carried to the pair of the cell**, piece by piece.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker



namespace RNatCell

without_info_trees
open scoped Notation.YB_2
without_info_trees
open scoped Notation.PcY_2
without_info_trees
open scoped Notation.FExtY_2
without_info_trees
open scoped Notation.FSidesY_2
without_info_trees
open scoped Notation.FUnitY
without_info_trees
open scoped Notation.FVacY_2
without_info_trees
open scoped Notation.FRngY_2
without_info_trees
open scoped Notation.FAlphY
without_info_trees
open scoped Notation.FObjY_2
without_info_trees
open scoped Notation.FFixY
without_info_trees
open scoped Notation.FHutY
without_info_trees
open scoped Notation.FLawY
without_info_trees
open scoped Notation.AlphY_2
without_info_trees
open scoped Notation.ExtCY
without_info_trees
open scoped Notation.RngY_2
without_info_trees
open scoped Notation.CBaseY
without_info_trees
open scoped Notation.LObjY_2
without_info_trees
open scoped SymPlGH.Evaluation.Odd.Record.Notation.CTY
without_info_trees
open scoped Notation.FBWY_2
without_info_trees
set_option hygiene false in
local macro "BWY" : term => `(ReadWords.baseWord (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base))
without_info_trees
open scoped Notation.FWAY_2
without_info_trees
open scoped Notation.WAY_3
without_info_trees
set_option hygiene false in
local macro "UcY[" c:term ", " U:term "]" : term => `(copyWordAt Y $c $U)
without_info_trees
open scoped Notation.FmY_2
without_info_trees
set_option hygiene false in
local macro "ULY[" g:term "]" : term => `(famLetterTwist Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (copyUnit_hVV Y)
  (cellPair₀ Y) $g)
without_info_trees
set_option hygiene false in
local macro "BTY[" g:term ", " T:term "]" : term =>
  `(Fine.baseWordTwist Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (copyUnit_hVV Y) $g (PcY)
  (Fine.passesCarrier_word Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _
    (jointPass Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
      (cpass_whole Y.O.res Y.M.DR)))
  ((FBWY) ((FExtY).wordObj $T)))
without_info_trees
open scoped Notation.LiftsY
without_info_trees
open scoped Notation.URealY
without_info_trees
open scoped Notation.FixY
without_info_trees
open scoped Notation.HutY
without_info_trees
open scoped Notation.StrandY
without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)






























section RealizedLetter

open SymPlGH.Evaluation.Odd.Detectors.Alpha

without_info_trees
variable {Cg : Type*} [Category Cg] [MonoidalCategory Cg] [Preadditive Cg] [Linear ℂ Cg]
  [MonoidalPreadditive Cg] [MonoidalLinear ℂ Cg] {dg : MonoidalDagger Cg} {actg : ActualClass dg}
  {Dg : ChainData dg actg} {Lg : Type} (A : Realized Dg Lg) (lx : Lg)
  (q : ∀ b, Passage dg (A.obj lx) (Dg.letter b))

without_info_trees
/-- **The realized cable of a letter through a word in the wire**: the cabled passage of the letter `lx` through `T`,
on the realization of `lx`. -/
def realizedLetterCable (T : List Bool) :
    Dg.wordObj (A.word lx) ⊗ Dg.wordObj T ⟶ Dg.wordObj T ⊗ Dg.wordObj (A.word lx) :=
  (dg.adjoint (A.ι lx) ▷ Dg.wordObj T) ≫ (Dg.cablePassage q T).map ≫ (Dg.wordObj T ◁ A.ι lx)

without_info_trees
/-- The range projection of a letter `l` beside the realization of the letter `lx`, on the product word. -/
def letterProjLeft (l : Lg) : Dg.wordObj (A.word lx ++ A.word l) ⟶ Dg.wordObj (A.word lx ++ A.word l) :=
  (Dg.appendIso (A.word lx) (A.word l)).hom ≫ (𝟙 _ ⊗ₘ (dg.adjoint (A.ι l) ≫ A.ι l)) ≫
    (Dg.appendIso (A.word lx) (A.word l)).inv

without_info_trees
/-- The range projection of a letter `l` before the realization of the letter `lx`, on the product word. -/
def letterProjRight (l : Lg) : Dg.wordObj (A.word l ++ A.word lx) ⟶ Dg.wordObj (A.word l ++ A.word lx) :=
  (Dg.appendIso (A.word l) (A.word lx)).hom ≫ ((dg.adjoint (A.ι l) ≫ A.ι l) ⊗ₘ 𝟙 _) ≫
    (Dg.appendIso (A.word l) (A.word lx)).inv

without_info_trees
/-- **The realized cable of the letter `lx` through a word `T`, on the product words.** -/
def letterCore (T : List Bool) : Dg.wordObj (A.word lx ++ T) ⟶ Dg.wordObj (T ++ A.word lx) :=
  (Dg.appendIso (A.word lx) T).hom ≫ realizedLetterCable A lx q T ≫ (Dg.appendIso T (A.word lx)).inv

without_info_trees
/-- **The realized passage of a letter through a letter** (Section 15): the realization of the passage of the
letter `lx` through the letter `l` is the range projection of `l` beside `lx`, then the realized cable of `lx` through
the word of `l`, then the range projection of `l` on the other side. -/
theorem realize_rLetters_letter (rule : A.Rule q) (l : Lg) :
    A.realize (U := .tensor (.of lx) (.of l)) (V := .tensor (.of l) (.of lx)) ((A.rLetters rule) l).map =
      letterProjLeft A lx l ≫ letterCore A lx q (A.word l) ≫ letterProjRight A lx l := by
  have e1 : (dg.adjoint (A.ι lx) ⊗ₘ dg.adjoint (A.ι l)) ≫ (A.obj lx ◁ A.ι l) =
      (𝟙 _ ⊗ₘ (dg.adjoint (A.ι l) ≫ A.ι l)) ≫ (dg.adjoint (A.ι lx) ▷ Dg.wordObj (A.word l)) := by
    simp only [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp]
  have e2 : (dg.adjoint (A.ι l) ▷ A.obj lx) ≫ (A.ι l ⊗ₘ A.ι lx) =
      (Dg.wordObj (A.word l) ◁ A.ι lx) ≫ ((dg.adjoint (A.ι l) ≫ A.ι l) ⊗ₘ 𝟙 _) := by
    simp only [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp]
  change dg.adjoint ((A.ι lx ⊗ₘ A.ι l) ≫ (Dg.appendIso _ _).inv) ≫
      ((A.obj lx ◁ A.ι l) ≫ (Dg.cablePassage q (A.word l)).map ≫ (dg.adjoint (A.ι l) ▷ A.obj lx)) ≫
      ((A.ι l ⊗ₘ A.ι lx) ≫ (Dg.appendIso _ _).inv) = _
  rw [dg.adjoint_comp, Dg.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom']
  simp only [letterProjLeft, letterProjRight, letterCore, realizedLetterCable, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [reassoc_of% e1, reassoc_of% e2]

end RealizedLetter


section RealizedWire

open SymPlGH.Evaluation.Odd.Detectors.Alpha

without_info_trees
variable {Cg : Type*} [Category Cg] [MonoidalCategory Cg] [Preadditive Cg] [Linear ℂ Cg]
  [MonoidalPreadditive Cg] [MonoidalLinear ℂ Cg] {dg : MonoidalDagger Cg} {actg : ActualClass dg}
  {Dg : ChainData dg actg} {Lg : Type} (A : Realized Dg Lg) (lx : Lg)
  (q : ∀ b, Passage dg (A.obj lx) (Dg.letter b))

without_info_trees
/-- **The realized passage of a letter through one wire**: the passage of `lx` through the letter `b`, on the
realization of `lx`. -/
def realizedWireCable (b : Bool) :
    Dg.wordObj (A.word lx) ⊗ Dg.letter b ⟶ Dg.letter b ⊗ Dg.wordObj (A.word lx) :=
  (dg.adjoint (A.ι lx) ▷ Dg.letter b) ≫ (q b).map ≫ (Dg.letter b ◁ A.ι lx)

without_info_trees
/-- **The realized cable through a word is the cable of the realized passages through its wires**: through `b :: T`
it is the realized passage through `b` beside `T`, then `b` beside the realized cable through `T`. -/
theorem realizedLetterCable_cons (b : Bool) (T : List Bool) :
    realizedLetterCable A lx q (b :: T) =
      (α_ _ _ _).inv ≫ (realizedWireCable A lx q b ▷ Dg.wordObj T) ≫ (α_ _ _ _).hom ≫
        (Dg.letter b ◁ realizedLetterCable A lx q T) ≫ (α_ _ _ _).inv := by
  simp only [realizedLetterCable, realizedWireCable, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.comp_whiskerRight, A.ι_iso, MonoidalCategory.id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, associator_inv_naturality_right,
    ← associator_inv_naturality_left_assoc]
  change dg.adjoint (A.ι lx) ▷ (Dg.letter b ⊗ Dg.wordObj T) ≫ ((α_ _ _ _).inv ≫ ((q b).map ▷ _) ≫
    (α_ _ _ _).hom ≫ (_ ◁ (Dg.cablePassage q T).map) ≫ (α_ _ _ _).inv) ≫
      ((Dg.letter b ⊗ Dg.wordObj T) ◁ A.ι lx) = _
  simp only [Category.assoc]

end RealizedWire


section ExtCable

open SymPlGH.Evaluation.Odd.Detectors.Alpha

without_info_trees
set_option hygiene false in
local macro "BW[" u:term "]" : term =>
  `((ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) $u : ReadWords.Words read₀))
without_info_trees
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} {L₀ : Type}
  {read₀ : L₀ → BimCat Fr} {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := Fr)))}
  {L : Type} {B : L → BimCat Fr} {β : L → Word L₀} (j : ∀ a, B a ⟶ Words.real read₀ (β a))


without_info_trees
/-- **The transport to the base words of an inverse associator of words with unitary isometries into their base
words** is the inverse associator of the base words. -/
theorem extHom_associator_inv_of_coiso {u v w : ReadWords.Words (ReadWords.extRead act₀ B)} (hu : ExtCoiso j u)
    (hv : ExtCoiso j v) (hw : ExtCoiso j w) :
    ReadWords.extHom j (α_ u v w).inv =
      (@MonoidalCategoryStruct.associator (ReadWords.Words read₀) _ _
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) u)
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) v)
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) w)).inv := by
  have e1 := extHom_id_of_coiso j (u := (u ⊗ v) ⊗ w) ((hu.tensor _ hv).tensor _ hw)
  have e := extHom_associator_inv_comp j (𝟙 ((u ⊗ v) ⊗ w))
  rw [Category.comp_id, e1] at e
  erw [Category.comp_id] at e
  exact e

without_info_trees
variable (hj : ∀ a, j a ≫ (BimCat.bimMonoidalDagger (F := Fr)).adjoint (j a) = 𝟙 _)
  {dg : MonoidalDagger (ReadWords.Words (ReadWords.extRead act₀ B))} {actg : ActualClass dg}
  {Dg : ChainData dg actg} {Lg : Type} (A : Realized Dg Lg) (lx : Lg)
  (q : ∀ b, Passage dg (A.obj lx) (Dg.letter b))

without_info_trees
include hj in
/-- **The transport to the base words of the realized cable through `b :: T`** is the cable, on the base words, of
the transports of the realized passage through `b` and of the realized cable through `T`. -/
theorem extHom_realizedLetterCable_cons (b : Bool) (T : List Bool) (hw : ExtCoiso j (Dg.wordObj (A.word lx)))
    (hb : ExtCoiso j (Dg.letter b)) (hT : ExtCoiso j (Dg.wordObj T)) :
    ReadWords.extHom j (realizedLetterCable A lx q (b :: T)) =
      (@MonoidalCategoryStruct.associator (ReadWords.Words read₀) _ _ BW[Dg.wordObj (A.word lx)] BW[Dg.letter b]
          BW[Dg.wordObj T]).inv ≫
        @MonoidalCategoryStruct.whiskerRight (ReadWords.Words read₀) _ _ _ _
          (ReadWords.extHom j (realizedWireCable A lx q b)) BW[Dg.wordObj T] ≫
        (@MonoidalCategoryStruct.associator (ReadWords.Words read₀) _ _ BW[Dg.letter b] BW[Dg.wordObj (A.word lx)]
          BW[Dg.wordObj T]).hom ≫
        @MonoidalCategoryStruct.whiskerLeft (ReadWords.Words read₀) _ _ BW[Dg.letter b] _ _
          (ReadWords.extHom j (realizedLetterCable A lx q T)) ≫
        (@MonoidalCategoryStruct.associator (ReadWords.Words read₀) _ _ BW[Dg.letter b] BW[Dg.wordObj T]
          BW[Dg.wordObj (A.word lx)]).inv := by
  rw [realizedLetterCable_cons]
  refine (extHom_associator_inv_comp j _).trans (congrArg (_ ≫ ·) ?_)
  refine (ReadWords.extHom_comp hj _ _).trans (congrArg₂ (· ≫ ·) (extHom_whiskerRight_coiso j hT _) ?_)
  refine (extHom_associator_hom_comp j _).trans (congrArg (_ ≫ ·) ?_)
  exact (ReadWords.extHom_comp hj _ _).trans
    (congrArg₂ (· ≫ ·) (extHom_whiskerLeft_coiso j hb _) (extHom_associator_inv_of_coiso j hb hT hw))

end ExtCable


section HEqShapes

without_info_trees
variable {Cc : Type*} [Category Cc] [MonoidalCategoryStruct Cc]

without_info_trees
/-- Cables of heterogeneously equal maps between equal objects are heterogeneously equal. -/
theorem heq_cons_shape {a b t a' b' t' : Cc} (ha : a = a') (hb : b = b') (ht : t = t') {w : a ⊗ b ⟶ b ⊗ a}
    {w' : a' ⊗ b' ⟶ b' ⊗ a'} {r : a ⊗ t ⟶ t ⊗ a} {r' : a' ⊗ t' ⟶ t' ⊗ a'} (hw : HEq w w') (hr : HEq r r') :
    HEq ((α_ a b t).inv ≫ (w ▷ t) ≫ (α_ b a t).hom ≫ (b ◁ r) ≫ (α_ b t a).inv)
      ((α_ a' b' t').inv ≫ (w' ▷ t') ≫ (α_ b' a' t').hom ≫ (b' ◁ r') ≫ (α_ b' t' a').inv) := by
  subst ha hb ht
  obtain rfl := eq_of_heq hw
  obtain rfl := eq_of_heq hr
  rfl

without_info_trees
/-- Composites of five heterogeneously equal maps between equal objects are heterogeneously equal. -/
theorem heq_comp5 {o₀ o₁ o₂ o₃ o₄ o₅ p₀ p₁ p₂ p₃ p₄ p₅ : Cc} (h₀ : o₀ = p₀) (h₁ : o₁ = p₁) (h₂ : o₂ = p₂)
    (h₃ : o₃ = p₃) (h₄ : o₄ = p₄) (h₅ : o₅ = p₅) {f₁ : o₀ ⟶ o₁} {f₂ : o₁ ⟶ o₂} {f₃ : o₂ ⟶ o₃} {f₄ : o₃ ⟶ o₄}
    {f₅ : o₄ ⟶ o₅} {g₁ : p₀ ⟶ p₁} {g₂ : p₁ ⟶ p₂} {g₃ : p₂ ⟶ p₃} {g₄ : p₃ ⟶ p₄} {g₅ : p₄ ⟶ p₅}
    (e₁ : HEq f₁ g₁) (e₂ : HEq f₂ g₂) (e₃ : HEq f₃ g₃) (e₄ : HEq f₄ g₄) (e₅ : HEq f₅ g₅) :
    HEq (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅) (g₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ g₅) := by
  subst h₀ h₁ h₂ h₃ h₄ h₅
  obtain rfl := eq_of_heq e₁
  obtain rfl := eq_of_heq e₂
  obtain rfl := eq_of_heq e₃
  obtain rfl := eq_of_heq e₄
  obtain rfl := eq_of_heq e₅
  rfl

end HEqShapes

section ExtRealize

open SymPlGH.Evaluation.Odd.Detectors.Alpha

without_info_trees
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} {L₀ : Type}
  {read₀ : L₀ → BimCat Fr} {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := Fr)))}
  {L : Type} {B : L → BimCat Fr} {β : L → Word L₀} {j : ∀ a, B a ⟶ Words.real read₀ (β a)}
  (hj : ∀ a, j a ≫ (BimCat.bimMonoidalDagger (F := Fr)).adjoint (j a) = 𝟙 _)
  {dg : MonoidalDagger (ReadWords.Words (ReadWords.extRead act₀ B))} {actg : ActualClass dg}
  {Dg : ChainData dg actg} {Lg : Type} (A : Realized Dg Lg) (lx : Lg)
  (q : ∀ b, Passage dg (A.obj lx) (Dg.letter b))

without_info_trees
include hj in
/-- **The transport to the base words of the realized passage of a letter through a letter**: the transports of the
range projection, the comparison of the words, the realized cable, the inverse comparison and the range projection. -/
theorem extHom_realize_rLetters (rule : A.Rule q) (l : Lg) :
    ReadWords.extHom j (A.realize (U := .tensor (.of lx) (.of l)) (V := .tensor (.of l) (.of lx))
        ((A.rLetters rule) l).map) =
      ReadWords.extHom j (letterProjLeft A lx l) ≫ ReadWords.extHom j (Dg.appendIso (A.word lx) (A.word l)).hom ≫
        ReadWords.extHom j (realizedLetterCable A lx q (A.word l)) ≫
        ReadWords.extHom j (Dg.appendIso (A.word l) (A.word lx)).inv ≫ ReadWords.extHom j (letterProjRight A lx l) := by
  rw [realize_rLetters_letter A lx q rule l]
  simp only [letterCore]
  refine (ReadWords.extHom_comp hj _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (ReadWords.extHom_comp hj _ _).trans ?_
  refine (congrArg (· ≫ _) ((ReadWords.extHom_comp hj _ _).trans
    (congrArg (_ ≫ ·) (ReadWords.extHom_comp hj _ _)))).trans ?_
  simp only [Category.assoc]
  rfl

end ExtRealize


without_info_trees
/-- A matrix read through the casts of its coordinates along equalities of types with themselves. -/
theorem submatrix_cast_self₂ {X A B : Type} (hA : A = A) (hB : B = B) (M : Matrix (X × A) (X × B) ℂ) :
    M.submatrix ((Equiv.refl X).prodCongr (Equiv.cast hA).symm) ((Equiv.refl X).prodCongr (Equiv.cast hB).symm) =
      M := by
  cases hA
  cases hB
  rfl


without_info_trees
set_option hygiene false in
local macro "FFamY" : term => `(Detectors.Alpha.liftFamily (D := FExtY) (S := FSidesY) (side := id)
  (fun k => ((FUnitY) k).toReal) (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract)
  (FFixY) (FHutY) (FLawY))
without_info_trees
set_option hygiene false in
local macro "CFamY" : term => `(Detectors.Alpha.liftFamily (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
  (FixY) (HutY) Y.vacLaw)
without_info_trees
set_option hygiene false in
local macro "KX[" x:term "]" : term => `(cellLiftSide Y.M Y.O (cellPair₀ Y) $x)
without_info_trees
set_option hygiene false in
local macro "EF" : term => `(ReadWords.extHom (fun a => ((FRngY) a).j))
without_info_trees
set_option hygiene false in
local macro "EC" : term => `(ReadWords.extHom (fun a => ((RngY) a).j))


without_info_trees
set_option hygiene false in
local macro "crWord" : term => `(cell_wordObj_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

without_info_trees
set_option hygiene false in
local macro "crLetter" : term => `(cell_letter_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)


without_info_trees
set_option hygiene false in
local macro "LFX[" x:term "]" : term => `((FFamY).letter KX[$x])
without_info_trees
set_option hygiene false in
local macro "QFX[" x:term "]" : term => `((FFamY).q KX[$x])
without_info_trees
set_option hygiene false in
local macro "LCX[" x:term "]" : term => `((CFamY).letter $x)
without_info_trees
set_option hygiene false in
local macro "QCX[" x:term "]" : term => `((CFamY).q $x)

without_info_trees
set_option hygiene false in
local macro "PFL[" l:term "]" : term => `(cellLetterAtPair Y.M Y.O (cellPair₀ Y) $l)
without_info_trees
set_option hygiene false in
local macro "PCL[" l:term "]" : term => `(($l : Bool ⊕ (Bool ⊕ Bool)))

without_info_trees
set_option maxHeartbeats 2600000 in
/-- The realized passage of the lift `false` through the letter `false` of the wire, transported to the base words,
is that of the cell. -/
theorem heq_strandWire_false_false :
    HEq (EF (realizedWireCable (FAlphY) (LFX[false]) (QFX[false]) false))
      (EC (realizedWireCable (AlphY) (LCX[false]) (QCX[false]) false)) := by
  kernel_exact HEq.refl (EF (realizedWireCable (FAlphY) (LFX[false]) (QFX[false]) false))

without_info_trees
set_option maxHeartbeats 2900000 in
/-- The realized passage of the lift `false` through the letter `true` of the wire, transported to the base words,
is that of the cell. -/
theorem heq_strandWire_false_true :
    HEq (EF (realizedWireCable (FAlphY) (LFX[false]) (QFX[false]) true))
      (EC (realizedWireCable (AlphY) (LCX[false]) (QCX[false]) true)) := by
  kernel_exact HEq.refl (EF (realizedWireCable (FAlphY) (LFX[false]) (QFX[false]) true))

without_info_trees
set_option maxHeartbeats 2100000 in
/-- The realized cable of the lift `false` through the empty word, transported to the base words, is that of the
cell. -/
theorem heq_strandNil_false :
    HEq (EF (realizedLetterCable (FAlphY) (LFX[false]) (QFX[false]) []))
      (EC (realizedLetterCable (AlphY) (LCX[false]) (QCX[false]) [])) := by
  kernel_exact HEq.refl (EF (realizedLetterCable (FAlphY) (LFX[false]) (QFX[false]) []))

without_info_trees
set_option maxHeartbeats 2800000 in
/-- The realized passage of the lift `true` through the letter `false` of the wire, transported to the base words,
is that of the cell. -/
theorem heq_strandWire_true_false :
    HEq (EF (realizedWireCable (FAlphY) (LFX[true]) (QFX[true]) false))
      (EC (realizedWireCable (AlphY) (LCX[true]) (QCX[true]) false)) := by
  kernel_exact HEq.refl (EF (realizedWireCable (FAlphY) (LFX[true]) (QFX[true]) false))

without_info_trees
set_option maxHeartbeats 3100000 in
/-- The realized passage of the lift `true` through the letter `true` of the wire, transported to the base words,
is that of the cell. -/
theorem heq_strandWire_true_true :
    HEq (EF (realizedWireCable (FAlphY) (LFX[true]) (QFX[true]) true))
      (EC (realizedWireCable (AlphY) (LCX[true]) (QCX[true]) true)) := by
  kernel_exact HEq.refl (EF (realizedWireCable (FAlphY) (LFX[true]) (QFX[true]) true))

without_info_trees
set_option maxHeartbeats 2100000 in
/-- The realized cable of the lift `true` through the empty word, transported to the base words, is that of the
cell. -/
theorem heq_strandNil_true :
    HEq (EF (realizedLetterCable (FAlphY) (LFX[true]) (QFX[true]) []))
      (EC (realizedLetterCable (AlphY) (LCX[true]) (QCX[true]) [])) := by
  kernel_exact HEq.refl (EF (realizedLetterCable (FAlphY) (LFX[true]) (QFX[true]) []))

without_info_trees
set_option maxHeartbeats 300000 in
/-- The realized cable of the lift `false` through the word of the letter `false` of the wire, transported to the base
words, is that of the cell. -/
theorem heq_strandWireCore_false_false :
    HEq (EF (realizedLetterCable (FAlphY) (LFX[false]) (QFX[false]) [false]))
      (EC (realizedLetterCable (AlphY) (LCX[false]) (QCX[false]) [false])) := by
  have aF := extHom_realizedLetterCable_cons _ (fun a => ((FRngY) a).iso) (FAlphY) (LFX[false]) (QFX[false])
    false [] (copy_wordObj_coiso Y _) (copy_letter_coiso Y _) (copy_wordObj_coiso Y _)
  have aC := extHom_realizedLetterCable_cons _ (fun a => ((RngY) a).iso) (AlphY) (LCX[false]) (QCX[false])
    false [] ((crWord) _) ((crLetter) _) ((crWord) _)
  exact (heq_of_eq aF).trans ((heq_cons_shape rfl rfl rfl (heq_strandWire_false_false Y) (heq_strandNil_false Y)).trans
    (heq_of_eq aC).symm)

without_info_trees
set_option maxHeartbeats 400000 in
/-- The range projection of the letter `false` of the wire beside the lift `false`,
transported to the base words, is that of the cell. -/
theorem heq_strandProjL_false_wire_false :
    HEq (EF (letterProjLeft (FAlphY) (LFX[false]) (PFL[Sum.inl false])))
      (EC (letterProjLeft (AlphY) (LCX[false]) PCL[Sum.inl false])) := HEq.rfl

without_info_trees
set_option maxHeartbeats 300000 in
/-- The comparison of the words of the lift `false` and the letter `false` of the wire,
transported to the base words, is that of the cell. -/
theorem heq_strandAppend_false_wire_false :
    HEq (EF (((FExtY).appendIso ((FAlphY).word (LFX[false])) ((FAlphY).word (PFL[Sum.inl false]))).hom))
      (EC (((ExtCY).appendIso ((AlphY).word (LCX[false])) ((AlphY).word PCL[Sum.inl false])).hom)) := HEq.rfl

without_info_trees
/-- The inverse comparison of the words of the letter `false` of the wire and the lift `false`,
transported to the base words, is that of the cell. -/
theorem heq_strandAppendInv_false_wire_false :
    HEq (EF (((FExtY).appendIso ((FAlphY).word (PFL[Sum.inl false])) ((FAlphY).word (LFX[false]))).inv))
      (EC (((ExtCY).appendIso ((AlphY).word PCL[Sum.inl false]) ((AlphY).word (LCX[false]))).inv)) := HEq.rfl

without_info_trees
set_option maxHeartbeats 300000 in
/-- The range projection of the letter `false` of the wire before the lift `false`,
transported to the base words, is that of the cell. -/
theorem heq_strandProjR_false_wire_false :
    HEq (EF (letterProjRight (FAlphY) (LFX[false]) (PFL[Sum.inl false])))
      (EC (letterProjRight (AlphY) (LCX[false]) PCL[Sum.inl false])) := HEq.rfl

without_info_trees
set_option maxHeartbeats 400000 in
/-- **The passage of the strand of the lift `false` through the letter `false` of the wire, transported to the base
words, is that of the cell.** -/
theorem heq_strandLetter_false_wire_false :
    HEq (EF ((FAlphY).realize (copyStrandPassF Y false UcY[cellPair₀ Y, wireLetterWord Y false]).hom))
      (EC ((AlphY).realize ((StrandY false).pass (wireLetterWord Y false)).hom)) := by
  have eF := extHom_realize_rLetters (fun a => ((FRngY) a).iso) _ _ _ ((FFamY).rule KX[false])
    (PFL[Sum.inl false])
  have eC := extHom_realize_rLetters (fun a => ((RngY) a).iso) _ _ _ ((CFamY).rule false) PCL[Sum.inl false]
  refine HEq.trans (heq_of_eq eF) (HEq.trans ?_ (heq_of_eq eC).symm)
  exact heq_comp5 rfl rfl rfl rfl rfl rfl (heq_strandProjL_false_wire_false Y) (heq_strandAppend_false_wire_false Y)
    (heq_strandWireCore_false_false Y) (heq_strandAppendInv_false_wire_false Y) (heq_strandProjR_false_wire_false Y)

without_info_trees
/-- **The passage of the strand of the lift `false` of the cell through the letter `false` of the wire is carried to
the pair of the cell.** -/
theorem carriedAt_pair₀_strandWireChain_false_false :
    CarriedAt Y (cellPair₀ Y) ((StrandY false).pass (wireLetterWord Y false))
      (copyStrandPassF Y false UcY[cellPair₀ Y, wireLetterWord Y false]) := by
  have h := eq_of_heq (heq_strandLetter_false_wire_false Y)
  refine (carriedAt_pair₀_iff Y _ _).mpr ((submatrix_cast_self₂ _ _ _).trans ?_)
  have k := congrArg (fun m => OpenedCarrierData.wmat (Fine.wordTransport Y.O.res (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) _ _ m.hom)) h
  exact k

without_info_trees
set_option maxHeartbeats 300000 in
/-- The realized cable of the lift `false` through the word of the letter `true` of the wire, transported to the base
words, is that of the cell. -/
theorem heq_strandWireCore_false_true :
    HEq (EF (realizedLetterCable (FAlphY) (LFX[false]) (QFX[false]) [true]))
      (EC (realizedLetterCable (AlphY) (LCX[false]) (QCX[false]) [true])) := by
  have aF := extHom_realizedLetterCable_cons _ (fun a => ((FRngY) a).iso) (FAlphY) (LFX[false]) (QFX[false])
    true [] (copy_wordObj_coiso Y _) (copy_letter_coiso Y _) (copy_wordObj_coiso Y _)
  have aC := extHom_realizedLetterCable_cons _ (fun a => ((RngY) a).iso) (AlphY) (LCX[false]) (QCX[false])
    true [] ((crWord) _) ((crLetter) _) ((crWord) _)
  exact (heq_of_eq aF).trans ((heq_cons_shape rfl rfl rfl (heq_strandWire_false_true Y) (heq_strandNil_false Y)).trans
    (heq_of_eq aC).symm)

without_info_trees
set_option maxHeartbeats 400000 in
/-- The range projection of the letter `true` of the wire beside the lift `false`,
transported to the base words, is that of the cell. -/
theorem heq_strandProjL_false_wire_true :
    HEq (EF (letterProjLeft (FAlphY) (LFX[false]) (PFL[Sum.inl true])))
      (EC (letterProjLeft (AlphY) (LCX[false]) PCL[Sum.inl true])) := HEq.rfl

without_info_trees
set_option maxHeartbeats 300000 in
/-- The comparison of the words of the lift `false` and the letter `true` of the wire,
transported to the base words, is that of the cell. -/
theorem heq_strandAppend_false_wire_true :
    HEq (EF (((FExtY).appendIso ((FAlphY).word (LFX[false])) ((FAlphY).word (PFL[Sum.inl true]))).hom))
      (EC (((ExtCY).appendIso ((AlphY).word (LCX[false])) ((AlphY).word PCL[Sum.inl true])).hom)) := HEq.rfl

without_info_trees
/-- The inverse comparison of the words of the letter `true` of the wire and the lift `false`,
transported to the base words, is that of the cell. -/
theorem heq_strandAppendInv_false_wire_true :
    HEq (EF (((FExtY).appendIso ((FAlphY).word (PFL[Sum.inl true])) ((FAlphY).word (LFX[false]))).inv))
      (EC (((ExtCY).appendIso ((AlphY).word PCL[Sum.inl true]) ((AlphY).word (LCX[false]))).inv)) := HEq.rfl

without_info_trees
set_option maxHeartbeats 300000 in
/-- The range projection of the letter `true` of the wire before the lift `false`,
transported to the base words, is that of the cell. -/
theorem heq_strandProjR_false_wire_true :
    HEq (EF (letterProjRight (FAlphY) (LFX[false]) (PFL[Sum.inl true])))
      (EC (letterProjRight (AlphY) (LCX[false]) PCL[Sum.inl true])) := HEq.rfl

without_info_trees
set_option maxHeartbeats 400000 in
/-- **The passage of the strand of the lift `false` through the letter `true` of the wire, transported to the base
words, is that of the cell.** -/
theorem heq_strandLetter_false_wire_true :
    HEq (EF ((FAlphY).realize (copyStrandPassF Y false UcY[cellPair₀ Y, wireLetterWord Y true]).hom))
      (EC ((AlphY).realize ((StrandY false).pass (wireLetterWord Y true)).hom)) := by
  have eF := extHom_realize_rLetters (fun a => ((FRngY) a).iso) _ _ _ ((FFamY).rule KX[false])
    (PFL[Sum.inl true])
  have eC := extHom_realize_rLetters (fun a => ((RngY) a).iso) _ _ _ ((CFamY).rule false) PCL[Sum.inl true]
  refine HEq.trans (heq_of_eq eF) (HEq.trans ?_ (heq_of_eq eC).symm)
  exact heq_comp5 rfl rfl rfl rfl rfl rfl (heq_strandProjL_false_wire_true Y) (heq_strandAppend_false_wire_true Y)
    (heq_strandWireCore_false_true Y) (heq_strandAppendInv_false_wire_true Y) (heq_strandProjR_false_wire_true Y)

without_info_trees
/-- **The passage of the strand of the lift `false` of the cell through the letter `true` of the wire is carried to
the pair of the cell.** -/
theorem carriedAt_pair₀_strandWireChain_false_true :
    CarriedAt Y (cellPair₀ Y) ((StrandY false).pass (wireLetterWord Y true))
      (copyStrandPassF Y false UcY[cellPair₀ Y, wireLetterWord Y true]) := by
  have h := eq_of_heq (heq_strandLetter_false_wire_true Y)
  refine (carriedAt_pair₀_iff Y _ _).mpr ((submatrix_cast_self₂ _ _ _).trans ?_)
  have k := congrArg (fun m => OpenedCarrierData.wmat (Fine.wordTransport Y.O.res (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) _ _ m.hom)) h
  exact k

without_info_trees
set_option maxHeartbeats 300000 in
/-- The realized cable of the lift `true` through the word of the letter `false` of the wire, transported to the base
words, is that of the cell. -/
theorem heq_strandWireCore_true_false :
    HEq (EF (realizedLetterCable (FAlphY) (LFX[true]) (QFX[true]) [false]))
      (EC (realizedLetterCable (AlphY) (LCX[true]) (QCX[true]) [false])) := by
  have aF := extHom_realizedLetterCable_cons _ (fun a => ((FRngY) a).iso) (FAlphY) (LFX[true]) (QFX[true])
    false [] (copy_wordObj_coiso Y _) (copy_letter_coiso Y _) (copy_wordObj_coiso Y _)
  have aC := extHom_realizedLetterCable_cons _ (fun a => ((RngY) a).iso) (AlphY) (LCX[true]) (QCX[true])
    false [] ((crWord) _) ((crLetter) _) ((crWord) _)
  exact (heq_of_eq aF).trans ((heq_cons_shape rfl rfl rfl (heq_strandWire_true_false Y) (heq_strandNil_true Y)).trans
    (heq_of_eq aC).symm)

without_info_trees
set_option maxHeartbeats 400000 in
/-- The range projection of the letter `false` of the wire beside the lift `true`,
transported to the base words, is that of the cell. -/
theorem heq_strandProjL_true_wire_false :
    HEq (EF (letterProjLeft (FAlphY) (LFX[true]) (PFL[Sum.inl false])))
      (EC (letterProjLeft (AlphY) (LCX[true]) PCL[Sum.inl false])) := HEq.rfl

without_info_trees
set_option maxHeartbeats 300000 in
/-- The comparison of the words of the lift `true` and the letter `false` of the wire,
transported to the base words, is that of the cell. -/
theorem heq_strandAppend_true_wire_false :
    HEq (EF (((FExtY).appendIso ((FAlphY).word (LFX[true])) ((FAlphY).word (PFL[Sum.inl false]))).hom))
      (EC (((ExtCY).appendIso ((AlphY).word (LCX[true])) ((AlphY).word PCL[Sum.inl false])).hom)) := HEq.rfl

without_info_trees
/-- The inverse comparison of the words of the letter `false` of the wire and the lift `true`,
transported to the base words, is that of the cell. -/
theorem heq_strandAppendInv_true_wire_false :
    HEq (EF (((FExtY).appendIso ((FAlphY).word (PFL[Sum.inl false])) ((FAlphY).word (LFX[true]))).inv))
      (EC (((ExtCY).appendIso ((AlphY).word PCL[Sum.inl false]) ((AlphY).word (LCX[true]))).inv)) := HEq.rfl

without_info_trees
set_option maxHeartbeats 300000 in
/-- The range projection of the letter `false` of the wire before the lift `true`,
transported to the base words, is that of the cell. -/
theorem heq_strandProjR_true_wire_false :
    HEq (EF (letterProjRight (FAlphY) (LFX[true]) (PFL[Sum.inl false])))
      (EC (letterProjRight (AlphY) (LCX[true]) PCL[Sum.inl false])) := HEq.rfl

without_info_trees
set_option maxHeartbeats 400000 in
/-- **The passage of the strand of the lift `true` through the letter `false` of the wire, transported to the base
words, is that of the cell.** -/
theorem heq_strandLetter_true_wire_false :
    HEq (EF ((FAlphY).realize (copyStrandPassF Y true UcY[cellPair₀ Y, wireLetterWord Y false]).hom))
      (EC ((AlphY).realize ((StrandY true).pass (wireLetterWord Y false)).hom)) := by
  have eF := extHom_realize_rLetters (fun a => ((FRngY) a).iso) _ _ _ ((FFamY).rule KX[true])
    (PFL[Sum.inl false])
  have eC := extHom_realize_rLetters (fun a => ((RngY) a).iso) _ _ _ ((CFamY).rule true) PCL[Sum.inl false]
  refine HEq.trans (heq_of_eq eF) (HEq.trans ?_ (heq_of_eq eC).symm)
  exact heq_comp5 rfl rfl rfl rfl rfl rfl (heq_strandProjL_true_wire_false Y) (heq_strandAppend_true_wire_false Y)
    (heq_strandWireCore_true_false Y) (heq_strandAppendInv_true_wire_false Y) (heq_strandProjR_true_wire_false Y)

without_info_trees
/-- **The passage of the strand of the lift `true` of the cell through the letter `false` of the wire is carried to
the pair of the cell.** -/
theorem carriedAt_pair₀_strandWireChain_true_false :
    CarriedAt Y (cellPair₀ Y) ((StrandY true).pass (wireLetterWord Y false))
      (copyStrandPassF Y true UcY[cellPair₀ Y, wireLetterWord Y false]) := by
  have h := eq_of_heq (heq_strandLetter_true_wire_false Y)
  refine (carriedAt_pair₀_iff Y _ _).mpr ((submatrix_cast_self₂ _ _ _).trans ?_)
  have k := congrArg (fun m => OpenedCarrierData.wmat (Fine.wordTransport Y.O.res (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) _ _ m.hom)) h
  exact k

without_info_trees
set_option maxHeartbeats 300000 in
/-- The realized cable of the lift `true` through the word of the letter `true` of the wire, transported to the base
words, is that of the cell. -/
theorem heq_strandWireCore_true_true :
    HEq (EF (realizedLetterCable (FAlphY) (LFX[true]) (QFX[true]) [true]))
      (EC (realizedLetterCable (AlphY) (LCX[true]) (QCX[true]) [true])) := by
  have aF := extHom_realizedLetterCable_cons _ (fun a => ((FRngY) a).iso) (FAlphY) (LFX[true]) (QFX[true])
    true [] (copy_wordObj_coiso Y _) (copy_letter_coiso Y _) (copy_wordObj_coiso Y _)
  have aC := extHom_realizedLetterCable_cons _ (fun a => ((RngY) a).iso) (AlphY) (LCX[true]) (QCX[true])
    true [] ((crWord) _) ((crLetter) _) ((crWord) _)
  exact (heq_of_eq aF).trans ((heq_cons_shape rfl rfl rfl (heq_strandWire_true_true Y) (heq_strandNil_true Y)).trans
    (heq_of_eq aC).symm)

without_info_trees
set_option maxHeartbeats 5000000 in
/-- The range projection of the letter `true` of the wire beside the lift `true`,
transported to the base words, is that of the cell. -/
theorem heq_strandProjL_true_wire_true :
    HEq (EF (letterProjLeft (FAlphY) (LFX[true]) (PFL[Sum.inl true])))
      (EC (letterProjLeft (AlphY) (LCX[true]) PCL[Sum.inl true])) := by
  kernel_exact HEq.refl (EF (letterProjLeft (FAlphY) (LFX[true]) (PFL[Sum.inl true])))

without_info_trees
set_option maxHeartbeats 5000000 in
/-- The comparison of the words of the lift `true` and the letter `true` of the wire,
transported to the base words, is that of the cell. -/
theorem heq_strandAppend_true_wire_true :
    HEq (EF (((FExtY).appendIso ((FAlphY).word (LFX[true])) ((FAlphY).word (PFL[Sum.inl true]))).hom))
      (EC (((ExtCY).appendIso ((AlphY).word (LCX[true])) ((AlphY).word PCL[Sum.inl true])).hom)) := by
  kernel_exact HEq.refl (EF (((FExtY).appendIso ((FAlphY).word (LFX[true])) ((FAlphY).word (PFL[Sum.inl true]))).hom))

without_info_trees
set_option maxHeartbeats 5000000 in
/-- The inverse comparison of the words of the letter `true` of the wire and the lift `true`,
transported to the base words, is that of the cell. -/
theorem heq_strandAppendInv_true_wire_true :
    HEq (EF (((FExtY).appendIso ((FAlphY).word (PFL[Sum.inl true])) ((FAlphY).word (LFX[true]))).inv))
      (EC (((ExtCY).appendIso ((AlphY).word PCL[Sum.inl true]) ((AlphY).word (LCX[true]))).inv)) := by
  kernel_exact HEq.refl (EF (((FExtY).appendIso ((FAlphY).word (PFL[Sum.inl true])) ((FAlphY).word (LFX[true]))).inv))

without_info_trees
set_option maxHeartbeats 5000000 in
/-- The range projection of the letter `true` of the wire before the lift `true`,
transported to the base words, is that of the cell. -/
theorem heq_strandProjR_true_wire_true :
    HEq (EF (letterProjRight (FAlphY) (LFX[true]) (PFL[Sum.inl true])))
      (EC (letterProjRight (AlphY) (LCX[true]) PCL[Sum.inl true])) := by
  kernel_exact HEq.refl (EF (letterProjRight (FAlphY) (LFX[true]) (PFL[Sum.inl true])))

without_info_trees
set_option maxHeartbeats 5000000 in
/-- **The passage of the strand of the lift `true` through the letter `true` of the wire, transported to the base
words, is that of the cell.** -/
theorem heq_strandLetter_true_wire_true :
    HEq (EF ((FAlphY).realize (copyStrandPassF Y true UcY[cellPair₀ Y, wireLetterWord Y true]).hom))
      (EC ((AlphY).realize ((StrandY true).pass (wireLetterWord Y true)).hom)) := by
  have eF := extHom_realize_rLetters (fun a => ((FRngY) a).iso) _ _ _ ((FFamY).rule KX[true])
    (PFL[Sum.inl true])
  have eC := extHom_realize_rLetters (fun a => ((RngY) a).iso) _ _ _ ((CFamY).rule true) PCL[Sum.inl true]
  refine HEq.trans (heq_of_eq eF) (HEq.trans ?_ (heq_of_eq eC).symm)
  exact heq_comp5 rfl rfl rfl rfl rfl rfl (heq_strandProjL_true_wire_true Y) (heq_strandAppend_true_wire_true Y)
    (heq_strandWireCore_true_true Y) (heq_strandAppendInv_true_wire_true Y) (heq_strandProjR_true_wire_true Y)

without_info_trees
set_option maxHeartbeats 5000000 in
/-- **The passage of the strand of the lift `true` of the cell through the letter `true` of the wire is carried to
the pair of the cell.** -/
theorem carriedAt_pair₀_strandWireChain_true_true :
    CarriedAt Y (cellPair₀ Y) ((StrandY true).pass (wireLetterWord Y true))
      (copyStrandPassF Y true UcY[cellPair₀ Y, wireLetterWord Y true]) := by
  have h := eq_of_heq (heq_strandLetter_true_wire_true Y)
  refine (carriedAt_pair₀_iff Y _ _).mpr ((submatrix_cast_self₂ _ _ _).trans ?_)
  have k := congrArg (fun m => OpenedCarrierData.wmat (Fine.wordTransport Y.O.res (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) _ _ m.hom)) h
  exact k


end RNatCell

end SymPlGH.Evaluation.Odd.Record
