module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetters
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The half-passages of two codes of the cell through a letter, natural for a map of their words (Lemma 15.17)

Lemma 15.17 (the half-passages through `V` and `Vᵛ`; old naturality), Lemma 15.16 (the
structural maps are natural for the passages through `W` and `Wᵛ`), Lemma 15.17 (the position map
of `Z` into `J` is a code map), Lemma 13.19 (maps of carriers natural for the codes).

For two words `U`, `U'` of the cell with passages `P`, `P'` through the letters `W` and `Wᵛ` (`LetterPasses`) and a map
`f` of their readings carried by the passages across a letter, `(f ▷ L) ≫ P' = P ≫ (L ◁ f)`:

* `realPass_natural₂`: the realization of `f` is carried across the letter by the realized passages;
* `cellRead_letter_natural₂`: the reading of the realized passage is natural for the reading of `f`;
* `letterT_natural₂`: **the half-passages of the opened words intertwine the reading of the realization of `f`**,
  `T' (f̂ ⊗ 1) = (1 ⊗ f̂) T`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

universe u v

section RealizedPassage

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {A A' X X' L : C}

/-- **The realization of a map carried across a letter is carried by the realized passages**: for isometries
`ι : A → X`, `ι' : A' → X'` and `(f ▷ L) ≫ p' = p ≫ (L ◁ f)`, the realization `ιᴴ ≫ f ≫ ι'` is carried from
`realPass ι p` to `realPass ι' p'`. -/
theorem realPass_natural₂ {ι : A ⟶ X} {ι' : A' ⟶ X'} (hι : ι ≫ d.adjoint ι = 𝟙 A)
    (hι' : ι' ≫ d.adjoint ι' = 𝟙 A') {p : A ⊗ L ⟶ L ⊗ A} {p' : A' ⊗ L ⟶ L ⊗ A'} {f : A ⟶ A'}
    (h : (f ▷ L) ≫ p' = p ≫ (L ◁ f)) :
    ((d.adjoint ι ≫ f ≫ ι') ▷ L) ≫ realPass d ι' p' = realPass d ι p ≫ (L ◁ (d.adjoint ι ≫ f ≫ ι')) := by
  unfold realPass
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (whiskerRight_iso_cancel hι' L), reassoc_of% (whiskerLeft_iso_cancel hι L), reassoc_of% h]

end RealizedPassage

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.ExtCY_2 Notation.AlphY Notation.CRY_2 Notation.RngY
  Notation.JCY_2 Notation.BWY Notation.YB Notation.PBY Notation.TUPY Notation.EWY Notation.FRY Notation.WTY

/-! The readings at the cell used below, with the data of the cell. -/

open scoped Notation.CRcomp Notation.CRadj Notation.CRtens_CRid_etc Notation.CRwl Notation.CPmagic Notation.CLcoiso
  Notation.CWcoiso

/-- **The reading of the passages of two words through a letter is natural for a map carried across the letter**:
`R' (ĝ ⊗ 1) = (ĝ carried past the letter by the points) R`. -/
theorem cellRead_letter_natural₂ (b : Bool) {X X' : EWY} {p : X ⊗ (ExtCY).letter b ⟶ (ExtCY).letter b ⊗ X}
    {p' : X' ⊗ (ExtCY).letter b ⟶ (ExtCY).letter b ⊗ X'} (hp : p ∈ (EActY).actual) (hp' : p' ∈ (EActY).actual)
    {g : X ⟶ X'} (hg : g ∈ (EActY).actual) (h : (g ▷ (ExtCY).letter b) ≫ p' = p ≫ ((ExtCY).letter b ◁ g)) :
    cellLetterRead Y b p' * rtensorMat ((CRY) g) (WTY ((ExtCY).letter b)) =
      ltensorMat (FRY ((ExtCY).letter b)) ((CRY) g) * cellLetterRead Y b p :=
  (congrArg ((CRY) p' * ·) (cellRead_whiskerRight_wire Y ((CLcoiso) b) hg).symm).trans
    (((CRcomp) ((EActY).whiskerRight_mem _ hg) hp').symm.trans
    ((congrArg (CRY) h).trans
    (((CRcomp) hp ((EActY).whiskerLeft_mem _ hg)).trans
    (congrArg (· * (CRY) p) ((CRwl) ((CLcoiso) b) hg)))))

section Passes

open SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {U U' : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))}
  {e Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U}
  {mu : aread (AlphY).obj U ⊗ aread (AlphY).obj U ⟶ aread (AlphY).obj U} {u : 𝟙_ _ ⟶ aread (AlphY).obj U}
  {e' Pi' : aread (AlphY).obj U' ⟶ aread (AlphY).obj U'}
  {mu' : aread (AlphY).obj U' ⊗ aread (AlphY).obj U' ⟶ aread (AlphY).obj U'} {u' : 𝟙_ _ ⟶ aread (AlphY).obj U'}

/-- **The half-passages of the opened words of two codes through a letter intertwine the reading of the realization
of a map of their words carried across the letter** (Lemmas 15.16 and 15.17). -/
theorem letterT_natural₂ (P : LetterPasses (AlphY) U e Pi mu u) (P' : LetterPasses (AlphY) U' e' Pi' mu' u')
    (b : Bool) {f : aread (AlphY).obj U ⟶ aread (AlphY).obj U'} (hf : f ∈ (EActY).actual)
    (h : (f ▷ (ExtCY).letter b) ≫ (P'.pass b).map = (P.pass b).map ≫ ((ExtCY).letter b ◁ f)) :
    letterT Y P' b * ((CRY) ((AlphY).realize f) ⊗ₖ
        (1 : Matrix (WTY ((ExtCY).letter b)) (WTY ((ExtCY).letter b)) ℂ)) =
      ((1 : Matrix (WTY ((ExtCY).letter b)) (WTY ((ExtCY).letter b)) ℂ) ⊗ₖ (CRY) ((AlphY).realize f)) *
        letterT Y P b :=
  letterMat_natural (cellFrame_unitary Y _).1
    (cellRead_letter_natural₂ Y b (P.real_actual b) (P'.real_actual b)
      (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hf)
      (realPass_natural₂ ((AlphY).rincl_iso U) ((AlphY).rincl_iso U') h))

/-- **The half-passages on the coordinates `Fin q` of the letter intertwine the reading of the realization of a map
of words carried across the letter.** -/
theorem letterTq_natural₂ (P : LetterPasses (AlphY) U e Pi mu u) (P' : LetterPasses (AlphY) U' e' Pi' mu' u')
    (b : Bool) {f : aread (AlphY).obj U ⟶ aread (AlphY).obj U'} (hf : f ∈ (EActY).actual)
    (h : (f ▷ (ExtCY).letter b) ≫ (P'.pass b).map = (P.pass b).map ≫ ((ExtCY).letter b ◁ f)) :
    MatrixPassNatural (letterTq Y P b) (letterTq Y P' b) ((CRY) ((AlphY).realize f)) := by
  cases b
  · exact letterT_natural₂ Y P P' false hf h
  · exact letterT_natural₂ Y P P' true hf h

end Passes

end RNatCell

end SymPlGH.Evaluation.Odd.Record
