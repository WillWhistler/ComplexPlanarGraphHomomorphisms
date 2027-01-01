module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftAlphabet

/-!
# The words of the cell carried to a position pair (Section 15)

See Section 15.

A word over the alphabet of the wires, the two probes and the two vacuum lifts of a cell is carried to a position pair
`c` by sending each probe and each lift to the probe and the vacuum lift of the shore of `c` of the same side; the
wires stay. In the realized alphabets of a lift family the realization words are kept:

* `Detectors.Alpha.liftLetterMap`, `Detectors.Alpha.freeWordMap`: a map of the probes and of the lifts carried to the
  letters and to the words;
* `Detectors.Alpha.rword_freeWordMap`: the realization word of a carried word is that of the word, when the carried
  letters have the realization words of the letters;
* `cellLetterAtPair c`, `cellWordAtPair c`: the letters and words of a cell carried to the shores of the position pair
  `c` (`cellLiftSide`);
* `cellCopyWord`: the word of a list of words of the cell, each carried to its own position pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

/-- **The letters of a lift alphabet carried along maps of the probes and of the lifts**: the wires stay. -/
def liftLetterMap {Pk Pk' Ξ Ξ' : Type} (p : Pk → Pk') (x : Ξ → Ξ') : Bool ⊕ (Pk ⊕ Ξ) → Bool ⊕ (Pk' ⊕ Ξ') :=
  Sum.map id (Sum.map p x)

/-- **A word carried letter by letter.** -/
def freeWordMap {L L' : Type} (f : L → L') : FreeMonoidalCategory L → FreeMonoidalCategory L'
  | .of l => .of (f l)
  | .unit => .unit
  | .tensor U V => .tensor (freeWordMap f U) (freeWordMap f V)

universe u v u' v'

/-- **The realization word of a carried word is that of the word** when every carried letter has the realization
word of the letter. -/
theorem rword_freeWordMap {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
    {D : ChainData d act}
    {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
    [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'} {act' : ActualClass d'}
    {D' : ChainData d' act'} {L L' : Type} (A : Realized D L) (A' : Realized D' L') (f : L → L')
    (hw : ∀ l, A'.word (f l) = A.word l) : ∀ U, A'.rword (freeWordMap f U) = A.rword U
  | .of l => hw l
  | .unit => rfl
  | .tensor U V => by
    change A'.rword (freeWordMap f U) ++ A'.rword (freeWordMap f V) = A.rword U ++ A.rword V
    rw [rword_freeWordMap A A' f hw U, rword_freeWordMap A A' f hw V]

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (O : OuterOpening S.outer)

/-- **The letters of a cell carried to a position pair** `c`: the probe and the vacuum lift of side `b` go to those
of the shore `cellLiftSide c b` of `c` (the mirror shore at `c.1` for `true`, the left shore at `c.2` for `false`). -/
def cellLetterAtPair (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true)) :
    Bool ⊕ (Bool ⊕ Bool) →
      Bool ⊕ ((Fin (M.outerFamily.slotCount O.sort true) ⊕ Fin (M.outerFamily.slotCount O.sort false)) ⊕
        (Fin (M.outerFamily.slotCount O.sort true) ⊕ Fin (M.outerFamily.slotCount O.sort false))) :=
  Detectors.Alpha.liftLetterMap (cellLiftSide M O c) (cellLiftSide M O c)

/-- **A word of a cell carried to a position pair** `c`, letter by letter. -/
def cellWordAtPair (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true)) :
    FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)) →
      FreeMonoidalCategory (Bool ⊕ ((Fin (M.outerFamily.slotCount O.sort true) ⊕
        Fin (M.outerFamily.slotCount O.sort false)) ⊕ (Fin (M.outerFamily.slotCount O.sort true) ⊕
          Fin (M.outerFamily.slotCount O.sort false)))) :=
  Detectors.Alpha.freeWordMap (cellLetterAtPair M O c)

/-- **The word of a list of words of a cell, each carried to its own position pair** (Lemmas 15.16 and 15.17: the
factor at its pair `c_j`), as the right-nested product `W_1^(c_1) ⊗ (W_2^(c_2) ⊗ … ⊗ 𝟙)`. -/
def cellCopyWord :
    List (FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)) ×
      (Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))) →
      FreeMonoidalCategory (Bool ⊕ ((Fin (M.outerFamily.slotCount O.sort true) ⊕
        Fin (M.outerFamily.slotCount O.sort false)) ⊕ (Fin (M.outerFamily.slotCount O.sort true) ⊕
          Fin (M.outerFamily.slotCount O.sort false))))
  | [] => 𝟙_ _
  | p :: ps => cellWordAtPair M O p.2 p.1 ⊗ cellCopyWord ps

end SymPlGH.Evaluation.Odd.Record
