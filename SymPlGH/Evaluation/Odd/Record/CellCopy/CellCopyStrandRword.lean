module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The passage of a vacuum lift of the cell through a word passed as its ambient word of wires (Section 15)

Lemma 15.16 (the passage of a lift through a letter is the range projection, the cable of its passages through the
wires of the word of the letter, and the range projection; projections are extended by zero on their ambient word
through the isometric inclusion).

At the cell of a support pair (`RNatCell`), for two words `w`, `w'` over the alphabet of all the shores with the same
realization word, the realization of `w'` unitary (a word of wires):

* `rwordCmp`: the comparison `w → w'` of the realizations, `ι_w ι_w′ᴴ` through the equality of the words;
* `copyStrandPassF_rword`: **the passage of the strand of the vacuum lift `x` of the cell through `w` is its passage
  through `w'` compressed by the comparisons** (`Realized.word_map_of_rword`);
* `realize_rwordCmp`, `realize_rwordCmp_symm`, `copyTransport_rwordCmp`, `copyTransport_rwordCmp_symm`: **the realized
  comparisons are the range projection `J_w` of the realization of `w`, followed or preceded by the identification of
  the realization words**, and so are their transports.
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

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.FExtY Notation.FSidesY Notation.FVacY Notation.FAlphY Notation.FObjY Notation.EDagY_cellCopy

/-- **The comparison of two words with the same realization word**: the realization of `w`, the identification of
the realization words and the adjoint of the realization of `w'` (Section 15). -/
def rwordCmp (w w' : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w') : w ⟶ w' :=
  InducedCategory.homMk ((FAlphY).rincl w ≫ eqToHom (congrArg (FExtY).wordObj h) ≫ (EDagY).adjoint ((FAlphY).rincl w'))

variable (w w' : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w')
  (hw' : (EDagY).adjoint ((FAlphY).rincl w') ≫ (FAlphY).rincl w' = 𝟙 _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
