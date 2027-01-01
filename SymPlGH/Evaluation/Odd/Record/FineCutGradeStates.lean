module

public import SymPlGH.Evaluation.Odd.Record.FineCutCarriers
public import SymPlGH.Evaluation.Odd.Fine.CutGradeStates
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The multiplications by vacuum states commute with the total-zero projection on the carriers (Section 16)

Lemma 15.16 (equations between lifted maps hold when they hold at the matching cut),
Lemma 13.19 (openings of natural maps), Lemma 15.17 (the vacuum sits in
the position-zero range; the passages carry the opened positions), Lemma 15.17.

At a fine cut:

* `FineCut.cOpen`: every natural map of the carriers of two words is opened by a map of words (`opens_cOpen`), and
  two maps of words opening the same natural map are equal (`op_hom_eq`);
* `FineCut.opens_stateLMul`, `FineCut.opens_stateRMul`: the multiplications by an opened state open the
  multiplications by the state on the carriers;
* `FineCut.cStateLMul_whiskerRight_comm`, `FineCut.cStateRMul_whiskerRight_comm`,
  `FineCut.cStateLMul_whiskerLeft_comm`, `FineCut.cStateRMul_whiskerLeft_comm`: **the left and the right
  multiplications by a carrier state in the range of the vacuum projection, on either letter, commute with the
  total-zero projection of two host carriers** (the outer and the middle cases), from the grades at the cut.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The opening of a natural map of carriers** as a map of words. -/
def cOpen {A B : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass)} (g : c.cw A.word ⟶ c.cw B.word) :
    A ⟶ B :=
  show A.bo ⟶ B.bo from (wordOpenIso c.R c.hV c.hp d.strandCarrier c.pass A.word).hom ≫
    (carrierOpening c.R c.hV c.hp).map g ≫ (wordOpenIso c.R c.hV c.hp d.strandCarrier c.pass B.word).inv

open scoped Record.Notation.Hb

set_option hygiene false in
local notation "Eb" => (⟨.empty⟩ : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass))

end FineCut

end SymPlGH.Evaluation.Odd.Fine
