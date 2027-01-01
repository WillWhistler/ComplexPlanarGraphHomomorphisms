module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandPass
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinState
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOldRange
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyRule
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinCell
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2SingleLift
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The laws of a strand at the words of all the shores (Lemmas 15.16 and 15.17)

Lemma 15.16 (the passage of a lift through a word is the cable of its passages through the letters, passes the
units of the probes literally, and is natural for the idempotent multiples of the actual maps of the words),
Lemma 15.17 (the copies at the position pairs).

For a strand of the cell, a word `A` with passages `g` through the words of the cell, carried to the pair of the cell as
a word `Z` of all the shores (coordinates `eZ`) with passages `p` through the words of all the shores:

* `StrandCopyLaws`: **the laws of the strand used by the rule of the copies of its single-strand cable**: the
  passages through tensor products are cables, they only depend on the realization words on the ranges, they pass the
  cut caps of the pins literally, the passages through the words of the wire are carried to the pair of the cell, and
  they are natural for every map whose realization satisfies a rule holding at the idempotent multiples of the actual
  maps of the words;
* `vacStrand_copyLaws`: the laws for the strand of each vacuum lift of the cell.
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

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.PPY Notation.CBaseY
  Notation.LObjY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2
  Notation.StrandY_2 Notation.UcY Notation.FCTY Notation.jFY_FDagY_etc Notation.Wv

/-- **The laws of a strand at the words of all the shores** (Lemmas 15.16 and 15.17): the passages `p` of the
carried word `Z` (cut by `ec`) through tensor products are cables; they only depend on the realization words on the
ranges; they pass the cut caps of the pins literally up to the cut, and absorb the cut on both sides; the transported
passages `g` of `A` through the words of the wire are those of `p` through the carried words; and `p` is natural for
every map whose realization satisfies a rule `Pn` holding at the idempotent multiples of the actual maps of the
words. -/
def StrandCopyLaws (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (ec : Z ⟶ Z) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) : Prop :=
  CopyPassesTensor Y (Z := Z) p ∧
  (∀ (w w' : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w'),
    (FAlphY).RangeIn w w' h → p w = (Z ◁ rwordCmp Y w w' h) ≫ p w' ≫ (rwordCmp Y w' w h.symm ▷ Z)) ∧
  (∀ cs : List PPY, (ρ_ Z).inv ≫ (Z ◁ copyPinState Y cs) ≫ p (copyPinWord Y cs) =
    (λ_ Z).inv ≫ (copyPinState Y cs ▷ Z) ≫ (copyPinWord Y cs ◁ ec)) ∧
  (∀ U : Detectors.Alpha.AWords (FObjY), p U ≫ (U ◁ ec) = p U) ∧
  (∀ U : Detectors.Alpha.AWords (FObjY), (ec ▷ U) ≫ p U = p U) ∧
  (∀ l : List Bool, strandGV Y A (wireListWord Y l) (g (wireListWord Y l)) =
    (((FCTY) (p (cellWordAtPair Y.M Y.O (cellPair₀ Y) (wireListWord Y l)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y _ Z).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y Z _).symm)).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) (wireListWord Y l)).symm.prodCongr eZ.symm))
      ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr (copyBaseEquiv Y (cellPair₀ Y) (wireListWord Y l)).symm))) ∧
  ∃ Pn : ∀ {T : List Bool}, ((FExtY).wordObj T ⟶ (FExtY).wordObj T) → Prop,
    (∀ {T : List Bool} {B : (FExtY).wordObj T ⟶ (FExtY).wordObj T}, B ∈ (FActY).actual → ∀ t : ℂ,
      (t • B) ≫ (t • B) = t • B → Pn (t • B)) ∧
    ∀ {U : Detectors.Alpha.AWords (FObjY)} (f : U ⟶ U), Pn ((FAlphY).realize f.hom) → (Z ◁ f) ≫ p U = p U ≫ (f ▷ Z)

/-- **The laws of the strand of a vacuum lift of the cell at the words of all the shores** (Lemma 15.16). -/
theorem vacStrand_copyLaws (lxfer : LocalToFine D period Y.M.X Y.hl Y.hr) (x : Bool) :
    StrandCopyLaws Y (cellLiftLetter Y x) (StrandY x).pass (copyLiftLetter Y x) (liftBaseEquiv Y x) (𝟙 _)
      (copyStrandPassF Y x) :=
  ⟨fun U U' => copyStrandPassF_tensor Y x U U', fun w w' h hl => copyStrandPassF_rangeIn Y x w w' h hl,
    fun cs => by
      rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
      kernel_exact copyPinState_transparent Y x cs,
    fun U => by rw [MonoidalCategory.whiskerLeft_id, Category.comp_id],
    fun U => by rw [MonoidalCategory.id_whiskerRight, Category.id_comp],
    fun l => by kernel_exact cellLiftGV_of_carried Y x (wireListWord Y l) (carriedAt_pair₀_strandPass Y x l),
    fun A => WordNatural ((FVacY) (cellLiftSide Y.M Y.O (cellPair₀ Y) x)).wordPassage A,
    fun hB t idem => copyVacRule Y lxfer x hB t idem, fun f hf => copyStrandPassF_natural Y x f hf⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
