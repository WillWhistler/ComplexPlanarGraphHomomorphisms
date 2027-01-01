module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJBridge
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassWcTwoWords
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The position map of the code of the centre into the comparison code at the cell (Lemma 15.17)

Lemma 15.17 (both ends of the first letter carry one position `i` of `Z`, the position conditions using the
copied uniform control of `Z` on the two sides of each letter; the two position maps; the structural maps are
natural for the passages through `W`, `Wᵛ`).

At the cell, the **position map** `jzPos` from the word of the code of the centre (the host) into the word
`(P_R P_L)(P_R P_L)` of the comparison code places a vector of the centre on the first host letter, through the
inclusion of the vacua into the probes, beside the unit of the second host letter, and projects to `J′`:
`ι(Z x) ⊗ η`, then `J′`. It is actual (`jzPos_actual`), absorbs the projections of the two codes (`jzPos_absorb`), and
is natural for the passages of the two words through `W` and `Wᵛ` (`jzPos_natural`): the centre projection, the
inclusion of the vacua, the unit of the host letter and `J′` are each carried across the letters. Hence the
compression of its reading intertwines the half-passages of the two codes on their ranges (`jzPos_passWc`).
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

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.RngY Notation.QPY
  Notation.JRgY Notation.InclY Notation.HostY Notation.CHPY Notation.VacY Notation.etaY

/-- **The inclusion of the vacua of the host into the probes is natural for the passages through the letters**: the
passage of the host is the cable of the passages of the two lifts, each carried to its probe by the inclusion. -/
theorem hostIncl_natural (b : Bool) :
    ObjNatural ((CHPY) b) (QPY b) ((VacY true).ι ⊗ₘ (VacY false).ι) :=
  ObjNatural.congr
    (cellHost_wire_lifts Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm b).symm rfl
    (ObjNatural.tensor ((VacY true).natural b) ((VacY false).natural b))

section TwoCodes

open SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {U U' : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)
  {e' : U' ⟶ U'} {mu' : U' ⊗ U' ⟶ U'} {u' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U'}
  (K' : CellWordCode Y U' e' mu' u') {Pi' : aread (AlphY).obj U' ⟶ aread (AlphY).obj U'}
  (Pw' : LetterPasses (AlphY) U' e'.hom Pi' mu'.hom u'.hom)

/-- **`passWc_natural₂` with the absorptions read on the readings of the words.** -/
theorem passWc_natural₂' (m : Charged.KeptGrade period) {f : U ⟶ U'} (hf : f.hom ∈ (EActY).actual)
    (hfe : e.hom ≫ f.hom = f.hom) (hef : f.hom ≫ e'.hom = f.hom)
    (h : (f.hom ▷ (ExtCY).letter (letterOf m)) ≫ (Pw'.pass (letterOf m)).map =
      (Pw.pass (letterOf m)).map ≫ ((ExtCY).letter (letterOf m) ◁ f.hom)) :
    MatrixPassNatural (passWc Y K Pw m) (passWc Y K' Pw' m) (codeReadR Y K K' f) :=
  passWc_natural₂ Y K Pw K' Pw' m hf (InducedCategory.hom_ext hfe) (InducedCategory.hom_ext hef) h

end TwoCodes

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

variable (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
