module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2SingleLift
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyRealizeTwist
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacTwistL
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacTwistR
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamExchSite
public import SymPlGH.Evaluation.Odd.Fine.BaseWordTwistTransport
public import SymPlGH.Evaluation.Odd.Record.LineCups
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of the strand of a vacuum lift of the cell through a word carried to two position pairs
Lemmas 13.27 and 15.17

Lemma 13.27 (at each type `α_g` moving factor `i` to `g_s(i)` is a unitary algebra automorphism,
`α_gγ_i=γ_{g_s(i)}`, and the cables intertwine it), Lemma 15.17 and Section 15.

At the cell of a support pair (`RNatCell`), for a slot action `h` fixing the slots of the cell and moving the slots
of a position pair `c'` to those of `c`:

* `famExtLetter_twist`, `famExtWord_twist`, `twExtJ`: the inclusions of the words in the wire into their base words
  are intertwined by the twisted unitaries of the words and the slot actions on the base words;
* `extTransport_twist`, `extTransport_twistOf`: **the transports of two maps of words in the wire intertwined by the
  slot action are `α_h`-conjugate**, for equal lists through the casts of the coordinates (`twist_wordTransport`);
* `copyLetterTwist`, `copyLetterTwist_incl`: the twisted unitaries of the letters of the cell carried from `c'` to `c`
  (the wires, the probes `famProbeTwistL/R`, the vacuum lifts `famVacLiftTwistL/R`) and the intertwined realizations;
* `copyStrandTwist`, `copyStrandTwist_incl`, `copyStrandTwist_cable`: the slot action fixes the vacuum lift `x` of the
  cell, its realization and its cabled passages;
* `copyStrandRealize_twist`: **the realized passages of the strand of `x` through a word of the cell carried to `c'`
  and to `c` are intertwined** (`realize_pass_twist`);
* `copyTransport_strandPass_slotTwist`: the transported passage at `c` is the `α_h`-conjugate of that at `c'`;
* `copyStrandRows`, `copyStrandCols`, `copyLetterPass_slotTwist`: **the same on the coordinates of the cell**
  (`copyBaseEquiv`, `liftBaseEquiv`).
-/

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
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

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
open scoped Notation.FFixY

without_info_trees
open scoped Notation.FHutY

without_info_trees
open scoped Notation.FLawY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.FBWY_2
without_info_trees
open scoped Notation.FWAY_2

without_info_trees
open scoped Notation.FmY_2

without_info_trees
/-- The unit frame of the reference is an isometry. -/
theorem copyUnit_hVV : (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) * (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ)ᴴ = 1 := by
  rw [Matrix.conjTranspose_one, Matrix.mul_one]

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
set_option hygiene false in
local macro "EJY[" T:term "]" : term => `(ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj $T))

without_info_trees
set_option hygiene false in
local macro "ERealY" : term => `(SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (pairAct Y.M Y.xfer Y.O
  (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
  (FmY).toShores.read))

without_info_trees
set_option hygiene false in
local macro "PTLY[" h:term ", " j:term ", " j':term ", " hgj:term ", " k:term ", " k':term "]" : term =>
  `(famProbeTwistL Y.M Y.xfer Y.O
  (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (copyUnit_hVV Y)
  (cellPair₀ Y) $h $j $j' $hgj $k $k' rfl rfl)

without_info_trees
set_option hygiene false in
local macro "PTRY[" h:term ", " j:term ", " j':term ", " hgj:term ", " k:term ", " k':term "]" : term =>
  `(famProbeTwistR Y.M Y.xfer Y.O
  (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (copyUnit_hVV Y)
  (cellPair₀ Y) $h $j $j' $hgj $k $k' rfl rfl)

without_info_trees
set_option hygiene false in
local macro "VLTLY[" h:term ", " j:term ", " j':term ", " hgj:term ", " k:term ", " k':term "]" : term =>
  `(famVacLiftTwistL Y.M Y.xfer Y.d Y.O
  (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (copyUnit_hVV Y)
  (cellPair₀ Y) $h $j $j' $hgj $k $k' rfl rfl)

without_info_trees
set_option hygiene false in
local macro "VLTRY[" h:term ", " j:term ", " j':term ", " hgj:term ", " k:term ", " k':term "]" : term =>
  `(famVacLiftTwistR Y.M Y.xfer Y.d Y.O
  (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (copyUnit_hVV Y)
  (cellPair₀ Y) $h $j $j' $hgj $k $k' rfl rfl)

section Pairs

without_info_trees
variable (h : SlotPerm (S.outer.slotCount Y.O.sort))
  (c c' : Fin (Y.M.outerFamily.slotCount Y.O.sort false) × Fin (Y.M.outerFamily.slotCount Y.O.sort true))
  (hl : slotPerm Y.O.sort h (Y.M.outerFamily.slotAt Y.O.sort true c'.2) = Y.M.outerFamily.slotAt Y.O.sort true c.2)
  (hm : slotPerm Y.O.sort h (Y.M.outerFamily.slotAt Y.O.sort false c'.1) =
    Y.M.outerFamily.slotAt Y.O.sort false c.1)

without_info_trees

end Pairs

without_info_trees

section Strand

without_info_trees
variable (h : SlotPerm (S.outer.slotCount Y.O.sort))
  (hfl : slotPerm Y.O.sort h (Y.M.outerFamily.slotAt Y.O.sort true (cellPair₀ Y).2) =
    Y.M.outerFamily.slotAt Y.O.sort true (cellPair₀ Y).2)
  (hfr : slotPerm Y.O.sort h (Y.M.outerFamily.slotAt Y.O.sort false (cellPair₀ Y).1) =
    Y.M.outerFamily.slotAt Y.O.sort false (cellPair₀ Y).1)

without_info_trees
variable (c c' : Fin (Y.M.outerFamily.slotCount Y.O.sort false) × Fin (Y.M.outerFamily.slotCount Y.O.sort true))
  (hl : slotPerm Y.O.sort h (Y.M.outerFamily.slotAt Y.O.sort true c'.2) = Y.M.outerFamily.slotAt Y.O.sort true c.2)
  (hm : slotPerm Y.O.sort h (Y.M.outerFamily.slotAt Y.O.sort false c'.1) =
    Y.M.outerFamily.slotAt Y.O.sort false c.1)

without_info_trees
/-- **The coordinates of the base word of `U ⊗ X`, for `U` a word of the cell carried to `c`**, on the coordinates
of the cell: those of the factors read at the cell. -/
def copyStrandRows (x : Bool) (w : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) :
    Fine.wordTy (YB) (copyBase Y (cellWordAtPair Y.M Y.O c w ⊗ copyLiftLetter Y x)) ≃
      Fine.wordTy (YB) ((CBaseY) w) × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) :=
  (copyAppendEquiv Y _ _).trans ((copyBaseEquiv Y c w).prodCongr (liftBaseEquiv Y x))

without_info_trees
/-- **The coordinates of the base word of `X ⊗ U`, for `U` a word of the cell carried to `c`**, on the coordinates
of the cell. -/
def copyStrandCols (x : Bool) (w : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) :
    Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x ⊗ cellWordAtPair Y.M Y.O c w)) ≃
      Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) × Fine.wordTy (YB) ((CBaseY) w) :=
  (copyAppendEquiv Y _ _).trans ((liftBaseEquiv Y x).prodCongr (copyBaseEquiv Y c w))

without_info_trees

end Strand

end RNatCell

end SymPlGH.Evaluation.Odd.Record
