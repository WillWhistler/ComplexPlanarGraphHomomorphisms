module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreStrandTie
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableLifts
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSelfPass
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPassRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeWireRead
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandRecordCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading of the square of the code of the centre and a vacuum lift (Lemma 15.17)

Lemma 15.17 (the passage of a code through a lift and of the lift through the code, read at
the pair of slots), Section 15 (the realization of a letter in the word of its realization list).

* `Realized.realize_of_rincl`, `Realized.rincl_whiskerRight_of`, `Realized.rincl_whiskerLeft_of`: a map of words
  carried by the realizations to a coherence of the realization words is realized as the realized identity followed
  by the coherence, and so are its whiskerings;
* `RNatCell.cellLastRead_of_rincl`: **such a map reads at the cell as the reading of the identity, reindexed**;
  `RNatCell.liftIota_rincl`, `RNatCell.sortIota_rincl`: the realizations of the lift and of the word of a code in
  the words of their realization lists are such maps; `RNatCell.cellLastRead_compY`, `cellLastRead_adjointY`: the
  reading is multiplicative and takes adjoints to adjoints on actual maps;
* `RNatCell.centreLiftAdj`, `RNatCell.centreHostCab`: the inverse of the passage of the strand of `x` through the host
  and the host cable of the code of the centre, between the words of the host and of the lift;
* `RNatCell.centreLift_read`: **the reading at the cell of the inverse of the passage of the strand of the vacuum lift
  `x` through the host, after the projection of the centre, is the reading of the host cable of the code of the centre
  through the word of the realization list of `x`, reindexed, after the reading of the identity of the host word beside
  the lift.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {L : Type} (A : Realized D L)

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Algebra

variable {Pa Pb Qa Qb : Type} [Fintype Pa] [DecidableEq Pa] [Fintype Pb] [DecidableEq Pb] [Fintype Qa]
  [DecidableEq Qa] [Fintype Qb] [DecidableEq Qb]

end Algebra

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY

variable (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y))

/-- The reading at the cell takes composites of actual maps to products. -/
theorem cellLastRead_compY {A B B' : Detectors.Alpha.AWords (LObjY)} {f : A ⟶ B} {g : B ⟶ B'}
    (hf : f.hom ∈ (EActY).actual) (hg : g.hom ∈ (EActY).actual) : (CRY) (f ≫ g) = (CRY) g * (CRY) f :=
  cellLastRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hf hg

/-- The reading at the cell takes the adjoint of an actual map to the adjoint. -/
theorem cellLastRead_adjointY {A B : Detectors.Alpha.AWords (LObjY)} {f : A ⟶ B} (hf : f.hom ∈ (EActY).actual) :
    (CRY) ((AWY).adjoint f) = ((CRY) f)ᴴ :=
  cellLastRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hf

end RNatCell

end SymPlGH.Evaluation.Odd.Record
