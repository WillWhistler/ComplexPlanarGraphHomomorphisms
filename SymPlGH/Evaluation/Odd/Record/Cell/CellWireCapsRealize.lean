module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireMapRealize
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixRecord
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The realized caps of the wire of the cell and the realization of tensor products (Section 15)

Lemma 15.17 (the realization of a product of maps), Lemma 15.16 (the cups and caps of the wire;
`cap_(bᵛ) = cup_b^*`), Section 15.

* `realNat_tensorHom_cast`: the realization at the record of a tensor product of actual maps over the alphabet of the
  cell is the opened tensor product of the realizations, along the identifications of the record words;
* `realWire_oadj`: the realization of the adjoint of an actual map of the words of the wire is the opened adjoint;
* `capWireT`, `capWireF`: the caps `Wᵛ W → 𝟙` and `W Wᵛ → 𝟙` of the wire of the cell, the adjoints of the cup and of
  the adjoint cap; when the bends of the datum with the wire are pivotal they are realized as the opened caps of the
  letters `W` and `Wᵛ` (`realWire_capWireT`, `realWire_capWireF`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.cw Notation.YB Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY
  Notation.ExtCY_2 Notation.EDagY Notation.crWord Notation.RY Notation.Cfc Notation.EWY

set_option hygiene false in
local notation "WAY" => wireAppendEquiv (ExtCY) (YB) (Sum.elim (fun a => ((cellRange Y.M Y.xfer Y.O
  (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw) a).base) ReadWords.ProjLetter.base)

/-! ### The realization of tensor products -/

/-! ### Adjoints and caps of the words of the wire -/

/-- **The realization of the adjoint of an actual map of the words of the wire is the opened adjoint.** -/
theorem realWire_oadj {l l' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'} (hA : A ∈ (EActY).actual)
    (hA' : (EDagY).adjoint A ∈ (EActY).actual) :
    RecordDatum.oadj (RLaws) (realWire Y N R' X E hK hO A hA) = realWire Y N R' X E hK hO ((EDagY).adjoint A) hA' := by
  have e := cellTransportE_adjoint' A
  have hfa : MatOverL X.L (cellTransportE Y A)ᴴ := e ▸ wire_overL Y N R' X hO hA'
  unfold realWire
  exact (oadj_realMat Y N R' X E hK hO (l := l) (l' := l') (wire_leftLin Y hA) (wire_overL Y N R' X hO hA) hfa).trans
    (realMat_congr Y N R' X E hK hO e.symm _ _)

/-- **The cap `Wᵛ W → 𝟙` of the wire of the cell**: the adjoint of the cup. -/
abbrev capWireT : (ExtCY).wordObj [true, false] ⟶ (ExtCY).wordObj [] := (EDagY).adjoint (cupWire Y)

variable (hpiv : (Rn).PivotalBends')
include hpiv

/-- **The cap `Wᵛ W → 𝟙` of the wire of the cell is realized as the opened cap of the letter `W`** (Lemma 15.16). -/
theorem realWire_capWireT (h : cupWire Y ∈ (EActY).actual) (h' : capWireT Y ∈ (EActY).actual) :
    realWire Y N R' X E hK hO (capWireT Y) h' = RecordDatum.ocap (RLaws) (cw false) := by
  rw [← realWire_oadj Y N R' X E hK hO h h', realWire_cup Y N R' X E hK hO h]
  exact eq_of_heq (RecordDatum.oadj_ocup_heq_ocap hpiv (cw true) (cw false) rfl)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
