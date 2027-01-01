module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyMaps
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The identities of the letters carried to a position pair (Lemma 15.17)

Lemma 15.17 (the transported `X^c` over the same old regular frame).

The letters `W`, `Wᵛ` of the wire are realized by unitaries in the alphabet of the cell and in that of all the shores,
so the transports of their identities are the identities, and the identity of a letter of the wire is carried to every
position pair:

* `copyTransport_id_wireLetter`, `cellTransport_id_wireLetter`: the transports of the identities of the letters of
  the wire;
* `carriedAt_id_wire`: **the identity of a letter of the wire is carried to every position pair**.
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

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.AlphY Notation.ExtCY_2
  Notation.RngY Notation.CBaseY Notation.LObjY Notation.CTY Notation.FBWY Notation.BWY Notation.FWAY Notation.WAY
  Notation.UcY
/-- **The transport of the identity of a letter of the wire carried to `c` is the identity**: the letter is realized
by a unitary. -/
theorem copyTransport_id_wireLetter (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (b : Bool) :
    copyTransport Y (𝟙 (copyWordAt Y c (FreeMonoidalCategory.of (Sum.inl b)))) = 1 :=
  (congrArg (copyTransportE Y) (((FAlphY).realize_id _).trans
    (Detectors.Alpha.liftAlphabet_ι_coiso_of_isLeft _ _ _ _ _ (Sum.inl b) rfl))).trans
    (copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y [b]))

/-- **The transport of the identity of a letter of the wire of the cell is the identity.** -/
theorem cellTransport_id_wireLetter (b : Bool) :
    (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (FreeMonoidalCategory.of (Sum.inl b))) = 1 :=
  (congrArg (cellTransportE Y) (((AlphY).realize_id _).trans
    (Detectors.Alpha.liftAlphabet_ι_coiso_of_isLeft _ _ _ _ _ (Sum.inl b) rfl))).trans
    (cellTransportE_id_of_coiso Y (cell_wordObj_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw [b]))

/-- **The identity of a letter of the wire is carried to every position pair.** -/
theorem carriedAt_id_wire (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (b : Bool) :
    CarriedAt Y c (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (FreeMonoidalCategory.of (Sum.inl b)))
      (𝟙 (copyWordAt Y c (FreeMonoidalCategory.of (Sum.inl b)))) := by
  unfold CarriedAt
  exact ((congrArg (fun M => M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr
      (copyBaseEquiv Y c (FreeMonoidalCategory.of (Sum.inl b))).symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y c (FreeMonoidalCategory.of (Sum.inl b))).symm))
      (copyTransport_id_wireLetter Y c b)).trans (Matrix.submatrix_one_equiv _)).trans
      ((kronConj_one (Y.O.res.α_unitary (cellExch Y c))).symm.trans
        (congrArg (kronConj (Y.O.res.α (cellExch Y c))) (cellTransport_id_wireLetter Y b).symm))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
