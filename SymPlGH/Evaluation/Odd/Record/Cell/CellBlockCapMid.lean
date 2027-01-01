module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMulRecord
public import SymPlGH.Evaluation.Odd.Record.HostOPairing
public import SymPlGH.Evaluation.Odd.Record.HostSideMirrorOf
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixRecord
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Structure.CentralEndCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The middle caps followed by the adjoint nested cup are the nested cap of a block (Lemma 15.16)

Lemma 15.16 (the cups and caps of the wire; `cap_(bᵛ) = cup_b^*`), Lemma 15.17.

At the cell, the opened middle caps of two blocks `[d, dᵛ, d, dᵛ]` (`RNatCell.midCapsRec`) followed by the adjoint of
the nested cup of the record (`RNatCell.sideCupRec`) are the cap of the nested self-pairing of the block word built
from the letter pairings of `d` and `dᵛ` (`RNatCell.blockCap_eq_midCaps`): both pair the letters 4-5, 3-6, 2-7 and
1-8, the adjoint cups being the caps by the pivotal bends. The reading of the nested cup is
`RNatCell.wordRd_sideCupRec`; the adjoint of a letter map beside identities is `RNatCell.oadj_otensor_oid_mid`.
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

namespace RNatCell

open SymPlGH.Even.Record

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

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.cw Notation.PBn

/-- The nested cup of the record is an opened bimodule map. -/
theorem obimod_sideCupRec : (Rn).OBimod (RLaws) (sideCupRec N R' X E) :=
  RecordDatum.obimod_ocomp (RecordDatum.obimod_otensor (RecordDatum.obimod_oid _ _)
    (RecordDatum.obimod_otensor (RecordDatum.obimod_ocup _ _) (RecordDatum.obimod_oid _ _)))
    (RecordDatum.obimod_ocup _ _)

set_option hygiene false in
local notation "Dd" => (⟨[cw true]⟩ : RecordDatum.WordCat (RLaws))

set_option hygiene false in
local notation "Dv" => (⟨[cw false]⟩ : RecordDatum.WordCat (RLaws))

open scoped Notation.O₁n Notation.O₂n

open RecordDatum in
/-- The adjoint of a letter map beside identities is the adjoint letter map beside the identities. -/
theorem oadj_otensor_oid_mid {u v : List (Fin (Rn).letters)} (a b : List (Fin (Rn).letters)) {f : (Rn).OMap u v}
    (hf : (Rn).OBimod (RLaws) f) :
    oadj (RLaws) (otensor (RLaws) (oid (RLaws) a) (otensor (RLaws) f (oid (RLaws) b))) =
      otensor (RLaws) (oid (RLaws) a) (otensor (RLaws) (oadj (RLaws) f) (oid (RLaws) b)) := by
  have h1 := obimod_otensor (obimod_oid (RLaws) a) (obimod_otensor hf (obimod_oid (RLaws) b))
  have h2 := obimod_otensor (obimod_oid (RLaws) a) (obimod_otensor (obimod_oadj (RLaws) hf) (obimod_oid (RLaws) b))
  refine wordRd_injective (RLaws) (obimod_oadj (RLaws) h1) h2 ?_
  rw [wordRd_oadj (RLaws) h1, wordRd_otensor (RLaws) (obimod_oid (RLaws) a) (obimod_otensor hf (obimod_oid (RLaws) b)),
    wordRd_otensor (RLaws) hf (obimod_oid (RLaws) b),
    wordRd_otensor (RLaws) (obimod_oid (RLaws) a) (obimod_otensor (obimod_oadj (RLaws) hf) (obimod_oid (RLaws) b)),
    wordRd_otensor (RLaws) (obimod_oadj (RLaws) hf) (obimod_oid (RLaws) b), wordRd_oadj (RLaws) hf,
    SymPlGH.Evaluation.Odd.Structure.CentralEndCut.adjoint_tensorHom,
    SymPlGH.Evaluation.Odd.Structure.CentralEndCut.adjoint_tensorHom, wordRd_oid, wordRd_oid,
    (wordDagger (RLaws)).adjoint_id, (wordDagger (RLaws)).adjoint_id]

open RecordDatum in
set_option maxHeartbeats 2000000 in
/-- **The middle caps followed by the adjoint of the nested cup are the nested cap of the block** (Lemma 15.16): the
letters 4-5, 3-6, 2-7 and 1-8 are paired in this order on both sides. -/
theorem blockCap_eq_midCaps (snake : (Rn).Snake) (hpiv : (Rn).PivotalBends') :
    ocomp (RLaws) (oadj (RLaws) (otensor (RLaws) (sideCupRec N R' X E) (oid (RLaws) []))) (midCapsRec N R' X E) =
      (PBn).cap := by
  -- the two caps of the letters
  have hA : oadj (RLaws) (ocup (RLaws) (cw true)) = (O₂n).cap := by
    unfold RecordDatum.OPairing.dualLetter RecordDatum.OPairing.congr
    refine eq_of_heq ((oadj_ocup_heq_ocap (laws := RLaws) hpiv (cw true) (cw false) rfl).trans ?_)
    dsimp only
    apply HEq.symm
    apply heq_ocast
  have hB : oadj (RLaws) (ocup (RLaws) (cw false)) = (O₁n).cap :=
    eq_of_heq (oadj_ocup_heq_ocap (laws := RLaws) hpiv (cw false) (cw true) rfl)
  have hs := obimod_sideCupRec N R' X E
  -- the fused cap
  have hF : oadj (RLaws) (sideCupRec N R' X E) = ocomp (RLaws) (O₂n).cap
      (otensor (RLaws) (oid (RLaws) [cw true]) (otensor (RLaws) (O₁n).cap (oid (RLaws) [cw false]))) := by
    have e1 := oadj_ocomp (laws := RLaws)
      (otensor (RLaws) (oid (RLaws) [cw true]) (otensor (RLaws) (ocup (RLaws) (cw false)) (oid (RLaws) [cw false])))
      (ocup (RLaws) (cw true))
    have e2 := oadj_otensor_oid_mid N R' X E [cw true] [cw false] (obimod_ocup (laws := RLaws) (cw false))
    kernel_exact e1.trans (congrArg₂ (ocomp (RLaws)) hA (e2.trans (congrArg
      (fun x : (Rn).OMap [cw false, cw true] [] => otensor (RLaws) (oid (RLaws) [cw true])
        (otensor (RLaws) x (oid (RLaws) [cw false]))) hB)))
  have hFz : HEq (RecordDatum.OPairing.fused (O₁n) (O₂n)).cap (ocomp (RLaws) (O₂n).cap
      (otensor (RLaws) (oid (RLaws) [cw true]) (otensor (RLaws) (O₁n).cap (oid (RLaws) [cw false])))) :=
    heq_ocomp rfl rfl rfl HEq.rfl (heq_ocast _ _ _)
  -- the left side
  have hL1 : HEq (oadj (RLaws) (otensor (RLaws) (sideCupRec N R' X E) (oid (RLaws) [])))
      (oadj (RLaws) (sideCupRec N R' X E)) :=
    heq_oadj (List.append_nil _) (List.append_nil _)
      ((heq_of_eq (otensor_oid_nil (laws := RLaws) _ hs.1)).trans (heq_ocast _ _ _))
  have hO1 := (O₁n).obimod_cap
  have hO2 := (O₂n).obimod_cap
  have hG := obimod_otensor (obimod_oid (RLaws) [cw true]) (obimod_otensor hO1 (obimod_oid (RLaws) [cw false]))
  have m1 : HEq (otensor (RLaws) (oid (RLaws) [cw true, cw false, cw true])
        (otensor (RLaws) (oadj (RLaws) (ocup (RLaws) (cw false))) (oid (RLaws) [cw false, cw true, cw false])))
      (otensor (RLaws) (oid (RLaws) [cw true, cw false]) (otensor (RLaws)
        (otensor (RLaws) (oid (RLaws) [cw true]) (otensor (RLaws) (O₁n).cap (oid (RLaws) [cw false])))
        (oid (RLaws) [cw true, cw false]))) := by
    have a1 := heq_otensor_assoc (laws := RLaws) (oid (RLaws) [cw true]) (otensor (RLaws) (O₁n).cap
      (oid (RLaws) [cw false])) (oid (RLaws) [cw true, cw false])
    have a2 := heq_otensor_assoc (laws := RLaws) (O₁n).cap (oid (RLaws) [cw false]) (oid (RLaws) [cw true, cw false])
    have a3 := heq_otensor_assoc (laws := RLaws) (oid (RLaws) [cw true, cw false]) (oid (RLaws) [cw true])
      (otensor (RLaws) (O₁n).cap (otensor (RLaws) (oid (RLaws) [cw false]) (oid (RLaws) [cw true, cw false])))
    have o1 := otensor_oid_oid (laws := RLaws) [cw true, cw false] [cw true]
    have o2 := otensor_oid_oid (laws := RLaws) [cw false] [cw true, cw false]
    refine HEq.symm ((heq_otensor rfl rfl rfl rfl HEq.rfl (a1.trans (heq_otensor rfl rfl rfl rfl HEq.rfl a2))).trans
      (a3.symm.trans ?_))
    refine heq_otensor rfl rfl rfl rfl (heq_of_eq o1) (heq_otensor rfl rfl rfl rfl (heq_of_eq hB.symm) ?_)
    exact heq_of_eq o2
  have m2 : otensor (RLaws) (oid (RLaws) [cw true, cw false])
        (otensor (RLaws) (oadj (RLaws) (ocup (RLaws) (cw true))) (oid (RLaws) [cw true, cw false])) =
      otensor (RLaws) (oid (RLaws) [cw true, cw false]) (otensor (RLaws) (O₂n).cap (oid (RLaws) [cw true, cw false])) :=
    congrArg (fun x => otensor (RLaws) (oid (RLaws) [cw true, cw false]) (otensor (RLaws) x
      (oid (RLaws) [cw true, cw false]))) hA
  have i1 := otensor_ocomp_obimod (laws := RLaws) (O₂n).cap (oid (RLaws) [cw true, cw false])
    (otensor (RLaws) (oid (RLaws) [cw true]) (otensor (RLaws) (O₁n).cap (oid (RLaws) [cw false])))
    (oid (RLaws) [cw true, cw false]) hG (obimod_oid (RLaws) _)
  have i2 := otensor_ocomp_obimod (laws := RLaws) (oid (RLaws) [cw true, cw false])
    (otensor (RLaws) (O₂n).cap (oid (RLaws) [cw true, cw false])) (oid (RLaws) [cw true, cw false])
    (otensor (RLaws) (otensor (RLaws) (oid (RLaws) [cw true]) (otensor (RLaws) (O₁n).cap (oid (RLaws) [cw false])))
      (oid (RLaws) [cw true, cw false])) (obimod_oid (RLaws) _) (obimod_otensor hO2 (obimod_oid (RLaws) _))
  have r1 := ocomp_oid_right (laws := RLaws) (oid (RLaws) [cw true, cw false])
  have hM : HEq (midCapsRec N R' X E) (otensor (RLaws) (oid (RLaws) [cw true, cw false]) (otensor (RLaws)
      (ocomp (RLaws) (O₂n).cap
        (otensor (RLaws) (oid (RLaws) [cw true]) (otensor (RLaws) (O₁n).cap (oid (RLaws) [cw false]))))
      (oid (RLaws) [cw true, cw false]))) := by
    have j1 := i1.trans (congrArg (otensor (RLaws) (ocomp (RLaws) (O₂n).cap
      (otensor (RLaws) (oid (RLaws) [cw true]) (otensor (RLaws) (O₁n).cap (oid (RLaws) [cw false]))))) r1)
    have j2 := i2.trans (congrArg₂ (otensor (RLaws)) r1 j1)
    have j3 := heq_ocomp (laws := RLaws) rfl rfl rfl (heq_of_eq m2) m1
    exact j3.trans (heq_of_eq j2)
  have eO : HEq (oid (RLaws) ([cw true] ++ [cw false])) (oid (RLaws) [cw true, cw false]) := HEq.rfl
  have hL := heq_ocomp (laws := RLaws) rfl rfl rfl (hL1.trans (heq_of_eq hF)) hM
  refine eq_of_heq (hL.trans (HEq.symm ?_))
  show HEq (ocomp (RLaws) _ (ocast _ _ _ _)) _
  exact heq_ocomp rfl rfl rfl hFz ((heq_ocast _ _ _).trans
    (heq_otensor rfl rfl rfl rfl eO (heq_otensor rfl rfl rfl rfl hFz eO)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
