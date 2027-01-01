module

public import SymPlGH.Evaluation.Odd.Record.RecDecode
public import SymPlGH.Evaluation.Odd.Record.LeafLitMem
public import SymPlGH.Evaluation.Odd.Record.FamNatStates
public import SymPlGH.Decision.Branch.CycDenoteRight
public import SymPlGH.Problem.EvenLocalNonzeroRouting
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The chart of the tested word at the odd replica (Section 44)

Section 44 (the row test is made only at `V_{L,0} V_{L,0}`, encoded by `2h` copies of `V`, pulling back at both
letters before the scalar test; the unit and its adjoint, the free presentations and the decoding are native on the
ambient legs), Theorem 15.22.

At an outcome `P` described by a certificate `w` with cyclic datum `cc`, and the datum `X` of the odd
branch at its odd replica, on the chain of the support pair at the whole reference:

* `oddColour_val`: the literal colours read as colours of the replica keep their numbers;
* `localPalette_oddReplica`: the local palette of the replica at `2^t` is its residue palette, its orders dividing
  `2^t`;
* `famNatRec_chart`: **every native state of the tested word `W^{2h}`, decoded on the lists of two colours, is the flat
  matrix of a generated state of `V_{L,0} V_{L,0}`** of the local palette of the replica (`chart_of_recStates` at the
  record placement of the replica: the encoded literal states are `η ⊗ e_r` in the coordinates of the record,
  `famRecVec_encVec`; the literal index of a coordinate is the number of the colours of its typed list word,
  `litIndex_eq_idx`; the copies of `V_{L,0}` into `V^h` are palette maps, `isPaletteMap_oddSortEnc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Word
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Evaluation.Odd
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Compile.Bal.OddPal
  SymPlGH.Decision.Compile.Bal.OddCol SymPlGH.Decision.Branch
open PlanarCounting.Statement (ExactFieldPresentation)

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {P : PrimaryData F B} {w : PrimCert}
  {c : SymPlGH.Decision.Run.SheetCode} {cc : CycCode} [NeZero cc.2.2.1]

local notation "Rl" => FramedCyclicPresentation.localPalette (oddReplicaFrame P) (2 ^ P.t)

/-- **The literal colours read as colours of the replica keep their numbers** (`replicaNum`, position `0` most
significant). -/
theorem oddColour_val (hn : cc.2.2.1 = P.n) (x : litC cc) : (oddColour hn x : ℕ) = (ColNum.num x : ℕ) := by
  have h1 : (oddColour hn x : ℕ) = ∑ i : Fin (repDeg cc), ((x (Fin.rev i)) : ℕ) * P.n ^ (i : ℕ) :=
    finFunctionFinEquiv_apply ((Equiv.arrowCongr Fin.revPerm (finCongr hn)) x)
  have h2 : (ColNum.num x : ℕ) = ∑ i : Fin (repDeg cc), ((x (Fin.rev i)) : ℕ) * cc.2.2.1 ^ (i : ℕ) :=
    finFunctionFinEquiv_apply ((Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin cc.2.2.1))) x)
  rw [h1, h2]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun t : ℕ => ((x (Fin.rev i)) : ℕ) * t ^ (i : ℕ)) hn.symm

variable (P) in
/-- **The local palette of the odd replica is its residue palette**: the orders of the replica, those of its frame,
divide `2^t` (`frameLeft_order`, `frameRight_order`), so loosening the phase at `2^t` changes nothing. -/
theorem localPalette_oddReplica :
    FramedCyclicPresentation.localPalette (oddReplicaFrame P) (2 ^ P.t) = (oddReplicaFrame P).residuePalette :=
  (oddReplicaFrame P).residuePalette.phaseLoosened_eq_of_orders_dvd
    (show P.frame.residuePalette.leftOrder ∣ 2 ^ P.t by rw [frameLeft_order P]; exact Nat.gcd_dvd_right _ _)
    (show P.frame.residuePalette.rightOrder ∣ 2 ^ P.t by rw [frameRight_order P]; exact Nat.gcd_dvd_right _ _)

variable (X : OddRNatDatum P) (L : ExactFieldPresentation)

open scoped Notation.GWX_ExtX

set_option hygiene false in
local notation "EncX" => famEnc X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv X.pass_al
  X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.hw X.lastCell
  (oddRepNum (cc_n_eq hw hcc))

set_option hygiene false in
local notation "NatX" => famNatRec L X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv
  X.pass_al X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.hw X.lastCell

set_option hygiene false in
local notation "SortX" => oddSortLetter (Rl) (2 ^ (cc.1 + 1)) (oddLeft_dvd hw hcc) (oddRight_dvd hw hcc) (false, 0)

set_option hygiene false in
local notation "VX" => oddV (Rl) (2 ^ (cc.1 + 1)) (oddLeft_dvd hw hcc) (oddRight_dvd hw hcc)

open scoped Notation.T₀

set_option hygiene false in
local notation "LitX" => litIndex (D := rnatDatum L X.M X.xfer X.O) rnatRecLetter
  (famEps L X.M X.xfer X.O OddRNatDatum.colours_pos X.conj X.keep X.roots (oddRepNum (cc_n_eq hw hcc))) (T₀)

/-- **Every native state of the tested word `W^{2h}` of the chain of the support pair, decoded on the lists of two
colours, is the flat matrix of a generated state of `V_{L,0} V_{L,0}`** of the local palette of the odd replica
(Theorem 15.22 and Section 44)Theorem -/
theorem famNatRec_chart (hw : CertMatches w P) (hcc : cycOf c w = some cc)
    (u : ((GWX).obj ((ExtX).wordObj (T₀))).bim.ι → ℂ) (hu : u ∈ (NatX) (T₀)) :
    ∃ φ ∈ (typedAlphabet (Rl) (oddReplicaFrame P).presentation.field.complexEmbedding).homSpan .empty
        (.tensor (.letter (SortX)) (.letter (SortX))),
      SymPlGH.Decision.Diagram.flat (C := litC cc) 2 0 (fun ys _ =>
        star (encVec (GWX) (ExtX) (EncX) (T₀)
          fun r _ => if r = idx (ys.flatMap (List.replicate (2 ^ (cc.1 + 1)))) then 1 else 0) ⬝ᵥ u) =
        matFM (dim := fun _ : Letter (Rl) => P.n ^ 4) (X := .empty) (Y := .tensor (.letter (SortX)) (.letter (SortX)))
          φ := by
  have hn := cc_n_eq hw hcc
  have hl : List.replicate (2 ^ (cc.1 + 1)) (VX) ++ List.replicate (2 ^ (cc.1 + 1)) (VX) =
      (T₀).map (recTL (P := P)) := by
    rw [List.map_replicate, ← List.replicate_add, ← two_mul, ← oddRecLetter_eq hw hcc false]
    rfl
  have hA : IsPaletteMap (oddReplicaFrame P).presentation.field.complexEmbedding (X := .letter (SortX))
      (Y := lstWord (List.replicate (2 ^ (cc.1 + 1)) (VX))) (lstCopy (List.replicate (2 ^ (cc.1 + 1)) (VX))) :=
    isPaletteMap_oddSortEnc (thetaData (oddReplica P) OddRNatDatum.colours_pos) (isPaletteMap_oddU hw hcc)
      (false, 0) (2 ^ (cc.1 + 1)) (ZMod.natCast_self _)
  have hcol' : ∀ b z, (((famEps L X.M X.xfer X.O OddRNatDatum.colours_pos X.conj X.keep X.roots
      (oddRepNum hn)) b).symm z : ℕ) =
      (ColNum.num ((oddColour hn).symm ((recEps X b).symm (rnatCoord L X.M X.xfer X.O (rnatRecLetter b) z))) : ℕ) := by
    intro b z
    cases b
    · exact oddRepNum_symm_val hn _
    · exact oddRepNum_symm_val hn _
  have hlit : ∀ y, (LitX) y =
      idx ((lstColours ((T₀).map (recTL (P := P))) (recTypedEquiv (D := rnatDatum L X.M X.xfer X.O) rnatLetter
        rnatRecLetter (recTL (P := P)) (recEps X) (rnatCoord L X.M X.xfer X.O) (T₀) y)).map (oddColour hn).symm) :=
    fun y => (litIndex_eq_idx (D := rnatDatum L X.M X.xfer X.O) rnatRecLetter _ _ (card_litC (cc := cc)).symm hcol'
      _ y).trans (congrArg idx ((congrArg (List.map (oddColour hn).symm)
        (lstColours_recTypedEquiv (D := rnatDatum L X.M X.xfer X.O) rnatLetter rnatRecLetter (recTL (P := P))
          (recEps X) (rnatCoord L X.M X.xfer X.O) (T₀) y)).trans (map_recCols _ _ _ _ _)).symm)
  exact chart_of_recStates (D := rnatDatum L X.M X.xfer X.O)
    (baseFrameData (shoreCharged X.M (mirrorR1 X.M) (mirrorRv X.M))
      (shoreFine X.M X.xfer (rightFine X.M X.xfer)) X.xfer (oddReplica P) OddRNatDatum.colours_pos X.conj X.keep
      X.roots) rnatLetter rnatRecLetter (recTL (P := P)) (recEps X) (recTL_agree X) (rnatCoord L X.M X.xfer X.O)
    (outerCodeChart_typed X.S.charts) (fun a => baseChart_typed _ _ (rnatLetter a))
    (rnatMatch L X.M X.xfer X.O OddRNatDatum.colours_pos X.conj X.keep X.roots)
    (rnat_h_letter L X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv X.pass_al X.pass_r1
      X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.hw X.lastCell)
    (outerCode_mul X.xfer X.S.charts X.roots) (outerCode_cross X.xfer X.S.charts X.S.hL X.S.hR)
    (outerCode_unit X.xfer X.S.charts X.roots) (fun h => local_adjoint (oddReplica P) X.conj X.keep h)
    (oddColour hn).symm (fun x => by rw [← oddColour_val hn, Equiv.apply_symm_apply])
    ((card_litC (cc := cc)).trans (litQ_eq_of_cert hcc hw)) (T₀) hl (List.length_replicate ..)
    (List.length_replicate ..) hA hA
    (fun r => encVec (GWX) (ExtX) (EncX) (T₀) fun r' _ => if r' = r then 1 else 0) (LitX)
    (fun r => famRecVec_encVec L X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv X.pass_al
      X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.hw X.cornerV_proj X.lastCell
      (oddRepNum hn) (T₀) fun r' _ => if r' = r then 1 else 0)
    hlit hu

end SymPlGH.Evaluation.Odd.Record
