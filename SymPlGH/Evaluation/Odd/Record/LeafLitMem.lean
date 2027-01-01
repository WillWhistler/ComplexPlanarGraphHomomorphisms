module

public import SymPlGH.Evaluation.Odd.Record.LeafLitDatum
public import SymPlGH.Evaluation.Odd.Record.FamEncStates

/-!
# The leaf literal states of the odd column form are realized states of the record (Section 44)

Theorem 43.4 and Section 44 (the carriers `V = V_{L,1}`, `V^∨ = V_{L,-1}` and the encodings of the
sorts), Theorem 15.22.

At an outcome `P` of the reduction of Section 44 described by a certificate `w` with cyclic datum `cc`, and the datum
`X` of the odd branch at its odd replica:

* `recEps`, `recTL_agree`: the record letters of `W`, `Wᵛ` are placed as the base letters `V`, `Vᵛ`, single typed
  letters of the local palette with their pin charts;
* `famLeafLit_mem_of`: **every leaf literal state of the column form, read at the literal indices of the coordinates
  of its record word, is a realized state of the record placement of the odd replica**, when every generator of the
  palette of the datum has its palette state on the local palette of the replica.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Compile.Bal.OddPal
  SymPlGH.Decision.Compile.Bal.OddCol SymPlGH.Decision.Branch
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {P : PrimaryData F B} {w : PrimCert}
  {c : SymPlGH.Decision.Run.SheetCode} {cc : CycCode} [NeZero cc.2.2.1]

local notation "Rl" => FramedCyclicPresentation.localPalette (oddReplicaFrame P) (2 ^ P.t)

variable (X : OddRNatDatum P)

/-- The coordinates of the base letters `V`, `Vᵛ` as those of their typed letters. -/
def recEps : ∀ b : Bool, Index (fun _ : Letter (Rl) => P.n ^ 4) (.letter (recTL (P := P) b)) ≃
    baseY ShoreCharged (shoreFine X.M X.xfer (rightFine X.M X.xfer)) (rnatLetter (rnatRecLetter b))
  | false => Equiv.refl _
  | true => Equiv.refl _

/-- **The base letters `V`, `Vᵛ` are placed as their typed letters**, with their pin charts. -/
theorem recTL_agree (b : Bool) :
    CutAgree (shores ((baseFrameData (shoreCharged X.M (mirrorR1 X.M) (mirrorRv X.M))
        (shoreFine X.M X.xfer (rightFine X.M X.xfer)) X.xfer (oddReplica P) OddRNatDatum.colours_pos X.conj X.keep
        X.roots).letterWord (rnatLetter (rnatRecLetter b))))
      (currents ((baseFrameData (shoreCharged X.M (mirrorR1 X.M) (mirrorRv X.M))
        (shoreFine X.M X.xfer (rightFine X.M X.xfer)) X.xfer (oddReplica P) OddRNatDatum.colours_pos X.conj X.keep
        X.roots).letterWord (rnatLetter (rnatRecLetter b))))
      ((baseFrameData (shoreCharged X.M (mirrorR1 X.M) (mirrorRv X.M))
        (shoreFine X.M X.xfer (rightFine X.M X.xfer)) X.xfer (oddReplica P) OddRNatDatum.colours_pos X.conj X.keep
        X.roots).letterChart (rnatLetter (rnatRecLetter b)))
      (shores (.letter (recTL (P := P) b) : Word (Letter (Rl))))
      (currents (.letter (recTL (P := P) b) : Word (Letter (Rl)))) (wordPinChart (.letter (recTL (P := P) b)))
      (recEps X b) := by
  cases b
  · exact CutAgree.refl' _ _ _
  · exact CutAgree.refl' _ _ _

/-- **Every leaf literal state of the column form is a realized state of the record placement of the odd replica**
(Theorem 43.4 with Section 44 and Theorem 15.22), read at the literal indices of the coordinates of its record word,
when every
generator of the palette of the datum has its palette state on the local palette of the replica. -/
theorem famLeafLit_mem_of (hw : CertMatches w P) (hcc : cycOf c w = some cc) (L : ExactFieldPresentation)
    (hgen : ∀ g ∈ oddGens cc, OddGenState (frameEmb (oddReplicaFrame P)) cc (oddLeft_dvd hw hcc)
      (oddRight_dvd hw hcc) (oddColour (cc_n_eq hw hcc)) g)
    (ρ : Option (OddLeafRow cc)) :
    (rnatPlacement L X.M X.xfer X.O OddRNatDatum.colours_pos X.conj X.keep X.roots).StateMem X.O.sort X.O.res
      (.word (recWord rnatRecLetter (leafWordD cc ρ)))
      (Matrix.of fun y (_ : WordIdx (rnatDatum L X.M X.xfer X.O).letterDim []) =>
        leafLit cc (sortIota cc) ρ (litIndex (D := rnatDatum L X.M X.xfer X.O) rnatRecLetter
          (famEps L X.M X.xfer X.O OddRNatDatum.colours_pos X.conj X.keep X.roots (oddRepNum (cc_n_eq hw hcc)))
          (leafWordD cc ρ) y) 0) := by
  obtain ⟨Mi⟩ := exists_localComplexMirror (oddReplica P)
  have hrow := exists_leafRowState (oddColour (cc_n_eq hw hcc)) (thetaData (oddReplica P) OddRNatDatum.colours_pos)
    (oddU P cc) (isPaletteMap_oddU hw hcc) (oddU_apply hw hcc) hgen ρ
  have hrow' : RowState (frameEmb (oddReplicaFrame P)) (oddColour (cc_n_eq hw hcc))
      ((leafWordD cc ρ).map (recTL (P := P))) (leafRowFn cc ρ) :=
    RowState.of_eq (List.map_congr_left fun b _ => oddRecLetter_eq hw hcc b) rfl hrow
  have hstate := stateMem_of_rowState (D := rnatDatum L X.M X.xfer X.O)
    (baseFrameData (shoreCharged X.M (mirrorR1 X.M) (mirrorRv X.M))
      (shoreFine X.M X.xfer (rightFine X.M X.xfer)) X.xfer (oddReplica P) OddRNatDatum.colours_pos X.conj X.keep
      X.roots) rnatLetter rnatRecLetter (recTL (P := P)) (recEps X) (recTL_agree X) (rnatCoord L X.M X.xfer X.O)
    (outerCodeChart_typed X.S.charts) (fun a => baseChart_typed _ _ (rnatLetter a))
    (thetaData (oddReplica P) OddRNatDatum.colours_pos) Mi X.O.sort X.O.res (oddColour (cc_n_eq hw hcc))
    (leafWordD cc ρ) hrow'
  refine hstate.congr ?_
  ext y j
  have hcol : ∀ b z, (((famEps L X.M X.xfer X.O OddRNatDatum.colours_pos X.conj X.keep X.roots
      (oddRepNum (cc_n_eq hw hcc))) b).symm z : ℕ) =
      (ColNum.num ((oddColour (cc_n_eq hw hcc)).symm ((recEps X b).symm
        (rnatCoord L X.M X.xfer X.O (rnatRecLetter b) z))) : ℕ) := by
    intro b z
    cases b
    · exact oddRepNum_symm_val (cc_n_eq hw hcc) _
    · exact oddRepNum_symm_val (cc_n_eq hw hcc) _
  have hcols : (lstColours ((leafWordD cc ρ).map (recTL (P := P)))
      ((recTypedEquiv (D := rnatDatum L X.M X.xfer X.O) rnatLetter rnatRecLetter (recTL (P := P)) (recEps X)
        (rnatCoord L X.M X.xfer X.O) (leafWordD cc ρ)) y)).map (oddColour (cc_n_eq hw hcc)).symm =
      recCols (D := rnatDatum L X.M X.xfer X.O) rnatRecLetter (fun b z => (oddColour (cc_n_eq hw hcc)).symm
        ((recEps X b).symm (rnatCoord L X.M X.xfer X.O (rnatRecLetter b) z))) (leafWordD cc ρ) y :=
    (congrArg (List.map (oddColour (cc_n_eq hw hcc)).symm)
      (lstColours_recTypedEquiv (D := rnatDatum L X.M X.xfer X.O) rnatLetter rnatRecLetter (recTL (P := P))
        (recEps X) (rnatCoord L X.M X.xfer X.O) (leafWordD cc ρ) y)).trans
      (map_recCols (D := rnatDatum L X.M X.xfer X.O) rnatRecLetter _ _ (leafWordD cc ρ) y)
  have hidx := litIndex_eq_idx (D := rnatDatum L X.M X.xfer X.O) rnatRecLetter
    (fun b z => (oddColour (cc_n_eq hw hcc)).symm ((recEps X b).symm
      (rnatCoord L X.M X.xfer X.O (rnatRecLetter b) z))) _ (card_litC (cc := cc)).symm hcol (leafWordD cc ρ) y
  have hflat := flat_apply_idx (C := litC cc) (fun z (_ : List (litC cc)) => leafRowFn cc ρ z) _ []
    (length_recCols (D := rnatDatum L X.M X.xfer X.O) rnatRecLetter
      (fun b z => (oddColour (cc_n_eq hw hcc)).symm ((recEps X b).symm
        (rnatCoord L X.M X.xfer X.O (rnatRecLetter b) z))) (leafWordD cc ρ) y) rfl
  simp only [Matrix.of_apply]
  rw [hcols, leafLit_eq_flat, hidx]
  exact hflat.symm

end SymPlGH.Evaluation.Odd.Record
