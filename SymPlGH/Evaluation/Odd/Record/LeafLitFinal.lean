module

public import SymPlGH.Evaluation.Odd.Record.LeafLitMem
public import SymPlGH.Evaluation.Odd.Record.LeafLitCoupons

/-!
# The leaf literal states of the odd column form are realized states of the record (Section 44)

Theorem 43.4 (the primitive states include the empty state and `σ_p = (1 ⊗ ι_Y p ι_X^*) cup`), Section 44 (the palette
of the cyclic datum on the carriers `V`, `V^∨`, with the table convention that a closed internal placement reads `f`
and a completed edge reads `H/√q`), Theorem 15.22.

* `oddGenState_all`: every generator of the palette of the cyclic datum of a certificate has its palette state on the
  local palette of the odd replica of the outcome: the copies, the edge (the source bent at its input or its output),
  and the coupons (the replicated fields of their grades);
* `famLeafLit_mem`: **every leaf literal state of the column form, read at the literal indices of the coordinates of
  its record word, is a realized state of the record placement of the odd replica.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Compile.Bal.OddPal
  SymPlGH.Decision.Compile.Bal.OddCol SymPlGH.Decision.Branch
open PlanarCounting.Statement (ExactFieldPresentation)

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {P : PrimaryData F B} {w : PrimCert}
  {c : SymPlGH.Decision.Run.SheetCode} {cc : CycCode} [NeZero cc.2.2.1]

/-- **Every generator of the palette of the cyclic datum has its palette state** on the local palette of the odd
replica (Section 44, the table convention; D.6.3). -/
theorem oddGenState_all (hw : CertMatches w P) (hcc : cycOf c w = some cc) :
    ∀ g ∈ oddGens cc, OddGenState (frameEmb (oddReplicaFrame P)) cc (oddLeft_dvd hw hcc) (oddRight_dvd hw hcc)
      (oddColour (cc_n_eq hw hcc)) g :=
  oddGenState_of (oddColour (cc_n_eq hw hcc)) (thetaData (oddReplica P) OddRNatDatum.colours_pos)
    (oddReplica_block hw hcc) (ogState_edgeLR cc (repDeg cc)) (ogState_edgeRL cc (repDeg cc))
    (ogState_edgeLRd cc (repDeg cc)) (ogState_edgeRLd cc (repDeg cc))
    (oddGenState_coupon hw hcc fun s u f a => ogState_coupon cc (repDeg cc) s u f a)

/-- **Every leaf literal state of the column form is a realized state of the record placement of the odd replica**
(Theorem 43.4 with Section 44 and Theorem 15.22), read at the literal indices of the coordinates of its record word:
the encoded palette
state of a slot, its bent encoded adjoint, the bent encoded identity of a sort, and the empty state. -/
theorem famLeafLit_mem (X : OddRNatDatum P) (hw : CertMatches w P) (hcc : cycOf c w = some cc)
    (L : ExactFieldPresentation) (ρ : Option (OddLeafRow cc)) :
    (rnatPlacement L X.M X.xfer X.O OddRNatDatum.colours_pos X.conj X.keep X.roots).StateMem X.O.sort X.O.res
      (.word (recWord rnatRecLetter (leafWordD cc ρ)))
      (Matrix.of fun y (_ : WordIdx (rnatDatum L X.M X.xfer X.O).letterDim []) =>
        leafLit cc (sortIota cc) ρ (litIndex (D := rnatDatum L X.M X.xfer X.O) rnatRecLetter
          (famEps L X.M X.xfer X.O OddRNatDatum.colours_pos X.conj X.keep X.roots (oddRepNum (cc_n_eq hw hcc)))
          (leafWordD cc ρ) y) 0) :=
  famLeafLit_mem_of X hw hcc L (oddGenState_all hw hcc) ρ

end SymPlGH.Evaluation.Odd.Record
