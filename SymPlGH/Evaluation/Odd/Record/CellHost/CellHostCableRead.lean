module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPtReadBase
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading of the cable of the cut passages of a code through a list of letters (Lemmas 15.17 and 13.19)

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its
letters), Lemma 13.19 (for a word take successive passages).

The host cable of a code through a tree of letters is the generic cable of its passages
(`RNatCell.treeHostCab_eq_ptTreeCab`). Read at the pairs of outer points, the point moved forward across the word of
a list turns the reading of the cable of the cut passages into the successive passage of the readings of the cut
passages through the letters with the point moved forward across the letter (`RNatCell.hostCable_opened`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.OrderedCoordinateMatrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY Notation.CRY
  Notation.CRc Notation.ExtCY_2 Notation.RngY Notation.AlphY Notation.BWY Notation.WAY Notation.EWY Notation.crComp

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

/-- **The cut passage of a code through a letter, as a passage through the letter of the wire words.** -/
abbrev cellHostLetterPass (b : Bool) : U ⊗ (cellWireLetter Y b).obj ⟶ (cellWireLetter Y b).obj ⊗ U :=
  letterHostPass Y Pp b

/-- The host cable through a tensor product of trees is the cable of the host cables through the trees. -/
theorem treeHostCab_tensor_step (x y : WireTree) :
    treeHostCab Y Pp (.tensor x y) = ptCableStep (treeHostCab Y Pp x) (treeHostCab Y Pp y) :=
  rfl

/-- **The host cable of a code through a tree of letters is the generic cable of its cut passages.** -/
theorem treeHostCab_eq_ptTreeCab (x : WireTree) :
    treeHostCab Y Pp x = ptTreeCab (cellWireWords Y) (cellWireLetter Y) ((ρ_ U).hom ≫ e ≫ (λ_ U).inv)
      (cellHostLetterPass Y Pp) x := by
  induction x with
  | unit => rfl
  | letter b => rfl
  | tensor x y ihx ihy => exact (treeHostCab_tensor_step Y Pp x y).trans (congrArg₂ ptCableStep ihx ihy)

/-- **The reading of the cable of the cut passages of a code through the word of a list** (Lemmas 15.17 and 13.19):
the point moved forward across the word of the list turns it into the successive passage of the readings of the cut
passages through the letters, with the point moved forward across the letter. -/
theorem hostCable_opened (K : CellWordCode Y U e mu u) (l : List Bool) :
    passInMat ((cellPtRead Y).pass (wireListWord Y l)) ((cellPtRead Y).ι U) *
        ptOpRd (cellPtRead Y) (hostCable Y Pp l) =
      ptListCab (cellPtRead Y) (cellWireWords Y) (cellWireLetter Y)
        (passInMat ((cellPtRead Y).pass (𝟙_ _)) ((cellPtRead Y).ι U) *
          ptOpRd (cellPtRead Y) ((ρ_ U).hom ≫ e ≫ (λ_ U).inv))
        (fun b => passInMat ((cellPtRead Y).pass (cellWireLetter Y b).obj) ((cellPtRead Y).ι U) *
          ptOpRd (cellPtRead Y) (cellHostLetterPass Y Pp b)) l := by
  have hc₀ : ((ρ_ U).hom ≫ e ≫ (λ_ U).inv).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).rightUnitor_mem _)
      ((EActY).comp_mem (CellWordCode.he K) (ChainData.leftUnitor_inv_actual (act := EActY) _))
  have h := ptTreeCab_ofList_opened (K := cellPtRead Y) (P := cellWireWords Y) (letter := cellWireLetter Y)
    (cellPtRead_baseAssoc Y U) (fun _ h => h) (fun X Z _ _ => cellPairPassMat_tensor Y X Z)
    (fun b => cellPairPassMat_unitary Y _) (c₀ := (ρ_ U).hom ≫ e ≫ (λ_ U).inv) (p := cellHostLetterPass Y Pp) hc₀
    (fun b => cellPassMap_actual Y K Pp b) l
  exact (congrArg (fun f => passInMat ((cellPtRead Y).pass (wireListWord Y l)) ((cellPtRead Y).ι U) *
    ptOpRd (cellPtRead Y) f) (treeHostCab_eq_ptTreeCab Y Pp (WireTree.ofList l))).trans h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
