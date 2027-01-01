module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCellTwoSlotK

/-!
# A map between passive words commuting with the cut crossing intertwines the cut opened cables (Lemma 15.17)

Lemma 15.16.

A map between two passive words, read at the second pair beside the word of a realized code, that commutes with the
crossing of the code cut by its range, placed at the first pair (a square at independent slot pairs), intertwines the
opened cables of the code through the two passive words cut by the range of the code (`passive_intertwines_cut`). The
proof is that of the case of a second code (`code_intertwines_cut`), with the two passive words in place of the word
of the second code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {R : OnePairRead S} (Kp : KPairRead R) {Os : OpenedCode S} (Xs : RealizedCode R Os)

/-- **A map between passive words commuting with the cut crossing at independent slot pairs intertwines the cut
opened cables** (Section 15). -/
theorem passive_intertwines_cut (T T' : PassiveWord S) {h : R.evalTree T.tree ⟶ R.evalTree T'.tree} (hh : R.act h)
    (L : Matrix (T.W × openedIdx S Os.word) (openedIdx S Os.word × T.W) ℂ)
    (L' : Matrix (T'.W × openedIdx S Os.word) (openedIdx S Os.word × T'.W) ℂ)
    (hL : CodeFamily.Carrier.Hom ((oldCarrier S Os.word).tensor T.carrier) (T.carrier.tensor (oldCarrier S Os.word))
      L)
    (hL' : CodeFamily.Carrier.Hom ((oldCarrier S Os.word).tensor T'.carrier)
      (T'.carrier.tensor (oldCarrier S Os.word)) L')
    (hT : treeCable (fun b => Os.letterPassA (wireDLetter period b)) T.tree =
      L.submatrix (Prod.map T.ξ id) (Prod.map id T.ξ))
    (hT' : treeCable (fun b => Os.letterPassA (wireDLetter period b)) T'.tree =
      L'.submatrix (Prod.map T'.ξ id) (Prod.map id T'.ξ))
    (hn : pairPassage ((pinCarrier S).tensor T'.carrier) * ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ
        (R.read h).submatrix (Prod.map id (T'.coord R).symm) (Prod.map id (T.coord R).symm)) =
      ((R.read h).submatrix (Prod.map id (T'.coord R).symm) (Prod.map id (T.coord R).symm) ⊗ₖ
        (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) * pairPassage ((pinCarrier S).tensor T.carrier))
    (sq : Kp.beside (R.wire Xs.l) h ≫ Kp.place (Xs.cutCab T'.tree) =
      Kp.place (Xs.cutCab T.tree) ≫ Kp.beside' (R.wire Xs.l) h) :
    Kp.model.Intertwines
      (successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ
        (L * ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix T.W T.W ℂ))))
      (successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ
        (L' * ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix T'.W T'.W ℂ))))
      ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ
        (R.read h).submatrix (Prod.map id (T'.coord R).symm) (Prod.map id (T.coord R).symm))
      ((R.read h).submatrix (Prod.map id (T'.coord R).symm) (Prod.map id (T.coord R).symm) ⊗ₖ
        (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ)) := by
  have hL2 := (Os.oldE.kron (CodeFamily.Carrier.Hom.id T.carrier)).comp hL
  have hL2' := (Os.oldE.kron (CodeFamily.Carrier.Hom.id T'.carrier)).comp hL'
  exact passive_intertwines_of Kp Xs T T' hh (Xs.cutCab_act _) (Xs.cutCab_act _)
    (passive_cable_of_read Kp Xs T (Xs.cutCab_act _) _ hL2 (Xs.cutCab_read_passive T _ hT))
    (passive_cable_of_read Kp Xs T' (Xs.cutCab_act _) _ hL2' (Xs.cutCab_read_passive T' _ hT')) hn sq

end SymPlGH.Evaluation.Odd.Record
