module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotReadingsHom
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The square of a cut crossing with a map of passive words over two independent slot pairs (Lemmas 15.17 and 15.16)

Lemma 15.17, Section 15 (every structural map lifts to the transported objects,
naturally for the passages of the other neutral lifts), Lemma 15.16.

For a code of the cell realized on a word of the wire and an actual map `h` between two passive words, the cut crossing
of the code commutes with `h` placed at the second pair (`kPair_cutCab_square_of_conj`), as soon as the cut crossing
is natural for `h` and for every map supported over the whole bank whose opened transport is a slot conjugate of that
of `h`: the frame readings (`frameReadings_of_conj`) give the square over two slot pairs.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.AlphY Notation.FullCY

/-- **The cut crossing of a code commutes with a map of passive words placed at the second slot
pair** (Lemma 15.17): from
its square with the map and with every map supported over the whole bank whose opened transport is a slot conjugate of
that of the map, by one or two slot permutations. -/
theorem kPair_cutCab_square_of_conj {Os : OpenedCode S} (Xs : RealizedCode (onePairRead Y) Os) (T T' : PassiveWord S)
    {h : (onePairRead Y).evalTree T.tree ⟶ (onePairRead Y).evalTree T'.tree} (hh : (onePairRead Y).act h)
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
    (sq : ((onePairRead Y).wire Xs.l ◁ h) ≫ Xs.cutCab T'.tree = Xs.cutCab T.tree ≫ (h ▷ (onePairRead Y).wire Xs.l))
    (hnat₂ : ∀ g₀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort),
      ∀ ψ : (onePairRead Y).evalTree T.tree ⟶ (onePairRead Y).evalTree T'.tree,
        OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y h))) →
          (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
            ((onePairRead Y).wire Xs.l ◁ ψ) ≫ Xs.cutCab T'.tree = Xs.cutCab T.tree ≫ (ψ ▷ (onePairRead Y).wire Xs.l))
    (hnat₁ : ∀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort),
      ∀ ψ : (onePairRead Y).evalTree T.tree ⟶ (onePairRead Y).evalTree T'.tree,
        OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₁) (cmpFM Y h)) →
          (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
            ((onePairRead Y).wire Xs.l ◁ ψ) ≫ Xs.cutCab T'.tree = Xs.cutCab T.tree ≫ (ψ ▷ (onePairRead Y).wire Xs.l)) :
    (kPairRead Y).beside ((onePairRead Y).wire Xs.l) h ≫ (kPairRead Y).place (Xs.cutCab T'.tree) =
      (kPairRead Y).place (Xs.cutCab T.tree) ≫ (kPairRead Y).beside' ((onePairRead Y).wire Xs.l) h := by
  have hLc := (Os.oldE.kron (CodeFamily.Carrier.Hom.id T.carrier)).comp hL
  have hLc' := (Os.oldE.kron (CodeFamily.Carrier.Hom.id T'.carrier)).comp hL'
  have hn := Xs.pinWordPass_of_read T _ hLc (Xs.cutCab_read_passive T L hT)
  have hn' := Xs.pinWordPass_of_read T' _ hLc' (Xs.cutCab_read_passive T' L' hT')
  exact twoPairRead_sq_of_readings Y (secondPair Y) _ hh _ _ (Xs.cutCab_act _) (Xs.cutCab_act _) hn hn'
    (frameReadings_of_conj Y (secondPair Y) hh (Xs.cutCab_act _) (Xs.cutCab_act _) sq hnat₂ hnat₁)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
