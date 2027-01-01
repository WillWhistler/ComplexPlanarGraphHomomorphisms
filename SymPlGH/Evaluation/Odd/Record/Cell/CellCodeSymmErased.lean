module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSymmFrame
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSquareNat

/-!
# The symmetry of the crossings of the codes of a cell from their two-pair symmetry (Section 15)

Lemma 15.17 (the relative crossing at two independent slot pairs, whose square with the reverse is the
identity), Lemma 15.16.

The two-pair symmetry of a crossing and a reverse crossing at the trivial slot permutation is the equation of the
double crossing at the cell, the maps of the words being determined by their opened transports
(`RNatCell.erased_of_twoPairSymm₂`). So the frame readings of the squares of the crossings with the ranges and the
two-pair symmetry of every pair of codes give the symmetry of the crossings of the codes of a cell
(`RNatCell.cellCodes_symm_of_twoPairSymm₂`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The equation of the double crossing at the cell from the two-pair symmetry** at the trivial slot permutation:
the compressions of the two sides agree, and maps of the words with the same opened transport are equal. -/
theorem erased_of_twoPairSymm₂ {U V : (onePairRead Y).𝒜} {e : U ⟶ U} {f : V ⟶ V} {x : U ⊗ V ⟶ V ⊗ U}
    {y : V ⊗ U ⟶ U ⊗ V} (he : (onePairRead Y).act e) (hf : (onePairRead Y).act f) (hx : (onePairRead Y).act x)
    (hy : (onePairRead Y).act y) (h : Y.TwoPairSymm₂ e f x y) :
    (V ◁ e) ≫ ((f ▷ U) ≫ y ≫ (U ◁ f)) ≫ ((e ▷ V) ≫ x ≫ (V ◁ e)) ≫ (f ▷ U) = (V ◁ e) ≫ (f ▷ U) := by
  have aR := (onePairRead Y).act_whiskerRight hf U
  have aL := (onePairRead Y).act_whiskerLeft V he
  have aR' := (onePairRead Y).act_whiskerRight he V
  have aL' := (onePairRead Y).act_whiskerLeft U hf
  have ax : (onePairRead Y).act ((e ▷ V) ≫ x ≫ (V ◁ e)) :=
    (onePairRead Y).act_comp aR' ((onePairRead Y).act_comp hx aL)
  have ay : (onePairRead Y).act ((f ▷ U) ≫ y ≫ (U ◁ f)) :=
    (onePairRead Y).act_comp aR ((onePairRead Y).act_comp hy aL')
  have hL : (onePairRead Y).act ((V ◁ e) ≫ ((f ▷ U) ≫ y ≫ (U ◁ f)) ≫ ((e ▷ V) ≫ x ≫ (V ◁ e)) ≫ (f ▷ U)) :=
    (onePairRead Y).act_comp aL ((onePairRead Y).act_comp ay ((onePairRead Y).act_comp ax aR))
  have hR : (onePairRead Y).act ((V ◁ e) ≫ (f ▷ U)) := (onePairRead Y).act_comp aL aR
  have one : ∀ {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
      (M : Matrix (Fin Y.O.k × Y₂) (Fin Y.O.k × Y₁) ℂ), kronConj (Y.O.res.α 1) M = M := fun M => by
    rw [Y.O.res.α_one]
    simp [kronConj]
  have h1 := h 1
  simp only [one, cmpFM_eq] at h1
  have c : FrameBank.cmp (R := Y.O.res)
      (wireFM Y ((V ◁ e) ≫ ((f ▷ U) ≫ y ≫ (U ◁ f)) ≫ ((e ▷ V) ≫ x ≫ (V ◁ e)) ≫ (f ▷ U))) =
      FrameBank.cmp (R := Y.O.res) (wireFM Y ((V ◁ e) ≫ (f ▷ U))) := by
    rw [cmp_wireFM_comp Y aL ((onePairRead Y).act_comp ay ((onePairRead Y).act_comp ax aR)),
      cmp_wireFM_comp Y ay ((onePairRead Y).act_comp ax aR), cmp_wireFM_comp Y ax aR,
      cmp_wireFM_comp Y aR ((onePairRead Y).act_comp hy aL'), cmp_wireFM_comp Y hy aL',
      cmp_wireFM_comp Y aR' ((onePairRead Y).act_comp hx aL), cmp_wireFM_comp Y hx aL, cmp_wireFM_comp Y aL aR]
    rw [show FrameBank.cmp (R := Y.O.res) (wireFM Y (f ▷ U)) *
        (FrameBank.cmp (R := Y.O.res) (wireFM Y (V ◁ e)) * FrameBank.cmp (R := Y.O.res) (wireFM Y x) *
          FrameBank.cmp (R := Y.O.res) (wireFM Y (e ▷ V))) *
        (FrameBank.cmp (R := Y.O.res) (wireFM Y (U ◁ f)) * FrameBank.cmp (R := Y.O.res) (wireFM Y y) *
          FrameBank.cmp (R := Y.O.res) (wireFM Y (f ▷ U))) * FrameBank.cmp (R := Y.O.res) (wireFM Y (V ◁ e)) =
      FrameBank.cmp (R := Y.O.res) (wireFM Y (f ▷ U)) * FrameBank.cmp (R := Y.O.res) (wireFM Y (V ◁ e)) *
        FrameBank.cmp (R := Y.O.res) (wireFM Y x) *
        (FrameBank.cmp (R := Y.O.res) (wireFM Y (e ▷ V)) * FrameBank.cmp (R := Y.O.res) (wireFM Y (U ◁ f))) *
        FrameBank.cmp (R := Y.O.res) (wireFM Y y) *
        (FrameBank.cmp (R := Y.O.res) (wireFM Y (f ▷ U)) * FrameBank.cmp (R := Y.O.res) (wireFM Y (V ◁ e))) from
      mul_reassoc_eight]
    exact h1
  have tL := (openedTr_of_act Y hL).1
  have tR := (openedTr_of_act Y hR).1
  simp only [cmpFM_eq] at tL tR
  rw [c] at tL
  exact ObjectProperty.hom_ext _ (Y.eq_of_openedTr tL tR)

variable (Lc : RNatSort → LeftOpenedCode S) (X : ∀ t, RealizedCode (onePairRead Y) (cellCodes Y Lc t))

/-- **(for Lemma 15.17) for the codes of a cell from their two-pair symmetry** (Lemma 15.17): the
frame readings of the squares
of the crossings, cut by the ranges, with the ranges, and the two-pair symmetry of the cut crossings of every pair of
codes with the projections of the codes give the symmetry of the crossings of the codes. -/
theorem cellCodes_symm_of_twoPairSymm₂
    (hrE : ∀ s t, FrameReadings Y (secondPair Y) ((onePairRead Y).wire (X s).l) (X t).range
      ((X s).cutCab (WireTree.ofList (X t).l)) ((X s).cutCab (WireTree.ofList (X t).l)))
    (hsym : ∀ s t, Y.TwoPairSymm₂ (X s).proj (X t).proj ((X s).cutCab (WireTree.ofList (X t).l))
      ((X t).cutCab (WireTree.ofList (X s).l))) (s t : RNatSort) :
    newCross (cellCodes Y Lc t) (cellCodes Y Lc s) * ((cellCodes Y Lc t).code.P ⊗ₖ (cellCodes Y Lc s).code.P) =
      (newCross (cellCodes Y Lc s) (cellCodes Y Lc t))ᴴ *
        ((cellCodes Y Lc t).code.P ⊗ₖ (cellCodes Y Lc s).code.P) :=
  Y.cellCodes_symm_of_readings Lc X hrE (fun s t => Y.symmReadings_of_twoPairSymm₂ (secondPair Y)
    (X s).proj_act (X t).proj_act ((X s).cutCab_act _) ((X t).cutCab_act _) (hsym s t)
    (Y.erased_of_twoPairSymm₂ (X s).proj_act (X t).proj_act ((X s).cutCab_act _) ((X t).cutCab_act _) (hsym s t)))
    s t

end RNatCell

end SymPlGH.Evaluation.Odd.Record
