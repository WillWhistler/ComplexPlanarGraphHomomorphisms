module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActPairRight
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActMember
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPointActual
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The action with the pin moved on the opened word of the comparison code: entries and membership (Lemma 15.17)

Lemma 15.17, Lemma 15.23 (the
entries lie in a number field).

* `cellPinActOn_algebraic`: the action with the pin moved on an opened word equal to the opened word of `X₁ X₂` has
  algebraic entries (the premise `actAlg`);
* `cellPinActOn_midMat_mem`: its matrix in the middle of the pair is a member (the premise `hM` of the actuality of
  the adjoint slices at the first fused letter);
* `cellPinActOn_actualAdj`: **the adjoint slices of the action of the comparison code of the first fused letter by
  the action with the pin moved are actual** (the premise `hactualAdj` at the first fused letter).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY Notation.Lp

variable {Y}

/-- **The action with the pin moved on an opened word equal to the opened word of `X₁ X₂` has algebraic entries.** -/
theorem cellPinActOn_algebraic {w : List (Fin (Charged.dLetters period))} {X₁ X₂ : Detectors.Alpha.AWords (LObjY)}
    {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : r.hom ∈ (EActY).actual)
    (hl : l.hom ∈ (EActY).actual) (hw : w = keptWord Y (X₁ ⊗ X₂)) :
    ∀ x u v, IsAlgebraic ℚ (cellPinActOn Y hw r l x u v) := fun x =>
  cellPinAct_algebraic (Y := Y) hr hl (cast (congrArg (openedIdx S) hw) x)

/-- **The matrix of the action with the pin moved in the middle of the pair is a member** on an opened word equal to
the opened word of `X₁ X₂` (Lemma 15.17). -/
theorem cellPinActOn_midMat_mem {w : List (Fin (Charged.dLetters period))} {X₁ X₂ : Detectors.Alpha.AWords (LObjY)}
    {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : r.hom ∈ (EActY).actual)
    (hl : l.hom ∈ (EActY).actual) (hw : w = keptWord Y (X₁ ⊗ X₂)) :
    (fun (y : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ([true] ++ [false])))
        (x : (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [true]) × openedIdx S w) ×
          WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [false])) =>
      cellPinActOn Y hw r l x.1.2 y (x.1.1.1, x.2)) ∈ (Lp).currentCodeMapBank
      (Fin.append (Fin.append (shores (keptPalWord D period (wireKept period [true])))
        (shores (openedKeptWord D period w))) (shores (keptPalWord D period (wireKept period [false]))))
      (shores (keptPalWord D period (wireKept period ([true] ++ [false]))))
      (Fin.append (Fin.append (currents (keptPalWord D period (wireKept period [true])))
        (currents (openedKeptWord D period w))) (currents (keptPalWord D period (wireKept period [false]))))
      (currents (keptPalWord D period (wireKept period ([true] ++ [false]))))
      (orderedProductChart (orderedProductChart (chargedWordChart D period (wireKept period [true]))
        (openedKeptChart S w)) (chargedWordChart D period (wireKept period [false])))
      (chargedWordChart D period (wireKept period ([true] ++ [false]))) := by
  subst hw
  exact cellPinAct_midMat_mem hr hl

/-- **The adjoint slices of the action of the comparison code of the first fused letter are actual** (Lemma 15.17: the
reader and its adjoint are actual) when its points act by the action with the pin moved of actual maps. -/
theorem cellPinActOn_actualAdj {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)
    {X₁ X₂ : Detectors.Alpha.AWords (LObjY)}
    {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : r.hom ∈ (EActY).actual)
    (hl : l.hom ∈ (EActY).actual) (hw : (Dt (RNatSort.comp 0)).word = keptWord Y (X₁ ⊗ X₂))
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hA : Act 0 = cellPinActOn Y hw r l) :
    (fun (cy : (Dt (RNatSort.comp 0)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        (chargedPair period 0)) y => (placeSlice (openedPointAction Dt L Act 0) cy.1)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank
      (shores (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period 0)))
      (Fin.append (shores (openedKeptWord D period (Dt (RNatSort.comp 0)).word)) (shores (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period 0))))
      (currents (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period 0)))
      (Fin.append (currents (openedKeptWord D period (Dt (RNatSort.comp 0)).word)) (currents (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period 0))))
      (pairPinChart D period 0)
      (orderedProductChart (openedKeptChart S (Dt (RNatSort.comp 0)).word * (Dt (RNatSort.comp 0)).emb)
        (pairPinChart D period 0)) := by
  have hM := cellPinActOn_midMat_mem hr hl hw
  refine openedPointAction_actualAdj Y.xfer C Y.positive Y.conj Y.keep L 0 Act ?_
  rw [hA]
  exact hM

end RNatCell

end SymPlGH.Evaluation.Odd.Record
