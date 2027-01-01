module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftCore
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortHBr
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The host cable of a code with lift data after its projection (Lemma 15.17)

Lemma 15.17 (the crossings of the codes on their ranges are the crossings of the lifts).

For a code `c` of the cell with lift data `L` (`CellLiftData`), after the projection of the code at the input:

* `cut_eq_of_bridge` (generic): a bridge `(P ▷ T) S = (P ▷ T)(P ▷ T) U (T ◁ P)(T ◁ P)` with `U` carrying `P` and
  `P` idempotent gives `(P ▷ T) S = (P ▷ T) U`;
* `sortCut_lift`: **the cut crossing of the code through a tree is the passage `L.U` of the lift word after the
  projection**;
* `sortG1_lift`: **the host cable `sortG1` of the code through the realization word of the vacuum lift `x`, after
  the projection, is `L.U` after the projection** (`G A = H A` at the pair of the cell).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section Generic

/-- **A bridge with a carried passage and an idempotent projection is an equation after the projection**:
`(P ▷ T) S = (P ▷ T)(P ▷ T) U (T ◁ P)(T ◁ P)`, `(P ▷ T) U = U (T ◁ P)`, `P P = P` give `(P ▷ T) S = (P ▷ T) U`. -/
theorem cut_eq_of_bridge {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {W T : 𝒞} (P : W ⟶ W)
    (S U : W ⊗ T ⟶ T ⊗ W) (hp : P ≫ P = P)
    (hb : (P ▷ T) ≫ S = (P ▷ T) ≫ (P ▷ T) ≫ U ≫ (T ◁ P) ≫ (T ◁ P)) (hc : (P ▷ T) ≫ U = U ≫ (T ◁ P)) :
    (P ▷ T) ≫ S = (P ▷ T) ≫ U := by
  have e : (P ▷ T) ≫ (P ▷ T) = P ▷ T := by rw [← comp_whiskerRight, hp]
  have e' : (T ◁ P) ≫ (T ◁ P) = T ◁ P := by rw [← MonoidalCategory.whiskerLeft_comp, hp]
  rw [hb, reassoc_of% e, e', ← hc, reassoc_of% e]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.RngY Notation.GP_2 Notation.GEY_2
  Notation.CEY_2 Notation.LP Notation.UReal

/-! ### The realizations of the probes and of the total-zero lifts -/


open scoped Notation.LObjY Notation.RY Notation.EWY Notation.FullCY Notation.YB Notation.PcY Notation.passcY
  Notation.BBY Notation.UC Notation.WC

variable {c : Y.CellSortCode} (L : Y.CellLiftData c)

/-- **The cut crossing of a code through a tree of letters, after the projection of the code, is the passage of its
lift word read in the word of the code** (Lemma 15.17). -/
theorem sortCut_lift (x : WireTree) :
    (Y.sortProj c ▷ (RY).evalTree x) ≫ Y.sortCut c x = (Y.sortProj c ▷ (RY).evalTree x) ≫ L.U x :=
  cut_eq_of_bridge (Y.sortProj c) (Y.sortCut c x) (L.U x) L.proj_idem (L.bridge x) (L.carried x)

/-- **The host cable of a code through the realization word of the vacuum lift `x`, after the projection of the
code, is the passage of its lift word after the projection** (Lemma 15.17; `G A = H A` at the pair of the cell). -/
theorem sortG1_lift (x : Bool) :
    (Y.sortProj c ▷ (RY).evalTree (WireTree.ofList ((AlphY).rword (cellLiftLetter Y x)))).hom ≫ Y.sortG1 c x =
      ((Y.sortProj c ▷ (RY).evalTree (WireTree.ofList ((AlphY).rword (cellLiftLetter Y x)))) ≫
        L.U (WireTree.ofList ((AlphY).rword (cellLiftLetter Y x)))).hom :=
  (congrArg ((Y.sortProj c ▷ (RY).evalTree (WireTree.ofList ((AlphY).rword (cellLiftLetter Y x)))).hom ≫ ·)
    (Y.sortCutCab_conjW c (WireTree.ofList ((AlphY).rword (cellLiftLetter Y x))))).symm.trans
    (congrArg (fun f => f.hom) (sortCut_lift Y L (WireTree.ofList ((AlphY).rword (cellLiftLetter Y x)))))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
