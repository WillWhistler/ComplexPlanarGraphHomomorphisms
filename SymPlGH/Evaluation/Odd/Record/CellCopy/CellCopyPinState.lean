module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOldNatural
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinCell
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.PinCutCaps
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The old cable passes the pins of the points read at position pairs (Lemma 15.16)

Section 15 (every full chain passes this unit literally, by the genuine mates and the
positions, which permit every cut `b`), Lemma 15.16 (the pins of the points of positive rank in
a word of `V` and `Vᵛ`), Lemma 15.17.

At the cell of a support pair (`RNatCell`), on the chain datum of all the shores at the cell (`famExt`):

* `copyPinWord cs`: the word `(W Wᵛ)^n` carried to the pair of the cell, for a list `cs` of `n` position pairs;
* `copyPinCuts cs`: the cuts `z^L_l z^R_r` of the position pairs `(l, r)` of `cs`;
* `copyPinState cs`: **the tensor product of the adjoint caps of `W Wᵛ` cut in the middle at the position pairs of
  `cs`**, a state of `copyPinWord cs`;
* `copyPinState_transparent`: the strand of each vacuum lift of the cell passes it literally;
* `copyOld_pinState`: **the old cable through `copyPinWord cs ⊗ X` passes the transported state beside `X`**,
  `copyOld (U ⊗ X) (1 ⊗ σ) = (σ ⊗ 1) copyOld X` with `σ = T (λ⁻¹ ≫ (copyPinState cs ▷ X))`, for every word `X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

/-- The cast of a literally passed state along an equality of words. -/
theorem _root_.SymPlGH.Evaluation.Odd.Detectors.TotalZeroLift.transparent_cast {C : Type*} [Category C]
    [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act} {s : D.ProbeSide}
    (X : Detectors.TotalZeroLift s) {T T' : List Bool} (h : T = T') {v : 𝟙_ C ⟶ D.wordObj T}
    (hv : (X.wordPassage T).Transparent v) :
    (X.wordPassage T').Transparent (v ≫ eqToHom (congrArg D.wordObj h)) := by
  subst h
  simpa using hv

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.PPY

/-- The cut of a position pair commutes with the probe of every shore. -/
theorem copyPinCut_commutes (a : Fin (Y.M.outerFamily.slotCount Y.O.sort true) ⊕
      Fin (Y.M.outerFamily.slotCount Y.O.sort false)) (l : Fin (FExtY).hL) (r : Fin (FExtY).hR) :
    UnitCommutes ((FExtY).zL l ≫ (FExtY).zR r) ((FSidesY) a).probe.obj :=
  ChainData.unitCommutes_pos (D := FExtY) (S := FSidesY) a l r

/-- **The cuts of a list of position pairs**: `z^L_l z^R_r` at each pair `(l, r)`. -/
def copyPinCuts (cs : List PPY) := cs.map fun c => (FExtY).zL c.1 ≫ (FExtY).zR c.2

/-- **The word `(W Wᵛ)^n` of a list of `n` position pairs**, carried to the pair of the cell. -/
abbrev copyPinWord (cs : List PPY) : Detectors.Alpha.AWords (FObjY) :=
  cellWordAtPair Y.M Y.O (cellPair₀ Y) (wireListWord Y (ChainData.pinWordList (copyPinCuts Y cs)))

/-- The realization word of the carried word `(W Wᵛ)^n` is the list of its letters. -/
theorem copyPinWord_rword (cs : List PPY) :
    (FAlphY).rword (copyPinWord Y cs) = ChainData.pinWordList (copyPinCuts Y cs) :=
  (copy_rword_atPair Y (cellPair₀ Y) _).trans (rword_wireListWord Y _)

/-- The carried word `(W Wᵛ)^n` is a word of the letters `W`, `Wᵛ`. -/
theorem copyPinWord_letters (cs : List PPY) :
    Detectors.Alpha.AllLetters (fun l => l.isLeft = true) (copyPinWord Y cs) := by
  refine allLetters_cellWordAtPair Y (cellPair₀ Y) ?_
  generalize ChainData.pinWordList (copyPinCuts Y cs) = l
  induction l with
  | nil => trivial
  | cons b l ih => exact ⟨rfl, ih⟩

/-- **The tensor product of the adjoint caps of `W Wᵛ` cut in the middle at the position pairs of `cs`**, a state of
the carried word `(W Wᵛ)^n`. -/
def copyPinState (cs : List PPY) : 𝟙_ (Detectors.Alpha.AWords (FObjY)) ⟶ copyPinWord Y cs :=
  Detectors.Alpha.realWireState (D := FExtY) (S := FSidesY) (side := id) (fun k => ((FUnitY) k).toReal)
    (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract) (FFixY) (copyPinWord Y cs)
    ((FExtY).pinCaps (copyPinCuts Y cs) ≫ eqToHom (congrArg (FExtY).wordObj (copyPinWord_rword Y cs).symm))

/-- **The strand of each vacuum lift of the cell passes the cut caps literally** (Section 15). -/
theorem copyPinState_transparent (x : Bool) (cs : List PPY) :
    (ρ_ (copyStrand Y x).obj).inv ≫ ((copyStrand Y x).obj ◁ copyPinState Y cs) ≫
        (copyStrand Y x).pass (copyPinWord Y cs) =
      (λ_ (copyStrand Y x).obj).inv ≫ (copyPinState Y cs ▷ (copyStrand Y x).obj) := by
  have hz : ∀ z ∈ copyPinCuts Y cs, UnitCommutes z ((FSidesY) (cellLiftSide Y.M Y.O (cellPair₀ Y) x)).probe.obj := by
    unfold copyPinCuts
    exact List.forall_mem_map.2 fun c _ => copyPinCut_commutes Y _ c.1 c.2
  have hv := ((FVacY) (cellLiftSide Y.M Y.O (cellPair₀ Y) x)).transparent_cast (copyPinWord_rword Y cs).symm
    (ChainData.pinCaps_lift_transparent
      (ChainData.FamilyLaws.laws (D := FExtY) (S := FSidesY) (cellLiftSide Y.M Y.O (cellPair₀ Y) x)).mate
      ((FVacY) (cellLiftSide Y.M Y.O (cellPair₀ Y) x)) (copyPinCuts Y cs) hz)
  exact Detectors.Alpha.liftStrand_realWireState_transparent (D := FExtY) (S := FSidesY) (side := id)
    (fun k => ((FUnitY) k).toReal) (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract)
    (FFixY) (FHutY) (FLawY) (cellLiftSide Y.M Y.O (cellPair₀ Y) x) (copyPinWord Y cs) (copyPinWord_letters Y cs) _ hv

end RNatCell

end SymPlGH.Evaluation.Odd.Record
