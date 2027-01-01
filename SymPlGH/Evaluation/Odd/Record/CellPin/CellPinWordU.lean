module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyMeetSorted
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinCell
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinVw
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The word of the pins of the D points beside the copy word and `V`, and its coordinates (Lemma 15.17)

Lemma 15.17 (after forgetting to K′, A is an actual supported object in a word of `F_(K′)(V)`
and its dual), Section 15 and Lemma 13.19.

* `pinList`, `pinRegroupEquiv`, `pin_regroup`: the list `(W Wᵛ)^p` of the letters of the wires; the coordinates of its
  word letter by letter, regrouped as the word `pinWord p = (V Vᵛ)^p`;
* `cellPinU`: **the word `U` of the rule**: the carried word of `(W Wᵛ)^p`, then the copy word of `Sw'` at `c`
  beside the carried `V`;
* `cellPinUEquiv`, `cellPinU_regroup`: its coordinates as `(pinWord p × TAY) × Wv V`, through the coordinates `κ` of
  the old cable of `cellPinCopy_sorted` on the copy word, a regrouping;
* `compPass_cellPinU`, `cellPinU_bank`: **the premises `hc` and `hbank` of the rule with the pin-summed comparison
  sub-codes** at `e := (cellPinUEquiv …).symm`.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.FId Notation.LObjY
  Notation.AlphY Notation.CTY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CBaseY Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.bw Notation.EActY Notation.VacY
  Notation.Xc Notation.Wv Notation.GW Notation.PPY_cellPin

/-- **The list `(W Wᵛ)^p` of the letters of the wires.** -/
def pinList : ℕ → List Bool
  | 0 => []
  | p + 1 => false :: true :: pinList p

/-- The coordinates of the word of `(W Wᵛ)^p` letter by letter as those of `(V Vᵛ)^p`. -/
def pinRegroupEquiv : ∀ p, Fine.wordTy (YB) (wireWord (pinList p)) ≃ Fine.wordTy (YB) (pinWord p)
  | 0 => Equiv.refl _
  | p + 1 => ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (pinRegroupEquiv p))).trans
      (Equiv.prodAssoc _ _ _).symm

/-- The coordinates `pinRegroupEquiv` are a regrouping. -/
theorem pin_regroup : ∀ p, WordRegroup (PcY) (wireWord (pinList p)) (pinWord p) (pinRegroupEquiv Y p)
  | 0 => WordRegroup.refl _
  | p + 1 => ((WordRegroup.refl _).prodCongr ((WordRegroup.refl _).prodCongr (pin_regroup p))).trans
      (WordRegroup.assoc _ _ _).symm

/-- The cast of coordinates along an equality of words, given by any equality of the coordinate types, is a
regrouping. -/
theorem regroup_cast' {u w : Word (ShoreCharged ⊕ Bool)} (h : u = w)
    (hT : Fine.wordTy (YB) u = Fine.wordTy (YB) w) : WordRegroup (PcY) u w (Equiv.cast hT) := by
  subst h
  exact WordRegroup.refl u

/-- The base word of the carried word of `(W Wᵛ)^p` is the word of `(W Wᵛ)^p` letter by letter. -/
theorem copyBase_pinList (p : ℕ) :
    (FBaseY) (cellWordAtPair Y.M Y.O (cellPair₀ Y) (wireListWord Y (pinList p))) = wireWord (pinList p) :=
  ((copyBase_atPair Y (cellPair₀ Y) (wireListWord Y (pinList p))).trans
    (congrArg (wireBase Y) (rword_wireListWord Y (pinList p)))).trans (wireBase_eq Y (pinList p))

/-- The coordinates of the carried word of `(W Wᵛ)^p` as those of `(V Vᵛ)^p`. -/
def pinCopyEquiv (p : ℕ) :
    FYw[cellWordAtPair Y.M Y.O (cellPair₀ Y) (wireListWord Y (pinList p))] ≃ Fine.wordTy (YB) (pinWord p) :=
  (Equiv.cast (congrArg (Fine.wordTy (YB)) (copyBase_pinList Y p))).trans (pinRegroupEquiv Y p)

/-- The coordinates `pinCopyEquiv` are a regrouping. -/
theorem pinCopy_regroup (p : ℕ) :
    WordRegroup (PcY) ((FBaseY) (cellWordAtPair Y.M Y.O (cellPair₀ Y) (wireListWord Y (pinList p))))
      (pinWord p) (pinCopyEquiv Y p) :=
  (WordRegroup.cast (copyBase_pinList Y p)).trans (pin_regroup Y p)

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw Sw' : N.τ → Detectors.Alpha.AWords (LObjY))

open scoped Notation.TAY_2 Notation.V0

/-- **The word `U` of the rule**: the carried word of `(W Wᵛ)^p`, then the copy word of `Sw'` at `c` beside the
carried `V`. -/
abbrev cellPinU (p : ℕ) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) (V : Detectors.Alpha.AWords (LObjY)) :
    Detectors.Alpha.AWords (FObjY) :=
  cellWordAtPair Y.M Y.O (cellPair₀ Y) (wireListWord Y (pinList p)) ⊗ (copyCellWord Y Sw' (newPairs Y N c) ⊗ V0)

/-- **The coordinates `κ` of the copy word of `Sw'` beside `V`**: the cast to the copy word of `Sw` along the equality
of the realization words, then `cellPinEquiv`. -/
def cellPinKappa (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) (V : Detectors.Alpha.AWords (LObjY))
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c))) :
    FYw[copyCellWord Y Sw' (newPairs Y N c) ⊗ V0] ≃ (TAY) × Wv V :=
  (Equiv.cast (congrArg (GW) (congrArg₂ (· ++ ·) hr (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))).symm.trans
    (cellPinEquiv Y N Sw c V)

/-- The base words of the copy words of `Sw'` and `Sw` beside `V` agree when their realization words do. -/
theorem copyBase_choice (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) (V : Detectors.Alpha.AWords (LObjY))
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c))) :
    (FBaseY) (copyCellWord Y Sw' (newPairs Y N c) ⊗ V0) = (FBaseY) (copyCellWord Y Sw (newPairs Y N c) ⊗ V0) :=
  congrArg (fun T => (FBWY) ((FExtY).wordObj T)) (congrArg₂ (· ++ ·) hr.symm rfl)

/-- The coordinates `κ` are a regrouping onto the cell word beside the base word of `V`. -/
theorem cellPinKappa_regroup (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (V : Detectors.Alpha.AWords (LObjY))
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c))) :
    WordRegroup (PcY) ((FBaseY) (copyCellWord Y Sw' (newPairs Y N c) ⊗ V0))
      (.tensor (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))) ((CBaseY) V))
      (cellPinKappa Y N Sw Sw' c V hr) :=
  (regroup_cast' Y (copyBase_choice Y N Sw Sw' c V hr) _).trans (cellPin_regroup Y N Sw c V)

/-- **The coordinates of `U` as `(pinWord p × TAY) × Wv V`.** -/
def cellPinUEquiv (p : ℕ) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) (V : Detectors.Alpha.AWords (LObjY))
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c))) :
    FYw[cellPinU Y N Sw' p c V] ≃ (Fine.wordTy (YB) (pinWord p) × TAY) × Wv V :=
  (copyAppendEquiv Y _ _).trans (((pinCopyEquiv Y p).prodCongr (cellPinKappa Y N Sw Sw' c V hr)).trans
    (Equiv.prodAssoc _ _ _).symm)

/-- The coordinates `cellPinUEquiv` are a regrouping. -/
theorem cellPinU_regroup (p : ℕ) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (V : Detectors.Alpha.AWords (LObjY))
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c))) :
    WordRegroup (PcY) ((FBaseY) (cellPinU Y N Sw' p c V))
      (.tensor (.tensor (pinWord p) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
        ((CBaseY) V)) (cellPinUEquiv Y N Sw Sw' p c V hr) :=
  (copyAppend_regroup Y _ _).trans (((pinCopy_regroup Y p).prodCongr (cellPinKappa_regroup Y N Sw Sw' c V hr)).trans
    (WordRegroup.assoc _ _ _).symm)

/-- **The premise `hc` of the rule at `U`**: the compressed passage through the base word of `U` is that through the
pin word and the cell word beside the base word of `V`, read through `cellPinUEquiv`. -/
theorem compPass_cellPinU (p : ℕ) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (V : Detectors.Alpha.AWords (LObjY))
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c))) :
    S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) (cellPinU Y N Sw' p c V))) Y.O.sort Y.O.res.ι =
      (S.outer.compPass ((Fine.wordCar (PcY) (Word.tensor (pinWord p) (FrameChain.newCellWord S.outer N.G N.mixed Cd
          (fun t => (CBaseY) (Sw t))))).tensor (Fine.wordCar (PcY) ((CBaseY) V))) Y.O.sort Y.O.res.ι).submatrix
        ((cellPinUEquiv Y N Sw Sw' p c V hr).symm.prodCongr (Equiv.refl (Fin Y.O.k))).symm
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellPinUEquiv Y N Sw Sw' p c V hr).symm).symm :=
  compPass_of_regroup Y (cellPinU_regroup Y N Sw Sw' p c V hr)

/-- **The premise `hbank` of the rule at `U`.** -/
theorem cellPinU_bank (p : ℕ) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (V : Detectors.Alpha.AWords (LObjY))
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c)))
    {n : ℕ} {sort : Fin (n + 2) → Bool} (B : FrameBank (sort := sort) (Y := YB) (PcY)) :
    ∀ M ∈ B.mem (.tensor (.tensor (pinWord p) (FrameChain.newCellWord S.outer N.G N.mixed Cd
        (fun t => (CBaseY) (Sw t)))) ((CBaseY) V)) (.tensor (.tensor (pinWord p) (FrameChain.newCellWord S.outer N.G
        N.mixed Cd (fun t => (CBaseY) (Sw t)))) ((CBaseY) V)),
      Matrix.reindex ((Equiv.refl (S.outer.Tup sort)).prodCongr (cellPinUEquiv Y N Sw Sw' p c V hr).symm)
          ((Equiv.refl (S.outer.Tup sort)).prodCongr (cellPinUEquiv Y N Sw Sw' p c V hr).symm) M ∈
        B.mem ((FBaseY) (cellPinU Y N Sw' p c V)) ((FBaseY) (cellPinU Y N Sw' p c V)) :=
  mem_reindex_of_regroup (cellPinU_regroup Y N Sw Sw' p c V hr).symm B

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
