module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinWordU
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The two sides of `cellPinCopy_sorted` as named matrices (Section 15)

See Section 15.

* `cellPinX`: the copy word of `Sw'` at `c` beside the carried `V`;
* `pinCopyA`: the transported projection of the copy word of `Sw''` at `c` beside `V`, on the coordinates of the copy
  word of `Sw` beside `V`;
* `pinCopyOld`: the old cable through the copy word of `Sw'` at `c` beside `V`, on the coordinates `κ`;
* `pinCopy_sorted`: **`cellPinCopy_sorted` in these names**: the copy at `(cB, cD)` of the single-lift cable is
  `(A ⊗ 1) O' (1 ⊗ A)`.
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


section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw Sw' Sw'' : N.τ → Detectors.Alpha.AWords (LObjY))

open scoped Notation.TAY_2 Notation.V0

/-- **The copy word of `Sw'` at `c` beside the carried `V`** (the right factor of the word `cellPinU`). -/
abbrev cellPinX (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) (V : Detectors.Alpha.AWords (LObjY)) :
    Detectors.Alpha.AWords (FObjY) :=
  copyCellWord Y Sw' (newPairs Y N c) ⊗ V0

/-- **The transported projection of the copy word of `Sw''` at `c` beside `V`**, on the coordinates of the copy word
of `Sw` beside `V`. -/
def pinCopyA (V : Detectors.Alpha.AWords (LObjY))
    (h'' : ∀ t, Sw'' t = Sw t ∨ Sw'' t = wireListWord Y ((AlphY).rword (Sw t)))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    Matrix (Fin Y.O.k × ((TAY) × Wv V)) (Fin Y.O.k × ((TAY) × Wv V)) ℂ :=
  (copyTransportE Y ((FAlphY).projAt (copyCellWord Y Sw (newPairs Y N c) ⊗ V0)
      (copyCellWord Y Sw'' (newPairs Y N c) ⊗ V0)
      (congrArg₂ (· ++ ·) (copyCellWord_rword_choice Y Sw Sw'' h'' (newPairs Y N c))
        (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))).submatrix
    (Prod.map id (cellPinEquiv Y N Sw c V).symm) (Prod.map id (cellPinEquiv Y N Sw c V).symm)

/-- **The old cable through the copy word of `Sw'` at `c` beside `V`, on the coordinates `κ`.** -/
def strandPinCopyOld (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (V : Detectors.Alpha.AWords (LObjY)) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c))) :
    Matrix ((Fin Y.O.k × ((TAY) × Wv V)) × Wv A) (Wv A × (Fin Y.O.k × ((TAY) × Wv V))) ℂ :=
  (strandCopyOld Y Z p (copyCellWord Y Sw' (newPairs Y N c) ⊗ V0)).submatrix
    (Prod.map (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) (eZ).symm)
    (Prod.map (eZ).symm (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm))

/-- **The old cable through the copy word of `Sw'` at `c` beside `V`, on the coordinates `κ`.** -/
def pinCopyOld (x : Bool) (V : Detectors.Alpha.AWords (LObjY)) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c))) :
    Matrix ((Fin Y.O.k × ((TAY) × Wv V)) × Xc x) (Xc x × (Fin Y.O.k × ((TAY) × Wv V))) ℂ :=
  (copyOld Y x (copyCellWord Y Sw' (newPairs Y N c) ⊗ V0)).submatrix
    (Prod.map (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) (liftBaseEquiv Y x).symm)
    (Prod.map (liftBaseEquiv Y x).symm (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm))

/-- **`strandPinCopy_sorted_meet` in the names `pinCopyA`, `strandPinCopyOld`.** -/
theorem strandPinCopy_sorted (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (V : Detectors.Alpha.AWords (LObjY)) (Pb : (Σ t, Cd.X (Sum.inr t)) → Prop)
    [DecidablePred Pb] (cB : {a // Pb a} → PositionPair S.outer Y.O)
    (hch : ∀ t, (Sw' t = Sw t ∧ Sw'' t = wireListWord Y ((AlphY).rword (Sw t))) ∨
      (Sw' t = wireListWord Y ((AlphY).rword (Sw t)) ∧ Sw'' t = Sw t))
    (hw : ∀ a, ¬ Pb a → ∃ l, Sw' a.1 = wireListWord Y l)
    (hGV : strandGV Y A V (g V) =
      (((FCTY) (p (cellWordAtPair Y.M Y.O (cellPair₀ Y) V))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y _ Z).symm)
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y Z _).symm)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) V).symm.prodCongr
          (eZ).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((eZ).symm.prodCongr
          (copyBaseEquiv Y (cellPair₀ Y) V).symm)))
    (htens : CopyPassesTensor Y (Z := Z) (p))
    (hrange : ∀ (w w' : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w'),
      (FAlphY).RangeIn w w' h → p w = (Z ◁ rwordCmp Y w w' h) ≫
        p w' ≫ (rwordCmp Y w' w h.symm ▷ Z))
    (hV : (FCTY) FId[V0] = 1) (hVu : (FAlphY).rproj (V0) = 𝟙 _)
    (cD : {a // ¬ Pb a} → PositionPair S.outer Y.O) :
    strandPinCopyW Y N Sw A g Z eZ p V (sortedJoin S.outer Y.O Pb cB cD) =
      (pinCopyA Y N Sw Sw'' V (fun t => (hch t).elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
          (sortedJoin S.outer Y.O Pb cB cD) ⊗ₖ (1 : Matrix (Wv A) (Wv A) ℂ)) *
        strandPinCopyOld Y N Sw Sw' A g Z eZ p V (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)
          (copyCellWord_rword_choice Y Sw Sw' (fun t => (hch t).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
            (newPairs Y N (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y))) *
        ((1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ pinCopyA Y N Sw Sw'' V
          (fun t => (hch t).elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)) (sortedJoin S.outer Y.O Pb cB cD)) := by
  kernel_exact
    strandPinCopy_sorted_meet Y N Sw Sw' Sw'' A g Z eZ p V Pb cB hch hw hGV htens hrange hV hVu cD

/-- **`cellPinCopy_sorted` in the names `pinCopyA`, `pinCopyOld`.** -/
theorem pinCopy_sorted (x : Bool) (V : Detectors.Alpha.AWords (LObjY)) (Pb : (Σ t, Cd.X (Sum.inr t)) → Prop)
    [DecidablePred Pb] (cB : {a // Pb a} → PositionPair S.outer Y.O)
    (hch : ∀ t, (Sw' t = Sw t ∧ Sw'' t = wireListWord Y ((AlphY).rword (Sw t))) ∨
      (Sw' t = wireListWord Y ((AlphY).rword (Sw t)) ∧ Sw'' t = Sw t))
    (hw : ∀ a, ¬ Pb a → ∃ l, Sw' a.1 = wireListWord Y l)
    (hII : CarriedAt Y (cellPair₀ Y) ((StrandY x).pass V) (copyStrandPassF Y x (copyWordAt Y (cellPair₀ Y) V)))
    (hV : (FCTY) FId[V0] = 1) (hVu : (FAlphY).rproj (V0) = 𝟙 _)
    (cD : {a // ¬ Pb a} → PositionPair S.outer Y.O) :
    cellPinCopyW Y N Sw x V (sortedJoin S.outer Y.O Pb cB cD) =
      (pinCopyA Y N Sw Sw'' V (fun t => (hch t).elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
          (sortedJoin S.outer Y.O Pb cB cD) ⊗ₖ (1 : Matrix (Xc x) (Xc x) ℂ)) *
        pinCopyOld Y N Sw Sw' x V (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)
          (copyCellWord_rword_choice Y Sw Sw' (fun t => (hch t).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
            (newPairs Y N (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y))) *
        ((1 : Matrix (Xc x) (Xc x) ℂ) ⊗ₖ pinCopyA Y N Sw Sw'' V
          (fun t => (hch t).elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)) (sortedJoin S.outer Y.O Pb cB cD)) :=
  by kernel_exact strandPinCopy_sorted (A := cellLiftLetter Y x) (g := (StrandY x).pass) (Z := copyLiftLetter Y x) (eZ := liftBaseEquiv Y x) (p := copyStrandPassF Y x) (V := V) (Pb := Pb) (cB := cB) (hch := hch) (hw := hw) (hV := hV) (hVu := hVu) (cD := cD) (hGV := cellLiftGV_of_carried Y x V hII) (htens := vacStrand_copyPassesTensor Y x) (hrange := copyStrandPassF_rangeIn Y x) (N := N) (Sw := Sw) (Sw' := Sw') (Sw'' := Sw'') ..

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
