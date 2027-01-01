module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyMeetCoords
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyWordMeet
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedMerges
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The copies of the single-lift cable at the pairs `(cB, cD)` through one old cable (Section 15)

See Section 15.

* `freeWordMap_congr_allLetters`, `cellCopyWord_congr`, `cellWordAtPair_wire`: carried words agree when the maps agree
  on their letters; the carried words of the letters `W`, `Wᵛ` do not depend on the pair;
* `copyCellWord_sorted_eq`: **the copy word of a family whose words outside `P` are words of the wires does not depend
  on the pairs `cD` outside `P`**;
* `copyCellWord_rword_choice`: the realization words of the copy words of a family and of a family replacing some
  words by the words of the wires of their realization words agree;
* `cellPinCopy_sorted`: **at the pairs `(cB, cD)`, the copy of the single-lift cable is one old cable, through the
  copy word of `Sw'` at `cB` beside `V`, compressed by the transported projection of the copy word of `Sw''` at
  `(cB, cD)`** (`copyCellWord_meet`, `cellPinCopy_meet`, `cellPinEquiv_heq`).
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

/-- The inverse casts of one element are heterogeneously equal. -/
theorem heq_cast_symm_cast_symm {A A' B : Type} (p : A = B) (p' : A' = B) (z : B) :
    HEq ((Equiv.cast p).symm z) ((Equiv.cast p').symm z) :=
  (cast_heq _ _).trans (cast_heq _ _).symm

/-- **Carried words agree when the maps agree on their letters.** -/
theorem freeWordMap_congr_allLetters {L L' : Type} {p : L → Prop} (f g : L → L') (hfg : ∀ l, p l → f l = g l) :
    ∀ U : FreeMonoidalCategory L, Detectors.Alpha.AllLetters p U →
      Detectors.Alpha.freeWordMap f U = Detectors.Alpha.freeWordMap g U
  | .of l, h => congrArg FreeMonoidalCategory.of (hfg l h)
  | .unit, _ => rfl
  | .tensor U V, h => congrArg₂ FreeMonoidalCategory.tensor (freeWordMap_congr_allLetters f g hfg U h.1)
      (freeWordMap_congr_allLetters f g hfg V h.2)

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

/-- **The words carried along a list of factors agree when the carried factors agree.** -/
theorem cellCopyWord_congr : ∀ l l' : List (FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)) × PPY),
    l.map (fun p => cellWordAtPair Y.M Y.O p.2 p.1) = l'.map (fun p => cellWordAtPair Y.M Y.O p.2 p.1) →
      cellCopyWord Y.M Y.O l = cellCopyWord Y.M Y.O l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: l, p' :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact congrArg₂ (· ⊗ ·) h.1 (cellCopyWord_congr l l' h.2)

/-- **The carried words of the letters `W`, `Wᵛ` do not depend on the pair.** -/
theorem cellWordAtPair_wire (c c' : PPY) (l : List Bool) :
    cellWordAtPair Y.M Y.O c (wireListWord Y l) = cellWordAtPair Y.M Y.O c' (wireListWord Y l) :=
  freeWordMap_congr_allLetters _ _ (fun l h => by
    cases l with
    | inl b => rfl
    | inr _ => cases h) _ (wireListWord_wire Y l)

/-- The realization words of the copy words of a family and of a family replacing some words by the words of the
wires of their realization words agree. -/
theorem copyCellWord_rword_choice {τ : Type} (Sw Sw' : τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))
    (hch : ∀ t, Sw' t = Sw t ∨ Sw' t = wireListWord Y ((AlphY).rword (Sw t))) (ps : List (τ × PPY)) :
    (FAlphY).rword (copyCellWord Y Sw ps) = (FAlphY).rword (copyCellWord Y Sw' ps) := by
  have hFG : ∀ a : τ × PPY, (FAlphY).rword (cellWordAtPair Y.M Y.O a.2 (Sw a.1)) =
      (FAlphY).rword (cellWordAtPair Y.M Y.O a.2 (Sw' a.1)) := fun a =>
    (hch a.1).elim
      (fun e => congrArg (fun w => (FAlphY).rword (cellWordAtPair Y.M Y.O a.2 w)) e.symm)
      (fun e => (copyWire_rword Y a.2 (Sw a.1)).trans
        (congrArg (fun w => (FAlphY).rword (cellWordAtPair Y.M Y.O a.2 w)) e.symm))
  have hW : ∀ (a : τ × PPY) (l : List (τ × PPY)), copyCellWord Y Sw (a :: l) =
      cellWordAtPair Y.M Y.O a.2 (Sw a.1) ⊗ copyCellWord Y Sw l := fun _ _ => rfl
  have hW' : ∀ (a : τ × PPY) (l : List (τ × PPY)), copyCellWord Y Sw' (a :: l) =
      cellWordAtPair Y.M Y.O a.2 (Sw' a.1) ⊗ copyCellWord Y Sw' l := fun _ _ => rfl
  have h0 : copyCellWord Y Sw [] = 𝟙_ _ := rfl
  have h0' : copyCellWord Y Sw' [] = 𝟙_ _ := rfl
  exact (FAlphY).rword_list (fun a : τ × PPY => cellWordAtPair Y.M Y.O a.2 (Sw a.1))
    (fun a : τ × PPY => cellWordAtPair Y.M Y.O a.2 (Sw' a.1)) (copyCellWord Y Sw) (copyCellWord Y Sw') h0 h0' hW hW'
    hFG ps

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw Sw' Sw'' : N.τ → Detectors.Alpha.AWords (LObjY))

open scoped Notation.TAY_2 Notation.V0

/-- **The copy word of a family whose words outside `P` are words of the wires does not depend on the pairs outside
`P`.** -/
theorem copyCellWord_sorted_eq (Pb : (Σ t, Cd.X (Sum.inr t)) → Prop) [DecidablePred Pb]
    (cB : {a // Pb a} → PositionPair S.outer Y.O) (hw : ∀ a, ¬ Pb a → ∃ l, Sw' a.1 = wireListWord Y l)
    (cD cD' : {a // ¬ Pb a} → PositionPair S.outer Y.O) :
    copyCellWord Y Sw' (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)) =
      copyCellWord Y Sw' (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD')) := by
  apply cellCopyWord_congr
  simp only [copyFactors, newPairs, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp]
  by_cases h : Pb (FrameChain.newPoint S.outer N.G N.mixed Cd i)
  · simp only [sortedJoin, h, dite_true]
  · obtain ⟨l, e⟩ := hw _ h
    rw [e]
    exact cellWordAtPair_wire Y _ _ l

/-- **At the pairs `(cB, cD)`, the copy of the single-lift cable is one old cable compressed by a transported
projection** (Section 15): when each code either keeps its word in `Sw'` and has the word of the wires of its
realization word in `Sw''`, or the other way round, with the words of `Sw'` outside `P` words of the wires, the copy
at `(cB, cD)` is the old cable through the copy word of `Sw'` at `(cB, c₀)` beside the carried `V`, read on fixed
coordinates `κ`, compressed by the transported projection of the copy word of `Sw''` at `(cB, cD)` beside `V`. -/
theorem strandPinCopy_sorted_meet (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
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
    liftWordCable (S.outer.compPass (Fine.wordCar (PcY) (FrameChain.newCellWord S.outer N.G N.mixed Cd
        (fun t => (CBaseY) (Sw t)))) Y.O.sort Y.O.res.ι) (strandGV Y A V (g V))
        (strandOldCopy Y N Sw A Z eZ p (sortedJoin S.outer Y.O Pb cB cD)) =
      (((copyTransportE Y ((FAlphY).projAt
          (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)) ⊗ V0)
          (copyCellWord Y Sw'' (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)) ⊗ V0)
          (congrArg₂ (· ++ ·) (copyCellWord_rword_choice Y Sw Sw'' (fun t => (hch t).elim (fun h => Or.inr h.2)
            (fun h => Or.inl h.2)) (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)))
            (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))).submatrix
          (Prod.map id (cellPinEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD) V).symm)
          (Prod.map id (cellPinEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD) V).symm)) ⊗ₖ
          (1 : Matrix (Wv A) (Wv A) ℂ)) *
        (strandCopyOld Y Z p (copyCellWord Y Sw' (newPairs Y N (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)) ⊗
            V0)).submatrix
          (Prod.map (Prod.map id ((Equiv.cast (congrArg (GW) (congrArg₂ (· ++ ·)
            (copyCellWord_rword_choice Y Sw Sw' (fun t => (hch t).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
              (newPairs Y N (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)))
            (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))).symm.trans
              (cellPinEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y) V)).symm)
            (eZ).symm)
          (Prod.map (eZ).symm (Prod.map id ((Equiv.cast (congrArg (GW) (congrArg₂ (· ++ ·)
            (copyCellWord_rword_choice Y Sw Sw' (fun t => (hch t).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
              (newPairs Y N (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)))
            (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))).symm.trans
              (cellPinEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y) V)).symm)) *
        ((1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ ((copyTransportE Y ((FAlphY).projAt
          (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)) ⊗ V0)
          (copyCellWord Y Sw'' (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)) ⊗ V0)
          (congrArg₂ (· ++ ·) (copyCellWord_rword_choice Y Sw Sw'' (fun t => (hch t).elim (fun h => Or.inr h.2)
            (fun h => Or.inl h.2)) (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)))
            (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))).submatrix
          (Prod.map id (cellPinEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD) V).symm)
          (Prod.map id (cellPinEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD) V).symm))) := by
  have eW := copyCellWord_sorted_eq Y N Sw' Pb cB hw cD fun _ => cellPair₀ Y
  have hm := copyCellWord_meet Y Sw Sw' Sw'' hch (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD))
  exact ((FAlphY).rangeIn_congr eW hm.1).elim fun h₁ r => ((FAlphY).projMeet_congr eW hm.2).elim fun _ hm₂ =>
    hm₂.elim fun _ m => strandPinCopy_meet Y N Sw A g Z eZ p V (sortedJoin S.outer Y.O Pb cB cD) _ _ hGV htens hrange hV _ _
      ((FAlphY).rangeIn_tensor r ((FAlphY).rangeIn_refl (V0)))
      ((FAlphY).projMeet_tensor m ((FAlphY).projMeet_left (V0) (V0) rfl hVu))
      ((Equiv.cast (congrArg (GW) (congrArg₂ (· ++ ·)
        (copyCellWord_rword_choice Y Sw Sw' (fun t => (hch t).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
          (newPairs Y N (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)))
        (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))).symm.trans
          (cellPinEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y) V))
      (fun z => cellPinEquiv_heq Y N Sw (sortedJoin S.outer Y.O Pb cB cD)
        (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y) V
        ((Equiv.cast (congrArg (GW) (congrArg₂ (· ++ ·) h₁
          (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))).symm z)
        ((Equiv.cast (congrArg (GW) (congrArg₂ (· ++ ·)
          (copyCellWord_rword_choice Y Sw Sw' (fun t => (hch t).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
            (newPairs Y N (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)))
          (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))).symm z)
        (heq_cast_symm_cast_symm _ _ z))

/-- **At the pairs `(cB, cD)`, the copy of the single-lift cable is one old cable compressed by a transported
projection** (Section 15): when each code either keeps its word in `Sw'` and has the word of the wires of its
realization word in `Sw''`, or the other way round, with the words of `Sw'` outside `P` words of the wires, the copy
at `(cB, cD)` is the old cable through the copy word of `Sw'` at `(cB, c₀)` beside the carried `V`, read on fixed
coordinates `κ`, compressed by the transported projection of the copy word of `Sw''` at `(cB, cD)` beside `V`. -/
theorem cellPinCopy_sorted (x : Bool) (V : Detectors.Alpha.AWords (LObjY)) (Pb : (Σ t, Cd.X (Sum.inr t)) → Prop)
    [DecidablePred Pb] (cB : {a // Pb a} → PositionPair S.outer Y.O)
    (hch : ∀ t, (Sw' t = Sw t ∧ Sw'' t = wireListWord Y ((AlphY).rword (Sw t))) ∨
      (Sw' t = wireListWord Y ((AlphY).rword (Sw t)) ∧ Sw'' t = Sw t))
    (hw : ∀ a, ¬ Pb a → ∃ l, Sw' a.1 = wireListWord Y l)
    (hII : CarriedAt Y (cellPair₀ Y) ((StrandY x).pass V) (copyStrandPassF Y x (copyWordAt Y (cellPair₀ Y) V)))
    (hV : (FCTY) FId[V0] = 1) (hVu : (FAlphY).rproj (V0) = 𝟙 _)
    (cD : {a // ¬ Pb a} → PositionPair S.outer Y.O) :
    liftWordCable (S.outer.compPass (Fine.wordCar (PcY) (FrameChain.newCellWord S.outer N.G N.mixed Cd
        (fun t => (CBaseY) (Sw t)))) Y.O.sort Y.O.res.ι) (cellLiftGV Y x V)
        (cellOldCopy Y N Sw x (sortedJoin S.outer Y.O Pb cB cD)) =
      (((copyTransportE Y ((FAlphY).projAt
          (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)) ⊗ V0)
          (copyCellWord Y Sw'' (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)) ⊗ V0)
          (congrArg₂ (· ++ ·) (copyCellWord_rword_choice Y Sw Sw'' (fun t => (hch t).elim (fun h => Or.inr h.2)
            (fun h => Or.inl h.2)) (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)))
            (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))).submatrix
          (Prod.map id (cellPinEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD) V).symm)
          (Prod.map id (cellPinEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD) V).symm)) ⊗ₖ
          (1 : Matrix (Xc x) (Xc x) ℂ)) *
        (copyOld Y x (copyCellWord Y Sw' (newPairs Y N (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)) ⊗
            V0)).submatrix
          (Prod.map (Prod.map id ((Equiv.cast (congrArg (GW) (congrArg₂ (· ++ ·)
            (copyCellWord_rword_choice Y Sw Sw' (fun t => (hch t).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
              (newPairs Y N (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)))
            (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))).symm.trans
              (cellPinEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y) V)).symm)
            (liftBaseEquiv Y x).symm)
          (Prod.map (liftBaseEquiv Y x).symm (Prod.map id ((Equiv.cast (congrArg (GW) (congrArg₂ (· ++ ·)
            (copyCellWord_rword_choice Y Sw Sw' (fun t => (hch t).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
              (newPairs Y N (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y)))
            (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))).symm.trans
              (cellPinEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB fun _ => cellPair₀ Y) V)).symm)) *
        ((1 : Matrix (Xc x) (Xc x) ℂ) ⊗ₖ ((copyTransportE Y ((FAlphY).projAt
          (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)) ⊗ V0)
          (copyCellWord Y Sw'' (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)) ⊗ V0)
          (congrArg₂ (· ++ ·) (copyCellWord_rword_choice Y Sw Sw'' (fun t => (hch t).elim (fun h => Or.inr h.2)
            (fun h => Or.inl h.2)) (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)))
            (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))).submatrix
          (Prod.map id (cellPinEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD) V).symm)
          (Prod.map id (cellPinEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD) V).symm))) :=
  by kernel_exact strandPinCopy_sorted_meet (A := cellLiftLetter Y x) (g := (StrandY x).pass) (Z := copyLiftLetter Y x) (eZ := liftBaseEquiv Y x) (p := copyStrandPassF Y x) (V := V) (Pb := Pb) (cB := cB) (hch := hch) (hw := hw) (hV := hV) (hVu := hVu) (cD := cD) (hGV := cellLiftGV_of_carried Y x V hII) (htens := vacStrand_copyPassesTensor Y x) (hrange := copyStrandPassF_rangeIn Y x) (N := N) (Sw := Sw) (Sw' := Sw') (Sw'' := Sw'') ..

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
