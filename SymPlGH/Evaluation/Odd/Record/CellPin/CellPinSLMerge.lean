module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftRule
public import SymPlGH.Evaluation.Odd.Record.BendCellLiftSummands
public import SymPlGH.Evaluation.Odd.Fine.LiftCableMerge
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The single-lift cable of the cell carries the merges to its copies (Section 15)

The proof of Lemma 15.17 (`A` presented by all the old slots, one old pair for every factor that is a
bundle, where Lemma 15.16 applies), Lemma 15.17 (`F_R(X_)` is the direct sum over the position pairs `c` of
the transported `X^c`, each with its passage), Lemma 15.16.

At the cell, for the vacuum lift `x` and a word `V` beside the cell word of the new points:

* `cellPinCopyW x V c`: **the copy at the position pairs `c` of the single-lift cable**: the left tensor rule through
  the passage of the old frame through the cell word of the passage of the lift through `V`, after the copy of the old
  cable at `c` (`cellOldCopy`) beside `V`;
* `cellPinSLW_merge`: **the single-lift cable carries the merge `m_c ⊗ 1` to its copy at `c`**, the passage of the cell
  word being natural for the merges (`cellWordPass_merge`) and the single-lift cable the sum of its merged copies;
* `CellPinCopyRule x l`: **the rule of the copies of the single-lift cable through the word of a list `l` of the
  letters `W`, `Wᵛ`**: each copy is natural for the summand at its position pairs of the compression of the lift of
  every full-power member of the member frame placement of the bend datum;
* `cellPinRule_of_copyRule`: at the new codes of the cell, **the rule of the copies gives the rule of the single-lift
  cable** (`CellPinRule`), through `bendCell_lift_rule_summands`.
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
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record


section General

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (Np : N.Placement) {Yp : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Yp.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Yp.palette.rightOrder}
  (xfer : FineToLocal D period Yp hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Rn_2 Notation.RLaws_2 Notation.Rb_2 Notation.lawsb_2 Notation.WFPB_2 Notation.cwe_cwd
  Notation.YB Notation.PcY Notation.LObjY Notation.CBaseY Notation.TAY_2 Notation.Xc Notation.Wv
  Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY Notation.FObjY
  Notation.FFixY Notation.FHutY Notation.FLawY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.StrandY_2

variable (Sw : N.τ → Detectors.Alpha.AWords (LObjY)) {I : N.τ → Type} [∀ t, Fintype (I t)]
  [∀ t, DecidableEq (I t)] (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **The copy at the position pairs `c` of the single-lift cable of a strand through the cell word of the
new points and a word `V`** (Lemma 15.17): the passage of the lift through `V` through the passage of the old frame
through the cell word, after the copy at `c` of the old cable beside `V`. -/
def strandPinCopyW (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (V : Detectors.Alpha.AWords (LObjY))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    Matrix ((Fin Y.O.k × ((TAY) × Wv V)) × Wv A) (Wv A × (Fin Y.O.k × ((TAY) × Wv V))) ℂ :=
  liftWordCable (S.outer.compPass
    (Fine.wordCar (PcY) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) Y.O.sort Y.O.res.ι)
    (strandGV Y A V (g V)) (strandOldCopy Y N Sw A Z eZ p c)

/-- **The copy at the position pairs `c` of the single-lift cable of the vacuum lift `x` through the cell word of the
new points and a word `V`** (Lemma 15.17): the passage of the lift through `V` through the passage of the old frame
through the cell word, after the copy at `c` of the old cable beside `V`. -/
def cellPinCopyW (x : Bool) (V : Detectors.Alpha.AWords (LObjY))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    Matrix ((Fin Y.O.k × ((TAY) × Wv V)) × Xc x) (Xc x × (Fin Y.O.k × ((TAY) × Wv V))) ℂ :=
  liftWordCable (S.outer.compPass
    (Fine.wordCar (PcY) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) Y.O.sort Y.O.res.ι)
    (cellLiftGV Y x V) (cellOldCopy Y N Sw x c)

/-- **The single-lift cable carries each merge to its copy** (Lemma 15.17): `Old′ (1 ⊗ (m_c ⊗ 1)) = ((m_c ⊗ 1) ⊗ 1)
Old_c`, `Old′` the single-lift cable through the cell word and `V`, `Old_c` its copy at `c`. -/
theorem strandPinSLW_merge (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (V : Detectors.Alpha.AWords (LObjY))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    strandCableW Y N.G N.mixed Cd Sw (A) V (g V) (strandOldSL Y N Sw (A) (Z) (eZ) (p)) * ((1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t))
        (Cd).newEnum c ⊗ₖ (1 : Matrix ((TAY) × Wv V) ((TAY) × Wv V) ℂ))) =
      ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ (1 : Matrix ((TAY) × Wv V) ((TAY) × Wv V) ℂ))
          ⊗ₖ
        (1 : Matrix (Wv A) (Wv A) ℂ)) * strandPinCopyW Y N Sw A g Z eZ p V c :=
  liftWordCable_merge (cell_merge_family_of Y _ _)
    (fun c => FrameChain.cellWordPass_merge S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) c)
    (FrameChain.cellWordPass_iso S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)))
    (compPass_old_unitary S.outer Y.O _).2 (strandGV Y A V (g V)) (fun c => strandOldCopy Y N Sw A Z eZ p c) c

/-- **The single-lift cable carries each merge to its copy** (Lemma 15.17): `Old′ (1 ⊗ (m_c ⊗ 1)) = ((m_c ⊗ 1) ⊗ 1)
Old_c`, `Old′` the single-lift cable through the cell word and `V`, `Old_c` its copy at `c`. -/
theorem cellPinSLW_merge (x : Bool) (V : Detectors.Alpha.AWords (LObjY))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    cellPinSLW Y N Sw x V * ((1 : Matrix (Xc x) (Xc x) ℂ) ⊗ₖ (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t))
        (Cd).newEnum c ⊗ₖ (1 : Matrix ((TAY) × Wv V) ((TAY) × Wv V) ℂ))) =
      ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ (1 : Matrix ((TAY) × Wv V) ((TAY) × Wv V) ℂ))
          ⊗ₖ
        (1 : Matrix (Xc x) (Xc x) ℂ)) * cellPinCopyW Y N Sw x V c :=
  by kernel_exact strandPinSLW_merge (A := cellLiftLetter Y x) (g := (StrandY x).pass) (Z := copyLiftLetter Y x) (eZ := liftBaseEquiv Y x) (p := copyStrandPassF Y x) (V := V) (c := c) (N := N) (Sw := Sw) ..

end General

section Bend

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (sc : RNatSort → CellSortCode Y) (hper : 2 < period)
  (L : CrossLaws (cellCodes Y fun t => (sc t).leftCode hper))
  {Cd : (openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (Np : (openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L).Placement)
  {Yp : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Yp.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Yp.palette.rightOrder}
  (xfer : FineToLocal D period Yp hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L).charged)
    (openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L).points R')
      ((openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L).readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.NY_2 Notation.Eb Notation.Rn_RLaws Notation.Rb_4 Notation.lawsb_5 Notation.WFPB_2
  Notation.cwe_cwd_2 Notation.YB Notation.PcY Notation.LObjY Notation.CBaseY


end Bend

end RNatCell

end SymPlGH.Evaluation.Odd.Record
