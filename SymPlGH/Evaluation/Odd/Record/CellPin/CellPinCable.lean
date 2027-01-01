module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOldCable
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFrameFrob
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRelPassYOld
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pin cable of a vacuum lift through the new codes of the cell, and (C2) (Section 15)

The proof of Lemma 15.17 (A is the underlying algebra of the relative product over K' of the lifts of
the extra code factors, and its embedding respects the passage of X^c; the passage of X^c through this object uses its
passage through A and then through T), Lemma 15.17 (the codes opened at the pair of slots of the
cell; the direct sum over the position pairs c of the transported X^c, each with its passage).

The opened coordinates of a new code are its pins and its word; the code is read at its own pins. The K′-passage of a
vacuum lift through the words of the new codes therefore reads each word at the pins of its code:

* `FrameChain.listPass`, `FrameChain.listPass_natural`, `FrameChain.conj_passNatural`, `FrameChain.c2_algebra`: a
  strand passing back through a list of opened points, naturality letter by letter, a passage carried by an isometry,
  and the algebra of (C2);
* `RNatCell.cellPinRead`, `cellPinFramePass`, `cellPinOld`: the strand of the lift through a word read at the pair of
  slots of the cell, the lift passing the pins, and the pin cable;
* `RNatCell.pinEquiv`, `cellOpenedLift`: the pins as the points of a pair, and the opened word of a new code passing
  the lift;
* `RNatCell.cellPinPass`, `cellOldOfP`: **the regrouped pin cable**: the old regular frame, then the pairs and cell
  words of the new codes, each read at its pins, carried by the regrouping;
* `RNatCell.CellC2`: **(C2)**: through the presentation `i_R`, the pin cable is the passage of the regular frame
  through the record word of the lift, cut by the realization of the projection of the lift;
  `RNatCell.cellC2_of`: (C2) from the naturality of the isometries of the new codes, the regrouping being an isometry,
  and the initial projection of the pin cable on the range of the presentation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false


namespace SymPlGH.Evaluation.Odd.Codes.FrameChain

open Matrix SymPlGH.CopyPartition
open scoped Kronecker Matrix

/-- **A strand passing back through a list of opened points**, letter by letter, the last first. -/
def listPass {τ : Type} {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] {Y : Type} [Fintype Y]
    [DecidableEq Y] (Q : ∀ t, Matrix (Y × I t) (I t × Y) ℂ) : ∀ ts : List τ,
    Matrix (Y × wordOf I ts) (wordOf I ts × Y) ℂ
  | [] => unitPass
  | t :: ts => successiveCablePassage (Q t) (listPass Q ts)

/-- **A strand passing back through a list of opened points is natural for the isometries of the new codes** when
it is letter by letter. -/
theorem listPass_natural {τ : Type} [Fintype τ] [DecidableEq τ] {G : FrobCodeFamily τ} {I : τ → Type}
    [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] {Y : Type} [Fintype Y] [DecidableEq Y]
    (src : ∀ t, Matrix (Y × (G.code t).H) ((G.code t).H × Y) ℂ) (Q : ∀ t, Matrix (Y × I t) (I t × Y) ℂ)
    (embP : ∀ t, Matrix (I t) (G.code t).H ℂ) (hT : ∀ t, MatrixPassNatural (src t) (Q t) (embP t)) :
    ∀ ts : List τ, MatrixPassNatural (listSrc src ts) (listPass Q ts) (listEmb embP ts)
  | [] => by
    rw [matrixPassNatural_iff_block]
    rintro ⟨⟩ ⟨⟩
    rfl
  | t :: ts => (hT t).kronecker (listPass_natural src Q embP hT ts)

/-- **A passage carried by an isometry is natural for it**: `(1 ⊗ R) L (R ⊗ 1)ᴴ` after `R` is `R` after `L`. -/
theorem conj_passNatural {Y U V : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] (L : Matrix (Y × U) (U × Y) ℂ) (R : Matrix V U ℂ) (hR : Rᴴ * R = 1) :
    MatrixPassNatural L (((1 : Matrix Y Y ℂ) ⊗ₖ R) * L * (R ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) R := by
  unfold MatrixPassNatural
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hR,
    Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]


end SymPlGH.Evaluation.Odd.Codes.FrameChain

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.CRY Notation.TUPY

/-- **The passage of the strand of the vacuum lift `x` through a word, read at the pair of slots of the cell**
(the pin reading, Lemma 15.17): the reading at the last two slots of the passage `Xl ⊗ U ⟶ U ⊗ Xl` of the strand, in
the coordinates `(T₂ × Yw) × Xc ← T₂ × (Xc × Yw)`, `T₂` the tuples of the last two slots. -/
def cellPinRead (x : Bool) (U : Detectors.Alpha.AWords (LObjY)) :
    Matrix ((TUPY × Fine.wordTy (YB) ((CBaseY) U)) × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      (TUPY × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) × Fine.wordTy (YB) ((CBaseY) U))) ℂ :=
  ((CRY) ((StrandY x).pass U)).submatrix
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (cellAppendEquiv Y U (cellLiftLetter Y x)).symm))
    ((Equiv.refl _).prodCongr (cellAppendEquiv Y (cellLiftLetter Y x) U).symm)

/-- **The lift passing the pins**: the adjoint of the passage of the frame of the last two slots through the carrier
of the realization word of the lift. -/
def cellPinFramePass (x : Bool) :
    Matrix (TUPY × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) × TUPY) ℂ :=
  (S.outer.framePassage (cellLiftCar Y x) (Fine.lastTwo Y.O.sort))ᴴ

/-- **The pin cable of the vacuum lift `x` through a word**: the lift passing the pins, then the word read at the
pins. -/
def cellPinOld (x : Bool) (U : Detectors.Alpha.AWords (LObjY)) :
    Matrix ((TUPY × Fine.wordTy (YB) ((CBaseY) U)) × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) × (TUPY × Fine.wordTy (YB) ((CBaseY) U))) ℂ :=
  cellPinRead Y x U * (cellPinFramePass Y x ⊗ₖ
    (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm

/-- **The tuples of the last two slots of the cell as the points of a pair** (the last two slots carry the sorts
`false`, `true`). -/
def pinEquiv : TUPY ≃ S.outer.X false × S.outer.X true :=
  (piFinTwoEquiv fun i => S.outer.X (Fine.lastTwo Y.O.sort i)).trans
    ((Equiv.cast (congrArg S.outer.X ((Fine.lastTwo_zero Y.O.sort).trans Y.cellLast.1))).prodCongr
      (Equiv.cast (congrArg S.outer.X ((Fine.lastTwo_one Y.O.sort).trans Y.cellLast.2))))

variable {τ : Type} (Sw : τ → Detectors.Alpha.AWords (LObjY)) {I : τ → Type} [∀ t, Fintype (I t)]
  [∀ t, DecidableEq (I t)] (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))

/-- **The opened word of a new code passing the vacuum lift `x`** (Section 15): the adjoint of the pin
cable of the lift through the word of the code, on the opened coordinates `I t` (the pins and the base word). -/
def cellOpenedLift (x : Bool) (t : τ) :
    Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) × I t)
      (I t × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ :=
  (cellPinOld Y x (Sw t))ᴴ.submatrix
    ((Equiv.refl _).prodCongr ((eI t).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))))
    (((eI t).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _))

/-- **The regrouped pin cable of the vacuum lift `x` through a list of new codes** (Section 15): the old
regular frame passing the lift, then the regrouped pairs and cell words of the codes passing it, each code read at its
own pins (`cellOpenedLift`), carried by the regrouping `R` of the pairs in front of the cell words:
`successive (compPass) ((1 ⊗ R) (listPass) (Rᴴ ⊗ 1))`. -/
def cellPinPass (x : Bool) (ts : List τ) :
    Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) ×
        (Fin Y.O.k × ((Fin ts.length → S.outer.X false × S.outer.X true) ×
          Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))))
      ((Fin Y.O.k × ((Fin ts.length → S.outer.X false × S.outer.X true) ×
          Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ :=
  successiveCablePassage (S.outer.compPass (cellLiftCar Y x) Y.O.sort Y.O.res.ι)
    (((1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
        (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ) ⊗ₖ
        regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts) *
      FrameChain.listPass (cellOpenedLift Y Sw eI x) ts *
      (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
          (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ))ᴴ)

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Sw : N.τ → Detectors.Alpha.AWords (LObjY)) {I : N.τ → Type} [∀ t, Fintype (I t)]
  [∀ t, DecidableEq (I t)] (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **The regrouped pin cable of the vacuum lift `x` through the new points** (Section 15): the
adjoint of `cellPinPass` at the sorts of the new points, on the coordinates of the old regular frame
with one pair for each new point, beside the cell word of the new points (`presentRegroupEquiv`). -/
def cellOldOfP (x : Bool) :
    Matrix (((Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) ×
        ((Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
          Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))) ℂ :=
  ((cellPinPass Y Sw eI x (FrameChain.newSorts S.outer N.G N.mixed Cd)).submatrix
    ((Equiv.refl _).prodCongr
      (FrameChain.presentRegroupEquiv S.outer N.G N.mixed Cd Y.O (fun t => (CBaseY) (Sw t))).symm)
    ((FrameChain.presentRegroupEquiv S.outer N.G N.mixed Cd Y.O (fun t => (CBaseY) (Sw t))).symm.prodCongr
      (Equiv.refl _)))ᴴ

/-- **(C2) at the cell** (Lemma 15.17: its embedding respects the passage of X^c): the regrouped pin cable of the
vacuum lift `x` after the presentation `i_R` is the presentation after the passage of the regular frame through the
carrier of the record word of the lift, cut by the realization of the projection of the lift. -/
def CellC2 (x : Bool) : Prop :=
  cellOldOfP Y N Sw eI x * ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ) ⊗ₖ
      FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R') =
    (FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R' ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
        (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ)) *
      (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').realizeMat ((CTY) (𝟙 (cellLiftLetter Y x))) *
      (R'.carrierPass ((X.adjoinWireWordCarrier R' E false (cellWord Y N R' X E (cellLiftLetter Y x))).ofEquiv
        (cellWordEquiv Y N R' X E (cellLiftLetter Y x)).symm))ᴴ

/-- **The carrier of the record word of a word over the alphabet of the cell, read on its base word.** -/
abbrev strandRecordCar (A : Detectors.Alpha.AWords (LObjY)) : N.family.Carrier (Fine.wordTy (YB) ((CBaseY) A)) :=
  (X.adjoinWireWordCarrier R' E false (cellWord Y N R' X E A)).ofEquiv (cellWordEquiv Y N R' X E A).symm

/-- **The carrier of the record word of the lift, read on its base word.** -/
abbrev cellLiftRecordCar (x : Bool) : N.family.Carrier (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) :=
  strandRecordCar Y N R' X E (cellLiftLetter Y x)

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
