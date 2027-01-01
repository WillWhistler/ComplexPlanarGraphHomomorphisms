module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOldHostPairMoves
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalHost
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCoherence
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadPinPass
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The host moves of the two old images on the record coordinates of the host word (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

The record coordinates of the word of a list of the letters of the cell, read letter by letter on the charged letters
(`ResolvedChargedData.cellWireListEquiv`), are the coordinates themselves (`RNatCell.cellWireListEquiv_heq`): the
coordinates of a wire letter of the datum with the wire are those of its charged letter. Hence the coordinates of the
base word of a word `U` read through the opened word of its charged letters (`cellKeptEquiv`) and through its record
word (`cellWordEquiv`) agree along the identifications of a record word `h` with the host word of four wire pairs and
with the record word of `U` (`RNatCell.cellKeptEquiv_cast_eq_cellWordEquiv`), and the product of the host moves of the
two old images, renumbered on `h`, is the block of the cell pin passage of `U` renumbered on `h`
(`RNatCell.hostPairMoves_cast_mul_eq_block`): `M_L(x', x) M_R(y', y) = B^U_((x, y), (x', y'))`, the moves of the factors
of the left reader law at the transported pin.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Even.Record
open scoped Kronecker

/-- Pairs of heterogeneously equal components are heterogeneously equal. -/
theorem heq_prod_mk_of {α α' β β' : Type} {a : α} {a' : α'} {b : β} {b' : β'} (h1 : HEq a a') (h2 : HEq b b') :
    HEq (a, b) (a', b') := by
  have e1 := type_eq_of_heq h1
  subst e1
  have e2 := type_eq_of_heq h2
  subst e2
  cases h1
  cases h2
  rfl

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped Notation.Rn Notation.Rb_3 Notation.LObjY Notation.AlphY Notation.HW8_CP8

/-- **The record coordinates of a list of the letters of the cell, read on the charged letters, are the coordinates
themselves.** -/
theorem cellWireListEquiv_heq (l : List Bool) :
    ∀ x : WordIdx (Rn).letterDim (l.map (X.cellWireLetter R' E)), HEq (X.cellWireListEquiv R' E l x) x := by
  induction l with
  | nil => intro x; exact HEq.rfl
  | cons b l ih =>
    intro x
    obtain ⟨y, x⟩ := x
    have h2 := ih x
    have hy : HEq (X.cellWireCoord R' E b y) y := by cases b <;> exact HEq.rfl
    exact heq_prod_mk_of hy h2

/-- **The coordinates of the base word of a word read through its charged letters and through its record word agree**
along the identifications of a record word with the host word of four wire pairs and with the record word of the
word. -/
theorem cellKeptEquiv_cast_eq_cellWordEquiv (U : Detectors.Alpha.AWords (LObjY))
    {hw : List (Fin (Rb).letters)} (hh : hw = cellWord Y (openedNewCodes Dt L) R' X E U) (hhw : hw = HW8)
    (hU : CP8 = wireKept period ((AlphY).rword U)) (i : WordIdx (Rb).letterDim hw) :
    cellKeptEquiv Y U (cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q)) hU)
        (cast (congrArg (WordIdx (Rb).letterDim) hhw) i)) =
      cellWordEquiv Y (openedNewCodes Dt L) R' X E U (cast (congrArg (WordIdx (Rb).letterDim) hh) i) := by
  refine Eq.trans ?_ (wireCoordEquiv_cellWireList Y Dt L R' X E ((AlphY).rword U) _)
  refine congrArg (wireCoordEquiv Y ((AlphY).rword U)) (eq_of_heq ?_)
  refine ((cast_heq _ _).trans (cast_heq _ _)).trans ?_
  exact ((cellWireListEquiv_heq Dt L R' X E ((AlphY).rword U) _).trans (cast_heq _ _)).symm

/-- **The product of the host moves of the two old images, renumbered on a record word of the host, is the block of
the cell pin passage renumbered on it** (Lemmas 15.17 and 13.19): `M_L(x', x) M_R(y', y) = B^U_((x, y), (x', y'))`. -/
theorem hostPairMoves_cast_mul_eq_block (U : Detectors.Alpha.AWords (LObjY))
    {hw : List (Fin (Rb).letters)} (hh : hw = cellWord Y (openedNewCodes Dt L) R' X E U) (hhw : hw = HW8)
    (hU : CP8 = wireKept period ((AlphY).rword U)) (x x' : S.outer.X false) (y y' : S.outer.X true) :
    (X.hostPairMoves R' E (Sum.inl false) x' x).submatrix (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw))
        (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw)) *
      (X.hostPairMoves R' E (Sum.inl true) y' y).submatrix (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw))
        (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw)) =
      (passageBlock (cellPairPassMat Y U) (x, y) (x', y')).submatrix
        ((Equiv.cast (congrArg (WordIdx (Rb).letterDim) hh)).trans (cellWordEquiv Y (openedNewCodes Dt L) R' X E U))
        ((Equiv.cast (congrArg (WordIdx (Rb).letterDim) hh)).trans
          (cellWordEquiv Y (openedNewCodes Dt L) R' X E U)) := by
  refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans ?_
  refine (congrArg (fun M => M.submatrix (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw))
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw)))
    (hostPairMoves_inl_mul_cellPairPassMat Y Dt L R' X E U hU x x' y y')).trans ?_
  ext i j
  refine Eq.trans ?_ (show star (passageBlock (cellPairPassMat Y U) (x, y) (x', y')
      (cellWordEquiv Y (openedNewCodes Dt L) R' X E U (cast (congrArg (WordIdx (Rb).letterDim) hh) j))
      (cellWordEquiv Y (openedNewCodes Dt L) R' X E U (cast (congrArg (WordIdx (Rb).letterDim) hh) i))) =
    passageBlock (cellPairPassMat Y U) (x, y) (x', y')
      (cellWordEquiv Y (openedNewCodes Dt L) R' X E U (cast (congrArg (WordIdx (Rb).letterDim) hh) i))
      (cellWordEquiv Y (openedNewCodes Dt L) R' X E U (cast (congrArg (WordIdx (Rb).letterDim) hh) j)) from
    ((cellPairPassMat_magic' Y U).hermitian (x, y) (x', y')).apply _ _)
  refine (Matrix.submatrix_apply _ _ _ _ _).trans ?_
  refine (Matrix.conjTranspose_apply _ _ _).trans ?_
  refine congrArg star ?_
  refine (Matrix.submatrix_apply _ _ _ _ _).trans ?_
  refine (Matrix.submatrix_apply _ _ _ _ _).trans ?_
  exact congrArg₂ (passageBlock (cellPairPassMat Y U) (x, y) (x', y'))
    (cellKeptEquiv_cast_eq_cellWordEquiv Y Dt L R' X E U hh hhw hU j)
    (cellKeptEquiv_cast_eq_cellWordEquiv Y Dt L R' X E U hh hhw hU i)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
