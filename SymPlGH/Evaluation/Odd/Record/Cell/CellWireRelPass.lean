module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRelPassY
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterLeft
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlacement
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The relative units pass the letters of the cell by the half-passages of the codes (Section 15)

Lemma 15.17 (the half-passages of the bundles through `V` and `Vᵛ`; the relative
unit of a bundle, with the passage equation on the common slot), Section 15 (the physical legs are words on `W_1`
and `W_{N−1}`), Lemma 13.19.

The pair of points passes a letter `W` or `Wᵛ` of the cell as it passes the charged carrier `W_1` or `W_{N−1}` of the
letter (`slotPairPass_wireLetter`). So the hypothesis of `relPassY_cell` at the letters holds once the passage of every
new code through the carrier of a letter is a matrix natural for the relative unit and the passage of the pair through
the charged carrier (`hletter_of_letterPass`); for a code of the cell on its range this matrix is the compressed
half-passage through the letter, natural by `CellWordCode.passW_relR`. The relation `RelPassY` of the adjoined frame
follows for every list of letters (`relPassY_cell_of_letterPass`).

A new code passes a letter by its half-passage through the left carrier of the kept grade of the letter
(`cellWireCarrier_pass_passW`), so `RelPassY` follows from the naturality of these half-passages
(`relPassY_cell_of_passW`). For a code of the cell given at the left letters (`cellLeftOpenedCode`) that half-passage
is the compressed half-passage through the letter, natural for the relative unit on the range
(`cellLeftOpenedCode_passW_relR`); for the new codes of the cell this gives `RelPassY` (`relPassY_cellCodes`).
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
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.PcY

/-- **The pair of points passes a letter `W`, `Wᵛ` of the cell as it passes the charged carrier of the letter**
(Section 15): `W_1` for `W` and `W_{N−1}` for `Wᵛ`. -/
theorem slotPairPass_wireLetter (b : Bool) :
    slotPairPass ((PcY) (Sum.inl (wireLetter b))) =
      pairPassage (chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b))) :=
  congrArg pairPassage (wireLetter_car Y b)

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (rel : ∀ t, Matrix (N.G.code t).H (S.outer.X false × S.outer.X true) ℂ)

/-- **The relative units pass the letters of the cell** (Lemma 15.17): if the passage of every new code through
the carrier of a letter is a matrix natural for the relative unit and the passage of the pair of points through the
charged carrier of the letter, the relative unit passes the letter as the pair passes it. -/
theorem hletter_of_letterPass
    (T : ∀ (_ : Bool) (t : N.τ), Matrix (Fin q × (N.G.code t).H) ((N.G.code t).H × Fin q) ℂ)
    (hT : ∀ b t, (X.cellWireCarrier R' E b).pass (Sum.inr t) = T b t)
    (hnat : ∀ b t, MatrixPassNatural (pairPassage (chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b))))
      (T b t) (rel t)) (b : Bool) (t : N.τ) :
    MatrixPassNatural (slotPairPass ((PcY) (Sum.inl (wireLetter b))))
      ((X.cellWireCarrier R' E b).pass (Sum.inr t)) (rel t) :=
  passNatural_of_eq_target (passNatural_of_eq_source (hnat b t) (slotPairPass_wireLetter Y b).symm) (hT b t).symm

/-- **The relative units pass the extra word of the cell as the pairs of points pass its base word** (Lemma 15.17,
`RelPassY` of the adjoined frame), from the passages of the new codes through the carriers of the letters. -/
theorem relPassY_cell_of_letterPass
    (T : ∀ (_ : Bool) (t : N.τ), Matrix (Fin q × (N.G.code t).H) ((N.G.code t).H × Fin q) ℂ)
    (hT : ∀ b t, (X.cellWireCarrier R' E b).pass (Sum.inr t) = T b t)
    (hnat : ∀ b t, MatrixPassNatural (pairPassage (chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b))))
      (T b t) (rel t)) (l : List Bool) :
    FrameChain.RelPassY S.outer N.G N.mixed (PcY) rel (wireBase Y l)
      ((X.adjoinWireWordCarrier R' E false (l.map (X.cellWireLetter R' E))).ofEquiv (wireEquiv Y N R' X E l).symm) :=
  relPassY_cell Y N R' X E rel (hletter_of_letterPass Y N R' X E rel T hT hnat) l

/-- **A new code passes a letter of the cell by its half-passage through the left carrier of the kept grade of the
letter** (Lemma 15.17): `W_1` for `W` and `W_(N−1)` for `Wᵛ`. -/
theorem cellWireCarrier_pass_passW (b : Bool) (t : N.τ) :
    (X.cellWireCarrier R' E b).pass (Sum.inr t) =
      (N.passW (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period))).pass t := by
  refine (ResolvedChargedData.cellWireCarrier_pass_eq (V := N.V') (W := N.W') R' X E b (Sum.inr t)).trans ?_
  rw [← keptGrade_wire_val (period := period) b]
  exact N.W'_pass_inr _ t

/-- **The relative units pass the extra word of the cell as the pairs of points pass its base word** (Lemma 15.17,
`RelPassY` of the adjoined frame), from the half-passages of the new codes through the left carriers of the kept
grades of the letters. -/
theorem relPassY_cell_of_passW
    (hnat : ∀ b t, MatrixPassNatural (pairPassage (chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b))))
      ((N.passW (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period))).pass t) (rel t))
    (l : List Bool) :
    FrameChain.RelPassY S.outer N.G N.mixed (PcY) rel (wireBase Y l)
      ((X.adjoinWireWordCarrier R' E false (l.map (X.cellWireLetter R' E))).ofEquiv (wireEquiv Y N R' X E l).symm) :=
  relPassY_cell_of_letterPass Y N R' X E rel _ (cellWireCarrier_pass_passW N R' X E) hnat l

end RNatCell

namespace RNatCell

open SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.PcY Notation.LObjY Notation.AlphY

/-- **The relative unit of a code of the cell is natural for its half-passage through the left carrier of the kept
grade of a letter** (Lemma 15.17), for the code on its range as a new code given at the left letters. -/
theorem cellLeftOpenedCode_passW_relR {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
    {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)
    (hper : 2 < period) (Hd : CellLetterData Y K Pw) (b : Bool) :
    MatrixPassNatural (pairPassage (chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b))))
      (((cellLeftOpenedCode Y K Pw hper Hd).toOpenedCode Y.M Y.conj Y.keep Y.xfer).passW
        (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period))) K.relR := by
  show MatrixPassNatural _ (passWc Y K Pw _) K.relR
  rw [passWc_wire Y K Pw hper b]
  exact K.passW_relR Pw b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
