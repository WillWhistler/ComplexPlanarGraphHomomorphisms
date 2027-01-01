module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRelPassW
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightRelationsY
public import SymPlGH.Evaluation.Odd.Fine.OldOpeningReindex
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The relative units pass the extra word of the cell as the pairs of points (Lemmas 15.17 and 13.19)

Lemma 15.17 (the relative unit of a bundle, with the passage equation on the common slot;
the half-passages of the bundles through `V` and `Vᵛ`; the physical legs are words on `W_1`
and `W_{N−1}`), Lemma 13.19 (the passage through a word is the successive passage through its letters).

At the cell of a support pair, the extra word of a list `l` of the letters `W`, `Wᵛ` is the word of the datum with the
wire of its letters (`cellWireLetter`), on the coordinates of the base word `wireBase l` (`wireEquiv`). If the relative
unit of every new code is natural for its passage through the carriers of the two letters (`cellWireCarrier`) and the
passage of the pair of points, it is natural for its passage through the extra word and the passage of the pair through
the base word (`relPassY_cell`, the relation `RelPassY` of the adjoined frame), by successive passages through the
letters. For the codes of the cell on their ranges the hypothesis at the letters is `CellWordCode.passW_relR`, once
the passage of a new code through the carrier of a letter is its half-passage through the letter.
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

/-! ### Passages on new coordinates of the carrier -/

section Reindex

variable {U A B C' : Type} [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C'] [DecidableEq C']

/-- A passage on its own coordinates. -/
theorem reindexCarrierPassage_refl (p : Matrix (A × U) (U × A) ℂ) : reindexCarrierPassage (Equiv.refl A) p = p := by
  ext ⟨a, x⟩ ⟨x', a'⟩
  rfl

/-- A passage read on new coordinates twice. -/
theorem reindexCarrierPassage_trans (e₁ : C' ≃ B) (e₂ : B ≃ A) (p : Matrix (A × U) (U × A) ℂ) :
    reindexCarrierPassage (e₁.trans e₂) p = reindexCarrierPassage e₁ (reindexCarrierPassage e₂ p) := by
  ext ⟨c, x⟩ ⟨x', c'⟩
  rfl

variable {V W' : Type} [Fintype V] [DecidableEq V]

/-- **Naturality is kept on new coordinates of the carrier.** -/
theorem passNatural_reindexCarrier {src : Matrix (A × U) (U × A) ℂ} {tgt : Matrix (A × V) (V × A) ℂ}
    {M : Matrix V U ℂ} (h : MatrixPassNatural src tgt M) (e : B ≃ A) :
    MatrixPassNatural (reindexCarrierPassage e src) (reindexCarrierPassage e tgt) M := by
  have h' := Codes.matrixPassNatural_reindex e (Equiv.refl U) (Equiv.refl V) h
  exact h'

/-- Naturality for a target given by an equal matrix. -/
theorem passNatural_of_eq_target {src : Matrix (A × U) (U × A) ℂ} {tgt tgt' : Matrix (A × V) (V × A) ℂ}
    {M : Matrix V U ℂ} (h : MatrixPassNatural src tgt M) (e : tgt = tgt') : MatrixPassNatural src tgt' M :=
  e ▸ h

end Reindex

section WordCast

variable {F : CodeFamily Bool} {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Pcar : ∀ a, F.Carrier (Yl a)) {V : Type} [Fintype V] [DecidableEq V]

/-- **Naturality through a word read through the cast of the coordinates along an equality of words.** -/
theorem passNatural_wordCast {w w' : Word L} (h : w = w') {T : Matrix (wordTy Yl w × V) (V × wordTy Yl w) ℂ}
    {M : Matrix V (F.X false × F.X true) ℂ} (hn : MatrixPassNatural (slotPairPass (wordCar Pcar w)) T M) :
    MatrixPassNatural (slotPairPass (wordCar Pcar w'))
      (reindexCarrierPassage (Equiv.cast (congrArg (wordTy Yl) h)).symm T) M := by
  subst h
  exact hn

end WordCast

/-! ### The extra word of the cell -/

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (rel : ∀ t, Matrix (N.G.code t).H (S.outer.X false × S.outer.X true) ℂ)

open scoped Notation.PcY

/-- **The relative units pass the extra word letter by letter** (Lemma 13.19), on the coordinates of the word of the
letters of the list. -/
theorem relPass_wireWord
    (hletter : ∀ (b : Bool) (t : N.τ), MatrixPassNatural (slotPairPass ((PcY) (Sum.inl (wireLetter b))))
      ((X.cellWireCarrier R' E b).pass (Sum.inr t)) (rel t)) :
    ∀ (l : List Bool) (t : N.τ), MatrixPassNatural (slotPairPass (wordCar (PcY) (wireWord l)))
      (reindexCarrierPassage (wireWordEquiv Y N R' X E l).symm
        ((X.adjoinWireWordCarrier R' E false (l.map (X.cellWireLetter R' E))).pass (Sum.inr t))) (rel t)
  | [], t => relPass_unit (rel t)
  | false :: l, t => passNatural_of_eq_target
      (passNatural_of_eq_source (MatrixPassNatural.successiveCarrier (hletter false t)
        (relPass_wireWord hletter l t)) (slotPairPass_tensor _ _).symm)
      (successiveCarrierPassage_reindexCarrier _ _ _ _)
  | true :: l, t => passNatural_of_eq_target
      (passNatural_of_eq_source (MatrixPassNatural.successiveCarrier (hletter true t)
        (relPass_wireWord hletter l t)) (slotPairPass_tensor _ _).symm)
      (successiveCarrierPassage_reindexCarrier _ _ _ _)

/-- **The relative units pass the extra word of the cell as the pairs of points pass its base word** (Lemma 15.17,
`RelPassY` of the adjoined frame): the word of the datum with the wire of the letters of a list, on the coordinates of
the base word of the list (`wireEquiv`). -/
theorem relPassY_cell
    (hletter : ∀ (b : Bool) (t : N.τ), MatrixPassNatural (slotPairPass ((PcY) (Sum.inl (wireLetter b))))
      ((X.cellWireCarrier R' E b).pass (Sum.inr t)) (rel t)) (l : List Bool) :
    FrameChain.RelPassY S.outer N.G N.mixed (PcY) rel (wireBase Y l)
      ((X.adjoinWireWordCarrier R' E false (l.map (X.cellWireLetter R' E))).ofEquiv (wireEquiv Y N R' X E l).symm) :=
  fun t => passNatural_of_eq_target
    (passNatural_wordCast (PcY) (wireBase_eq Y l).symm (relPass_wireWord Y N R' X E rel hletter l t))
    (reindexCarrierPassage_trans _ _ _).symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
