module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRelPassY
public import SymPlGH.Evaluation.Odd.Codes.MatrixCodeLiteral
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireRelPass
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentCarry
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The new codes pass the extra word of the cell by their passages through its letters (Lemmas 15.17 and 13.19)

Lemma 15.17 (the half-passages of the bundles through `V` and `Vᵛ`), Lemma 15.17 (the physical
legs are words on `W_1` and `W_{N−1}`), Lemma 13.19 (the passage through a word is the successive passage
through its letters).

At the cell of a support pair, for passages `T b t` of the carrier of the letter `b` back through the opened
coordinates of the new code `t`, natural for the isometry of the code and its passage through the carrier of the letter
(`cellWireCarrier`):

* `ownWireCable T l t`: the passages through the letters of a list, successively;
* `ownWire_natural`: **the isometry of a new code is natural for its passage through the extra word of the list and
  the successive passages `ownWireCable`**, on the coordinates of the base word of the list;
* `cellLeftOpenedCode_passW_embR`: for a code of the cell given at its left letters, **the isometry `embR` of the
  code on its range into its opened word is natural for the half-passage through a letter and the half-passage of the
  word of the code through the letter** (`letterTq`), read on the opened coordinates (`keptIdxEquiv`);
* `cellOwnPass`, `cellRecord_codes_natural`: for the new codes of the cell given at their left letters, **each code is
  natural for its passage through the record word of a word `V` of the cell and the successive half-passages of its
  word through the letters of the realization of `V`**, on the coordinates of the base word of `V`;
* `cellRecord_presented`: **(C2)'s passage part: the presentation `i_R` carries the compressed passage of the
  regular frame through the record word of `V` to `presentedPass`** of the old frame passing the carrier of `V` and
  these passages of the codes (`presentedPass_natural`, the old codes by `relPassYOld_cell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Detectors.Alpha
open scoped Kronecker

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
  (E : X.ExtendedReaders) {I : N.τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

open scoped Notation.LObjY Notation.AlphY Notation.PcY Notation.YB

/-- **The successive passages of the carriers of the letters of a list back through the opened coordinates of a new
code.** -/
def ownWireCable (T : ∀ (_ : Bool) (t : N.τ), Matrix (Fin q × I t) (I t × Fin q) ℂ) :
    ∀ (l : List Bool) (t : N.τ), Matrix (Fine.wordTy (YB) (wireWord l) × I t) (I t × Fine.wordTy (YB) (wireWord l)) ℂ
  | [], t => coordinateCodeExchange (D := I t) (X := Unit)
  | false :: l, t => successiveCarrierPassage (T false t) (ownWireCable T l t)
  | true :: l, t => successiveCarrierPassage (T true t) (ownWireCable T l t)

/-- **The isometry of a new code is natural for its passage through the extra word of a list** and the successive
passages of the letters Lemma 13.19, on the coordinates of the base word of the list. -/
theorem ownWire_natural (T : ∀ (_ : Bool) (t : N.τ), Matrix (Fin q × I t) (I t × Fin q) ℂ)
    (hletter : ∀ (b : Bool) (t : N.τ), MatrixPassNatural ((X.cellWireCarrier R' E b).pass (Sum.inr t)) (T b t)
      (emb t)) :
    ∀ (l : List Bool) (t : N.τ), MatrixPassNatural
      (reindexCarrierPassage (wireWordEquiv Y N R' X E l).symm
        ((X.adjoinWireWordCarrier R' E false (l.map (X.cellWireLetter R' E))).pass (Sum.inr t)))
      (ownWireCable Y N T l t) (emb t)
  | [], t => literal_passNatural (emb t)
  | false :: l, t => passNatural_of_eq_source
      (MatrixPassNatural.successiveCarrier (hletter false t) (ownWire_natural T hletter l t))
      (successiveCarrierPassage_reindexCarrier _ _ _ _)
  | true :: l, t => passNatural_of_eq_source
      (MatrixPassNatural.successiveCarrier (hletter true t) (ownWire_natural T hletter l t))
      (successiveCarrierPassage_reindexCarrier _ _ _ _)

/-- **The isometry of a new code is natural for its passage through the extra word of a list, on the coordinates of
the base word of the list**, from its half-passages through the left carriers of the kept grades of the letters. -/
theorem ownWire_natural_of_passW (T : ∀ (_ : Bool) (t : N.τ), Matrix (Fin q × I t) (I t × Fin q) ℂ)
    (hnat : ∀ (b : Bool) (t : N.τ), MatrixPassNatural
      ((N.passW (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period))).pass t) (T b t) (emb t))
    (l : List Bool) (t : N.τ) :
    MatrixPassNatural
      (((X.adjoinWireWordCarrier R' E false (l.map (X.cellWireLetter R' E))).ofEquiv
        (wireEquiv Y N R' X E l).symm).pass (Sum.inr t))
      (reindexCarrierPassage (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y l).symm)).symm
        (ownWireCable Y N T l t)) (emb t) := by
  have h := ownWire_natural Y N R' X E emb T
    (fun b t => by rw [cellWireCarrier_pass_passW]; exact hnat b t) l t
  have h' := passNatural_reindexCarrier h (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y l).symm)).symm
  rw [← reindexCarrierPassage_trans, ← Equiv.symm_trans] at h'
  exact h'

section Letter

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

/-- **The isometry of a code of the cell on its range is natural for its half-passage through a letter** and the
half-passage of the word of the code through the letter, read on the opened coordinates (Lemma 15.17). -/
theorem cellLeftOpenedCode_passW_embR (hper : 2 < period) (Hd : CellLetterData Y K Pw) (b : Bool) :
    MatrixPassNatural (((cellLeftOpenedCode Y K Pw hper Hd).toOpenedCode Y.M Y.conj Y.keep Y.xfer).passW
        (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period)))
      (reindexMatrixPassage (keptIdxEquiv Y U) (letterTq Y Pw b)) K.embR := by
  show MatrixPassNatural (passWc Y K Pw _) _ K.embR
  rw [passWc_wire Y K Pw hper b]
  have h := (K.code.compressPass_natural K.rangeIso K.rangeIso_iso K.rangeIso_range
    (letterTq_support Y Pw K.he b)).reindex (Equiv.refl _) (keptIdxEquiv Y U)
  have hr : reindexMatrixPassage (Equiv.refl _) (K.code.compressPass K.rangeIso (letterTq Y Pw b)) =
      K.code.compressPass K.rangeIso (letterTq Y Pw b) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rfl
  have he : K.rangeIso.submatrix (keptIdxEquiv Y U) (Equiv.refl _) = K.embR := by
    unfold CellWordCode.embR CellWordCode.emb
    exact ((SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul (Y.keptIdxEquiv U).symm K.rangeIso).trans
      (by rw [Equiv.symm_symm]; rfl)).symm
  rw [hr] at h
  rw [← he]
  exact h

end Letter

section Codes

variable {τ : Type} [Fintype τ] [DecidableEq τ] {Uf : τ → Detectors.Alpha.AWords (LObjY)}
  {ef : ∀ t, Uf t ⟶ Uf t} {muf : ∀ t, Uf t ⊗ Uf t ⟶ Uf t} {uf : ∀ t, 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Uf t}
  (K : ∀ t, CellWordCode Y (Uf t) (ef t) (muf t) (uf t))
  {Pi : ∀ t, aread (AlphY).obj (Uf t) ⟶ aread (AlphY).obj (Uf t)}
  (Pw : ∀ t, LetterPasses (AlphY) (Uf t) (ef t).hom (Pi t) (muf t).hom (uf t).hom) (hper : 2 < period)
  (Hd : ∀ t, CellLetterData Y (K t) (Pw t))
  (L : CrossLaws fun t => (cellLeftOpenedCode Y (K t) (Pw t) hper (Hd t)).toOpenedCode Y.M Y.conj Y.keep Y.xfer)
  {Cd' : (openedNewCodes _ L).family.Coords} {k'' : ℕ} (R'' : Cd'.FrameResolution k'')
  {pts' : ∀ c, SortPoints R''.toSlotFrame ((openedNewCodes _ L).letterSort c)}
  {rdr' : ∀ c, ResolvedReader (pts' c) (Fin q)}
  (X' : ResolvedChargedData D period R''.toSlotFrame (R''.carrierLetters (openedNewCodes _ L).charged)
    (openedNewCodes _ L).letterSort (pointReaders R''.toSlotFrame pts' rdr'))
  (E' : X'.ExtendedReaders)

open scoped Notation.CBaseY

/-- **The passage of the carrier of the base word of a word `V` of the cell back through the opened coordinates of a
new code of the cell**: the half-passages of the word of the code through the letters of the realization of `V`,
successively, on the coordinates of the base word of `V`. -/
def cellOwnPass (V : Detectors.Alpha.AWords (LObjY)) (t : τ) :
    Matrix (Fine.wordTy (YB) ((CBaseY) V) × openedIdx S (keptWord Y (Uf t)))
      (openedIdx S (keptWord Y (Uf t)) × Fine.wordTy (YB) ((CBaseY) V)) ℂ :=
  reindexCarrierPassage (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y ((AlphY).rword V)).symm)).symm
    (ownWireCable Y (openedNewCodes _ L) (I := fun t => openedIdx S (keptWord Y (Uf t)))
      (fun b t => reindexMatrixPassage (keptIdxEquiv Y (Uf t)) (letterTq Y (Pw t) b)) ((AlphY).rword V) t)

end Codes

end RNatCell

end SymPlGH.Evaluation.Odd.Record
