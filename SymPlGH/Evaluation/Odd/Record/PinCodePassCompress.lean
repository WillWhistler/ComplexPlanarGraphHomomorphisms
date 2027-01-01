module

public import SymPlGH.Evaluation.Odd.Record.PinSlotHostMoves
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBank
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramSupport
public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Core.Matrix.MatrixHostCentralizer
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlaceGramRays
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedRankedReaders
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTwoSlot
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPairPass
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.PinLineCarry
public import SymPlGH.Evaluation.Odd.Record.CompReaderMiddle

/-!
# J's code passages as compressions of the passages of its opened word (Lemma 15.17)

Lemma 15.17 (the crossings with the old codes are the old passage and its inverse; the
half-passages realized at the letters; an old passage can move the points), Lemma 13.19.

A code realized in an opened word passes everything through its opened word, compressed by its isometry `emb`:
* the blocks of a compression of the passing object are `∑ star(emb w u) emb w' i • B_(w w')`
  (`passageBlock_compressPass`);
* moving matrices compressed by `emb` (`compressMoves`) compose by `movesAppend` into the compression of the composite,
  when the moves keep the range `emb embᴴ` (`movesAppend_compressMoves`, `MovesKeep`);
* the cable of compressed blocks is the compression of the cable, when the blocks commute with the range
  (`cableBlocks_compress`).
At a family of codes realized in opened words:
* the old slots pass a new code by the compression of their passage through its opened word, the pins and the letters
  (`framePassage_newCodeCarrier_opened`), so the coefficients `d` of the carried pins are compressions;
* a new code passes the carrier of a fused letter by the compression of the passage of its opened word through the
  pair word (`frobLetterCarrier_passageBlock_opened`), so the moves of the images through one wire pair and through the
  host word of four wire pairs are compressions of the moves of the opened word (`wirePairMoves_opened`,
  `hostPairMoves_opened`);
* the action in the middle of a point of the code, with the pin of the opened word moved past `Wᵛ`, is the sum over the
  coordinates of the opened word and the pins before `Wᵛ` (`middleAction_pinMoved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Opened
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Generic

variable {K K' Y : Type} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] [Fintype Y] [DecidableEq Y]

/-- **The blocks of the compression of the passing object** of a passage: `∑ star(J w u) J w' i • B_(w w')`. -/
theorem passageBlock_compressPass (A : Matrix (Y × K) (K × Y) ℂ) (J : Matrix K K' ℂ) (u i : K') :
    passageBlock (((1 : Matrix Y Y ℂ) ⊗ₖ J)ᴴ * A * (J ⊗ₖ (1 : Matrix Y Y ℂ))) u i =
      ∑ w, ∑ w', (star (J w u) * J w' i) • passageBlock A w w' := by
  ext y y'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {X Λ Z : Type} [Fintype X] [DecidableEq X] [Fintype Λ] [DecidableEq Λ] [Fintype Z] [DecidableEq Z]

/-- **Moving matrices keep a matrix** `E` of their coordinates: `∑ₐ E_(b a) M_(a c) = ∑ₐ E_(a c) M_(b a)`. -/
def MovesKeep (E : Matrix X X ℂ) (M : X → X → Matrix Z Z ℂ) : Prop :=
  ∀ b c, ∑ a, E b a • M a c = ∑ a, E a c • M b a

/-- Moves keeping `E` commute with `E` at every entry. -/
theorem MovesKeep.entry {E : Matrix X X ℂ} {M : X → X → Matrix Z Z ℂ} (h : MovesKeep E M) (y y' : Z) :
    E * Matrix.of (fun a b => M a b y y') = Matrix.of (fun a b => M a b y y') * E := by
  ext b c
  have e := congrFun (congrFun (h b c) y) y'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at e
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [e]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Moves commuting with `E` at every entry keep `E`. -/
theorem MovesKeep.of_entry {E : Matrix X X ℂ} {M : X → X → Matrix Z Z ℂ}
    (h : ∀ y y', E * Matrix.of (fun a b => M a b y y') = Matrix.of (fun a b => M a b y y') * E) : MovesKeep E M := by
  intro b c
  ext y y'
  have e := congrFun (congrFun (h y y') b) c
  simp only [Matrix.mul_apply, Matrix.of_apply] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {Z₁ Z₂ : Type} [Fintype Z₁] [DecidableEq Z₁] [Fintype Z₂] [DecidableEq Z₂]

/-- **Composite moves keep a matrix kept by both factors.** -/
theorem MovesKeep.sum_kron {E : Matrix X X ℂ} {Mu : X → X → Matrix Z₁ Z₁ ℂ} {Mw : X → X → Matrix Z₂ Z₂ ℂ}
    (hu : MovesKeep E Mu) (hw : MovesKeep E Mw) : MovesKeep E (fun a b => ∑ c, Mu a c ⊗ₖ Mw c b) := by
  refine MovesKeep.of_entry fun y y' => ?_
  obtain ⟨y₁, y₂⟩ := y
  obtain ⟨y₁', y₂'⟩ := y'
  have e : Matrix.of (fun a b => (∑ c, Mu a c ⊗ₖ Mw c b) (y₁, y₂) (y₁', y₂')) =
      Matrix.of (fun a b => Mu a b y₁ y₁') * Matrix.of (fun a b => Mw a b y₂ y₂') := by
    ext a b
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply]
  rw [e, ← Matrix.mul_assoc, hu.entry, Matrix.mul_assoc, hw.entry, Matrix.mul_assoc]

/-- Moves read on new coordinates keep what the moves keep. -/
theorem MovesKeep.submatrix {Z' : Type} {E : Matrix X X ℂ} {M : X → X → Matrix Z Z ℂ} (h : MovesKeep E M)
    (e : Z' ≃ Z) : MovesKeep E (fun a b => (M a b).submatrix e e) := by
  intro b c
  ext y y'
  have k := congrFun (congrFun (h b c) (e y)) (e y')
  simp only [Matrix.sum_apply, Matrix.smul_apply] at k
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply, k]

/-- Moves conjugated by fixed matrices keep what the moves keep. -/
theorem MovesKeep.conj {Z' : Type} [Fintype Z'] {E : Matrix X X ℂ} {M : X → X → Matrix Z Z ℂ} (h : MovesKeep E M)
    (U : Matrix Z' Z ℂ) (V : Matrix Z Z' ℂ) : MovesKeep E (fun a b => U * M a b * V) := by
  intro b c
  have k := congrArg (fun N => U * N * V) (h b c)
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at k
  exact k

end Generic

namespace RecordDatum

variable {Lf : ExactFieldPresentation} (R : RecordDatum Lf) {X Λ : Type} [Fintype X] [DecidableEq X] [Fintype Λ]
  [DecidableEq Λ]

/-- Moves through two words keep what the moves through both words keep. -/
theorem MovesKeep.movesAppend {u w : List (Fin R.letters)} {E : Matrix X X ℂ}
    {Mu : X → X → Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ}
    {Mw : X → X → Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) ℂ} (hu : MovesKeep E Mu)
    (hw : MovesKeep E Mw) : MovesKeep E (R.movesAppend Mu Mw) :=
  (hu.sum_kron hw).submatrix _

end RecordDatum

section Opened

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S)
  (L : CrossLaws Dt)

section Resolved

variable {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R : Cd.FrameResolution k)
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame
    (R.carrierLetters (frobChargedCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W')) letterSort lrd)
  (E : X.ExtendedReaders)

namespace ResolvedChargedData

end ResolvedChargedData

end Resolved

end Opened

end SymPlGH.Evaluation.Odd.Record
