module

public import SymPlGH.Evaluation.Odd.Record.FrobFramePlacement
public import SymPlGH.Evaluation.Odd.Codes.FrobMergedFrameFull
public import SymPlGH.Evaluation.Odd.Record.Member.MemberResRevCup
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The frame operations of a Frobenius code family placed by ranges

Theorem 13.16 and Lemma 13.19 (the slotwise product and the units of the full frame), Lemma 13.19 (the merges `β_j
= m(I ⊗ γ_j)`, the cup of a code), Lemma 13.28 (work on the full frame, restrict to the regular part only at the end),
Lemmas 15.8 and 15.19.

At the member frame of a family placed by ranges (`CodeRanges.framePlacement`) and the merged frame of a resolution
with its slot images in the full frame (`FrameResolution.toMergedFrameFull`), the operations of the frame entering the
members of the closure are members of the bank:

* the slot embedding of a point before the regular projection (`CodeRanges.gmatFull_mem`), the merges of a line into
  a place from the left and from the right (`CodeRanges.leftMerge_mem`, `CodeRanges.rightMerge_mem`), and the cup of
  a code (`CodeRanges.cupMat_mem`);
* at the placement, the cups of the lines merged into the frame from the left and from the right
  (`CodeRanges.cupLeft_frob_mem`, `CodeRanges.cupRight_frob_mem`), the counits, products and crossings of the lines
  (`CodeRanges.lineCounit_frob_mem`, `CodeRanges.mulAcross_frob_mem`, `CodeRanges.crossAcross_frob_mem`), and the
  passage of a line through the frame (`CodeRanges.linePass_frob_mem`);
* the cups vanish between sorts and the merges into a place vanish off its sort (`CodeRanges.cup_frob_eq_zero`,
  `CodeRanges.frameLeft_frob_eq_zero`, `CodeRanges.frameRight_frob_eq_zero`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word SymPlGH.CopyPartition
open SymPlGH.Evaluation.Frames (MergedFrame frameStateCol codeCup)
open SymPlGH.Record.Direct (emptyChart)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp

namespace CodeRanges

/-- An isometric chart, with the identity at the classical decidability of equality. -/
private theorem iso_classical {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {A : Matrix (Fin n → Fin q ⊕ Fin q) I ℂ}
    (h : Aᴴ * A = 1) : Aᴴ * A = @OfNat.ofNat (Matrix I I ℂ) 1
      (@One.toOfNat1 _ (@Matrix.one I ℂ (fun a b => Classical.propDecidable (a = b)) _ _)) := by
  convert h

section Words

variable {τ : Type} [Fintype τ] [DecidableEq τ] {F : Codes.FrobCodeFamily τ} {V W : ℕ → F.Carrier (Fin q)}
  (Cr : CodeRanges D period F V W)
  (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
    (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
  (ew : EmptyWire D period) (C : F.Coords)

include ew in
/-- **The slot embedding of a point in the full frame is a member** (Lemma 13.19, `γ_x` before the regular
projection). -/
theorem gmatFull_mem (s : τ) (x : C.X s) : C.gmatFull s x ∈ (Lp).currentCodeMapBank (shores (Cr.amb s))
    (shores (Cr.wordAmb C.frameWord)) (currents (Cr.amb s)) (currents (Cr.wordAmb C.frameWord)) (Cr.codeChart s)
    (Cr.wordChart C.frameWord) :=
  Cr.bank_single_in s (WordMem.mem_wordChart Cr
    (Cr.diagMem_insertAt ew C.frameWord (C.framePos ⟨s, x⟩) s (C.frameWord_get ⟨s, x⟩)))

include full ew in
/-- **The merge of a line into a place from the left is a member** (Lemma 13.19, `m(γ_x ⊗ I)` in the full frame). -/
theorem leftMerge_mem (s : τ) (x : C.X s) :
    C.fullMul * (C.gmatFull s x ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ)) ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (Cr.amb s)) (shores (Cr.wordAmb C.frameWord))) (shores (Cr.wordAmb C.frameWord))
      (Fin.append (currents (Cr.amb s)) (currents (Cr.wordAmb C.frameWord))) (currents (Cr.wordAmb C.frameWord))
      (orderedProductChart (Cr.codeChart s) (Cr.wordChart C.frameWord)) (Cr.wordChart C.frameWord) :=
  (Lp).currentCodeMapBank_series
    (iso_classical (orderedProductChart_isometry _ _ (Cr.wordChart_iso C.frameWord) (Cr.wordChart_iso C.frameWord)))
    ((Lp).currentCodeMapBank_parallel (Cr.gmatFull_mem ew C s x) (Cr.wordChart_wire full ew C.frameWord))
    (Cr.fullMul_mem ew C)

include full ew in
/-- **The merge of a line into a place from the right is a member** (Lemma 13.19, `β_x = m(I ⊗ γ_x)` in the full
frame). -/
theorem rightMerge_mem (s : τ) (x : C.X s) :
    C.fullMul * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ C.gmatFull s x) ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (Cr.wordAmb C.frameWord)) (shores (Cr.amb s))) (shores (Cr.wordAmb C.frameWord))
      (Fin.append (currents (Cr.wordAmb C.frameWord)) (currents (Cr.amb s))) (currents (Cr.wordAmb C.frameWord))
      (orderedProductChart (Cr.wordChart C.frameWord) (Cr.codeChart s)) (Cr.wordChart C.frameWord) :=
  (Lp).currentCodeMapBank_series
    (iso_classical (orderedProductChart_isometry _ _ (Cr.wordChart_iso C.frameWord) (Cr.wordChart_iso C.frameWord)))
    ((Lp).currentCodeMapBank_parallel (Cr.wordChart_wire full ew C.frameWord) (Cr.gmatFull_mem ew C s x))
    (Cr.fullMul_mem ew C)

include full in
/-- **The cup of a code is a member** (Theorem 13.16 and Lemma 13.19, `m^* η`), on a palette closed under adjoints. -/
theorem cupMat_mem (adj : (Lp).AdjointClosed) (s : τ) : (F.code s).mᴴ * (F.code s).η ∈ (Lp).currentCodeMapBank
    (shores (.empty : Word (Letter (Lp)))) (Fin.append (shores (Cr.amb s)) (shores (Cr.amb s)))
    (currents (.empty : Word (Letter (Lp)))) (Fin.append (currents (Cr.amb s)) (currents (Cr.amb s)))
    (emptyChart q) (orderedProductChart (Cr.codeChart s) (Cr.codeChart s)) :=
  (Lp).currentCodeMapBank_series (iso_classical (rangeChart_iso (Cr.ambIso s) (Cr.embIso s)))
    (Cr.codeUnit_mem full s) (adj (Cr.codeMul_mem full s))

end Words

/-! ## At the member frame of a record datum -/

section Placement

variable {L : ExactFieldPresentation} (E : RecordDatum L) {F : Codes.FrobCodeFamily E.sorts}

/-- The left merges of the lines of a sort into a place of that sort, on the line coordinates. -/
theorem leftMergeOf_frob (C : F.Coords) {k : ℕ} (R : C.FrameResolution k) (s : E.sorts) (x : C.X s) :
    (frobLineCoords E F).leftMergeOf (fun c => R.toMergedFrameFull.frameLeft (id c) ⟨s, x⟩) s =
      C.fullMul * (C.gmatFull s x ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ)) := by
  ext t' ⟨y, t⟩
  exact congrArg (fun v => (C.fullMul * insertLeftUnit v) t' t) (C.slotStateFull_mk s y x)

/-- The right merges of the lines of a sort into a place of that sort, on the line coordinates. -/
theorem rightMergeOf_frob (C : F.Coords) {k : ℕ} (R : C.FrameResolution k) (s : E.sorts) (x : C.X s) :
    (frobLineCoords E F).rightMergeOf (fun c => R.toMergedFrameFull.frameRight (id c) ⟨s, x⟩) s =
      C.fullMul * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ C.gmatFull s x) := by
  ext t' ⟨t, y⟩
  exact congrArg (fun v => (C.fullMul * insertRightUnit v) t' t) (C.slotStateFull_mk s y x)

/-- The cups of the lines of a sort, on the line coordinates, are the cup of its code. -/
theorem cupMat_frob (C : F.Coords) {k : ℕ} (R : C.FrameResolution k) (s : E.sorts) :
    (frobLineCoords E F).cupMat R.toMergedFrameFull.cup s = (F.code s).mᴴ * (F.code s).η := by
  ext ⟨y, y'⟩ u
  exact F.codeCup_lineMul_mk s y y'

/-- **The cups vanish between lines of different sorts.** -/
theorem cup_frob_eq_zero (C : F.Coords) {k : ℕ} (R : C.FrameResolution k) (c c' : F.LineP) (h : c.1 ≠ c'.1) :
    R.toMergedFrameFull.cup c c' = 0 :=
  F.codeCup_lineMul_ne c c' h

/-- **The right merge of a line into a place of another sort vanishes.** -/
theorem frameRight_frob_eq_zero (C : F.Coords) {k : ℕ} (R : C.FrameResolution k) (c : F.LineP) (i : C.PlaceQ)
    (h : c.1 ≠ i.1) : R.toMergedFrameFull.frameRight c i = 0 := by
  show C.fullMul * insertRightUnit (frameStateCol (C.slotStateFull c i)) = 0
  rw [C.slotStateFull_eq_zero c i h]
  ext a b
  simp [insertRightUnit, frameStateCol, Matrix.mul_apply]

variable {V W : ℕ → F.Carrier (Fin q)} (Cr : CodeRanges D period F V W)
  (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
    (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
  (ew : EmptyWire D period) (C : F.Coords)
  (letterWord : Fin E.letters → Word (Letter (Lp)))
  (letterChart : ∀ a, Matrix (Fin (len (letterWord a)) → Fin q ⊕ Fin q) (Fin (E.letterDim a)) ℂ)
  (letterIso : ∀ a, (letterChart a)ᴴ * letterChart a = 1)
  (letterTyped : ∀ a z, ¬ (∀ j, shoreSide (z j) = shores (letterWord a) j) → ∀ x, letterChart a z x = 0)
  (letterWire : ∀ a, (1 : Matrix (Fin (E.letterDim a)) (Fin (E.letterDim a)) ℂ) ∈ (Lp).currentCodeMapBank
    (shores (letterWord a)) (shores (letterWord a)) (currents (letterWord a)) (currents (letterWord a))
    (letterChart a) (letterChart a))
  {k : ℕ} (R : C.FrameResolution k)

open scoped Notation.FP

include full in
/-- **The cup of a line merged into the frame from the left is a member** at the member frame, for a place of the sort
of the line Lemmas 13.19 and 15.19. -/
theorem cupLeft_frob_mem (adj : (Lp).AdjointClosed) (i : C.PlaceQ) (s : E.sorts) (hi : i.1 = s) :
    (FP).cupLeftMat R.toMergedFrameFull.cup (fun c => R.toMergedFrameFull.frameLeft (id c) i) s ∈
      (Lp).currentCodeMapBank (shores (Cr.wordAmb C.frameWord))
        (Fin.append (shores (Cr.amb s)) (shores (Cr.wordAmb C.frameWord))) (currents (Cr.wordAmb C.frameWord))
        (Fin.append (currents (Cr.amb s)) (currents (Cr.wordAmb C.frameWord))) (Cr.wordChart C.frameWord)
        (orderedProductChart (Cr.codeChart s) (Cr.wordChart C.frameWord)) := by
  obtain ⟨s', x⟩ := i
  subst hi
  exact (FP).cupLeft_mem _ _ _ ((congrArg (· ∈ _) (cupMat_frob E C R s')).mpr (Cr.cupMat_mem full adj s'))
    ((congrArg (· ∈ _) (leftMergeOf_frob E C R s' x)).mpr (Cr.leftMerge_mem full ew C s' x))

include full in
/-- **The cup of a line merged into the frame from the right is a member** at the member frame, for a place of the sort
of the line Lemmas 13.19 and 15.19. -/
theorem cupRight_frob_mem (adj : (Lp).AdjointClosed) (i : C.PlaceQ) (s : E.sorts) (hi : i.1 = s) :
    (FP).cupRightMat R.toMergedFrameFull.cup (fun c => R.toMergedFrameFull.frameRight (id c) i) s ∈
      (Lp).currentCodeMapBank (shores (Cr.wordAmb C.frameWord))
        (Fin.append (shores (Cr.wordAmb C.frameWord)) (shores (Cr.amb s))) (currents (Cr.wordAmb C.frameWord))
        (Fin.append (currents (Cr.wordAmb C.frameWord)) (currents (Cr.amb s))) (Cr.wordChart C.frameWord)
        (orderedProductChart (Cr.wordChart C.frameWord) (Cr.codeChart s)) := by
  obtain ⟨s', x⟩ := i
  subst hi
  exact (FP).cupRight_mem _ _ _ ((congrArg (· ∈ _) (cupMat_frob E C R s')).mpr (Cr.cupMat_mem full adj s'))
    ((congrArg (· ∈ _) (rightMergeOf_frob E C R s' x)).mpr (Cr.rightMerge_mem full ew C s' x))

include full in
/-- **The counit of the lines of a sort is a member** at the member frame. -/
theorem lineCounit_frob_mem (adj : (Lp).AdjointClosed) (s : E.sorts) :
    (FP).lineCounit R.toMergedFrameFull.lineUnit s ∈ (Lp).currentCodeMapBank (shores (Cr.amb s))
      (shores (.empty : Word (Letter (Lp)))) (currents (Cr.amb s)) (currents (.empty : Word (Letter (Lp))))
      (Cr.codeChart s) (emptyChart q) :=
  (congrArg (· ∈ _) (lineCounit_frob E s)).mpr (adj (Cr.codeUnit_mem full s))

include full in
/-- **The product of the lines of a sort is a member** at the member frame. -/
theorem mulAcross_frob_mem (s : E.sorts) :
    (FP).mulAcross R.toMergedFrameFull.lineMul s s ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (Cr.amb s)) (shores (Cr.amb s))) (shores (Cr.amb s))
      (Fin.append (currents (Cr.amb s)) (currents (Cr.amb s))) (currents (Cr.amb s))
      (orderedProductChart (Cr.codeChart s) (Cr.codeChart s)) (Cr.codeChart s) :=
  (congrArg (· ∈ _) (mulAcross_frob E s)).mpr (Cr.codeMul_mem full s)

include full in
/-- **The crossing of the lines of two sorts is a member** at the member frame. -/
theorem crossAcross_frob_mem (s t : E.sorts) :
    (FP).crossAcross R.toMergedFrameFull.lineCross s t t s ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (Cr.amb s)) (shores (Cr.amb t))) (Fin.append (shores (Cr.amb t)) (shores (Cr.amb s)))
      (Fin.append (currents (Cr.amb s)) (currents (Cr.amb t))) (Fin.append (currents (Cr.amb t)) (currents (Cr.amb s)))
      (orderedProductChart (Cr.codeChart s) (Cr.codeChart t))
      (orderedProductChart (Cr.codeChart t) (Cr.codeChart s)) :=
  (congrArg (· ∈ _) (crossAcross_frob E s t)).mpr (Cr.codeCross_mem full s t)

include ew in
/-- **The passage of the lines of a sort through the frame is a member** at the member frame, on the line coordinates
(the cable of the line over the frame word, Lemma 13.19). -/
theorem linePass_frob_mem (s : E.sorts) :
    (fun (a : C.frameCode.H × (F.code s).H) (c : (F.code s).H × C.frameCode.H) =>
        R.toMergedFrameFull.linePass ((FP).linePt a.2) a.1 ((FP).linePt c.1) c.2) ∈
      (Lp).currentCodeMapBank (Fin.append (shores (Cr.amb s)) (shores (Cr.wordAmb C.frameWord)))
        (Fin.append (shores (Cr.wordAmb C.frameWord)) (shores (Cr.amb s)))
        (Fin.append (currents (Cr.amb s)) (currents (Cr.wordAmb C.frameWord)))
        (Fin.append (currents (Cr.wordAmb C.frameWord)) (currents (Cr.amb s)))
        (orderedProductChart (Cr.codeChart s) (Cr.wordChart C.frameWord))
        (orderedProductChart (Cr.wordChart C.frameWord) (Cr.codeChart s)) := by
  have e : (fun (a : C.frameCode.H × (F.code s).H) (c : (F.code s).H × C.frameCode.H) =>
      R.toMergedFrameFull.linePass ((FP).linePt a.2) a.1 ((FP).linePt c.1) c.2) = C.lineCableMat s := by
    funext a c
    exact linePass_frob E C s a c
  rw [e]
  exact Cr.lineCableMat_mem ew C s

end Placement

end CodeRanges

end SymPlGH.Evaluation.Odd.Record
