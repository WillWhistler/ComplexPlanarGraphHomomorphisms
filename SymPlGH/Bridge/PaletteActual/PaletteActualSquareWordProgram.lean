module

public import SymPlGH.Bridge.Palette.PalettePositiveWordActual
public import SymPlGH.Bridge.Palette.PalettePositiveWordOutputSize
public import SymPlGH.Bridge.Palette.PaletteProjectiveFrame
public import SymPlGH.Diagram.OrderedGadgetRectangularVerticalMachine
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Costed actual square-gadget positive words

A fixed finite alphabet supplies certified planar square gadgets.
The standard-TM2 compiler composes their complete raw-backed codes,
charging every intermediate state to the original framed word.
Only positive words are compiled; inverse words in a generated group
are not asserted to be physical gadgets.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Encoding

variable {F A : Type} [Field F]
variable {d width : ℕ} {palette : Palette F d}

/-- A fixed finite table of complete actual square-gadget codes. -/
structure ActualSquareWordResources
    (palette : Palette F d) (width : ℕ) (A : Type) where
  generator : A →
    {gadget : OrderedGadget F d (width + width) //
      gadget ∈ (paletteRectangularGadgetClass palette).allowed width width}

namespace ActualSquareWordResources

variable (R : ActualSquareWordResources palette width A)

/-- The actual gadget represented by a positive word. -/
def word (letters : List A) :
    {gadget : OrderedGadget F d (width + width) //
      gadget ∈ (paletteRectangularGadgetClass palette).allowed width width} :=
  (paletteRectangularGadgetClass palette).positiveWordActual
    width R.generator letters

/-- The physical word has the exact matrix product, with no scalar ambiguity. -/
theorem word_matrix (letters : List A) :
    (R.word letters).val.rectangularOperatorMatrix =
      positiveMatrixWord
        (fun a => (R.generator a).val.rectangularOperatorMatrix) letters :=
  (paletteRectangularGadgetClass palette).positiveWordActual_matrix
    width R.generator letters

variable [Fintype A]

/-- The fixed physical generator table bounds the complete printed word. -/
theorem word_polynomialOutputSize
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    PolynomialOutputSize
      (listBitEncoding letterEncoding)
      (rawBackedBitEncoding signatureEncoding)
      (fun letters => (R.word letters).val) := by
  obtain ⟨C, E, hbound⟩ :=
    paletteFinitePositiveWordActual_polynomialOutputSize
      palette width R.generator letterEncoding signatureEncoding
  exact ⟨C, E, hbound⟩

end ActualSquareWordResources

variable [Fintype A]

/-- The runtime state carries a framed prefix word and one complete
raw-backed gadget code. The exact actual-word equation is erased from
its bit encoding. -/
abbrev ActualSquareWordCode
    (R : ActualSquareWordResources palette width A) :=
  {payload : List A × OrderedGadget F d (width + width) //
    payload.2 = (R.word payload.1).val}

/-- The bit encoding of `ActualSquareWordCode R`. -/
noncomputable def actualSquareWordCodeBitEncoding
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (ActualSquareWordCode R) :=
  BitEncoding.restrict
    (prodBitEncoding (listBitEncoding letterEncoding)
      (rawBackedBitEncoding signatureEncoding)) _

/-- One standard TM2 step prepends the next source letter to the
retained prefix and vertically composes its fixed actual generator
with the complete current gadget. -/
noncomputable def actualSquareWordRawStepProgram
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      ((List A × OrderedGadget F d (width + width)) × A)
      (List A × OrderedGadget F d (width + width))
      (prodBitEncoding
        (prodBitEncoding (listBitEncoding letterEncoding)
          (rawBackedBitEncoding signatureEncoding)) letterEncoding)
      (prodBitEncoding (listBitEncoding letterEncoding)
        (rawBackedBitEncoding signatureEncoding)) := by
  let L := listBitEncoding letterEncoding
  let G : BitEncoding (OrderedGadget F d (width + width)) :=
    rawBackedBitEncoding signatureEncoding
  let S := prodBitEncoding L G
  let state := projectFirst S letterEncoding
  let letter := projectSecond S letterEncoding
  let oldLetters := (projectFirst L G).comp state
  let newLetters := (appendFramedList letterEncoding).comp
    ((singletonFramedList letterEncoding).comp letter |>.fanout oldLetters)
  let oldGadget := (projectSecond L G).comp state
  let newGenerator :=
    (ofFiniteDomain letterEncoding G
      (fun a => (R.generator a).val)).comp letter
  let newGadget :=
    (rectangularVerticalComposeProgramRawBacked
      signatureEncoding width width width).comp
        (oldGadget.fanout newGenerator)
  exact newLetters.fanout newGadget

/-- The raw step program prepends a letter to the payload. -/
@[simp] theorem actualSquareWordRawStepProgram_run
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (payload : List A × OrderedGadget F d (width + width))
    (letter : A) :
    (actualSquareWordRawStepProgram R letterEncoding
      signatureEncoding).run (payload, letter) =
      (letter :: payload.1,
        payload.2.rectangularVerticalCompose
          (R.generator letter).val) := by
  simp [actualSquareWordRawStepProgram]
  rfl

omit [Fintype A] in
theorem ActualSquareWordResources.word_cons_gadget
    (R : ActualSquareWordResources palette width A)
    (a : A) (tail : List A) :
    (R.word (a :: tail)).val =
      (R.word tail).val.rectangularVerticalCompose
        (R.generator a).val := rfl

/-- The proof-erased state invariant is preserved by the raw vertical
composition machine on every word-certified input state. -/
noncomputable def actualSquareWordStepProgram
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ActualSquareWordCode R × A)
      (ActualSquareWordCode R)
      (prodBitEncoding
        (actualSquareWordCodeBitEncoding R letterEncoding
          signatureEncoding) letterEncoding)
      (actualSquareWordCodeBitEncoding R letterEncoding
        signatureEncoding) := by
  let raw := actualSquareWordRawStepProgram R letterEncoding
    signatureEncoding
  let restricted := raw.restrictFirstInput
    (predicate := fun payload =>
      payload.2 = (R.word payload.1).val)
  have hcert (input : ActualSquareWordCode R × A) :
      (restricted.run input).2 =
        (R.word (restricted.run input).1).val := by
    rcases input with ⟨⟨⟨letters, gadget⟩, hvalue⟩, a⟩
    change
      (raw.run ((letters, gadget), a)).2 =
        (R.word (raw.run ((letters, gadget), a)).1).val
    rw [actualSquareWordRawStepProgram_run]
    change gadget.rectangularVerticalCompose
      (R.generator a).val = (R.word (a :: letters)).val
    change gadget = (R.word letters).val at hvalue
    rw [hvalue, R.word_cons_gadget]
  exact restricted.certifyOutput hcert

/-- The step program prepends a letter to the square word. -/
@[simp] theorem actualSquareWordStepProgram_run_val
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (state : ActualSquareWordCode R) (a : A) :
    ((actualSquareWordStepProgram R letterEncoding
      signatureEncoding).run (state, a)).val =
      (a :: state.val.1, (R.word (a :: state.val.1)).val) := by
  change
    (actualSquareWordRawStepProgram R letterEncoding
      signatureEncoding).run (state.val, a) = _
  rw [actualSquareWordRawStepProgram_run]
  congr 1
  rw [R.word_cons_gadget, ← state.property]

/-- The threaded state retains consumed letters in reverse order,
which is exactly the recursive physical word order. -/
theorem actualSquareWordStateAfter_letters
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (initial : ActualSquareWordCode R) (consumed : List A) :
    (stateAfter
      (actualSquareWordStepProgram R letterEncoding
        signatureEncoding).run initial consumed).val.1 =
      consumed.reverse ++ initial.val.1 := by
  induction consumed generalizing initial with
  | nil => rfl
  | cons a tail ih =>
      change (stateAfter
        (actualSquareWordStepProgram R letterEncoding
          signatureEncoding).run
        ((actualSquareWordStepProgram R letterEncoding
          signatureEncoding).run (initial, a)) tail).val.1 = _
      rw [ih]
      rw [actualSquareWordStepProgram_run_val]
      simp [List.reverse_cons, List.append_assoc]

/-- Every intermediate machine state has polynomial complete-code
size in its original framed word input. The retained prefix pays for
all copied labels, and the fixed finite generator table bounds the
physical gadget at every prefix. -/
theorem actualSquareWordStep_prefixBound
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    ∃ constant exponent,
      IntermediateStateSizeBound
        (actualSquareWordCodeBitEncoding R letterEncoding
          signatureEncoding)
        letterEncoding
        (actualSquareWordStepProgram R letterEncoding
          signatureEncoding).run
        (monomialMajorant constant exponent) := by
  obtain ⟨C, E, hword⟩ :=
    R.word_polynomialOutputSize letterEncoding signatureEncoding
  refine ⟨C + 3, E + 1, ?_⟩
  intro initial entries consumed remaining hsplit
  let L := listBitEncoding letterEncoding
  let G : BitEncoding (OrderedGadget F d (width + width)) :=
    rawBackedBitEncoding signatureEncoding
  let S := actualSquareWordCodeBitEncoding R letterEncoding
    signatureEncoding
  let N := (inputEncoding S letterEncoding).size (initial, entries)
  let current := stateAfter
    (actualSquareWordStepProgram R letterEncoding
      signatureEncoding).run initial consumed
  have hletters : current.val.1 = consumed.reverse ++ initial.val.1 :=
    actualSquareWordStateAfter_letters R letterEncoding
      signatureEncoding initial consumed
  have hconsumed : L.size consumed ≤ L.size entries := by
    have h := listBitEncoding_size_take_le letterEncoding
      entries consumed.length
    rw [hsplit] at h
    have ht : (consumed ++ remaining).take consumed.length =
        consumed := by simp
    rw [ht] at h
    rw [hsplit]
    exact h
  have hL : L.size current.val.1 ≤ N := by
    have hconcat := listBitEncoding_size_append letterEncoding
      consumed.reverse initial.val.1
    rw [← hletters, listBitEncoding_size_reverse] at hconcat
    change L.size current.val.1 + 2 =
      L.size consumed + L.size initial.val.1 at hconcat
    have hstate : S.size initial =
        2 * L.size initial.val.1 + 1 + G.size initial.val.2 := by
      change (prodBitEncoding L G).size initial.val = _
      rw [prodBitEncoding_size]
    have hinput : N = 2 * S.size initial + 1 + L.size entries := by
      change (prodBitEncoding S L).size (initial, entries) = _
      rw [prodBitEncoding_size]
    omega
  have hG : G.size current.val.2 ≤ C * (N + 1) ^ E := by
    rw [current.property]
    calc
      _ ≤ C * (L.size current.val.1 + 1) ^ E := hword _
      _ ≤ C * (N + 1) ^ E := by gcongr
  have hpow : N + 1 ≤ (N + 1) ^ (E + 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right
      (show 1 ≤ N + 1 by omega) (show 1 ≤ E + 1 by omega)
  have hpowE : (N + 1) ^ E ≤ (N + 1) ^ (E + 1) :=
    Nat.pow_le_pow_right (show 1 ≤ N + 1 by omega) (by omega)
  have hG' : G.size current.val.2 ≤ C * (N + 1) ^ (E + 1) :=
    hG.trans (Nat.mul_le_mul_left C hpowE)
  have hstateCurrent : S.size current =
      2 * L.size current.val.1 + 1 + G.size current.val.2 := by
    change (prodBitEncoding L G).size current.val = _
    rw [prodBitEncoding_size]
  rw [monomialMajorant_eval]
  change S.size current ≤ (C + 3) * (N + 1) ^ (E + 1)
  calc
    S.size current =
        2 * L.size current.val.1 + 1 + G.size current.val.2 :=
      hstateCurrent
    _ ≤ 2 * N + 1 + C * (N + 1) ^ (E + 1) := by omega
    _ ≤ C * (N + 1) ^ (E + 1) +
        3 * (N + 1) ^ (E + 1) := by omega
    _ = (C + 3) * (N + 1) ^ (E + 1) := by ring

/-- A single standard TM2 folds the complete raw-backed actual word
codes. Its intermediate-state bound is charged to the original framed
source list, including all palette labels in the fixed generator
table. -/
noncomputable def actualSquareWordFoldProgram
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ActualSquareWordCode R × List A)
      (ActualSquareWordCode R)
      (inputEncoding
        (actualSquareWordCodeBitEncoding R letterEncoding
          signatureEncoding) letterEncoding)
      (actualSquareWordCodeBitEncoding R letterEncoding
        signatureEncoding) := by
  let S := actualSquareWordCodeBitEncoding R letterEncoding
    signatureEncoding
  let client := actualSquareWordStepProgram R letterEncoding
    signatureEncoding
  let h := actualSquareWordStep_prefixBound R letterEncoding
    signatureEncoding
  exact threadedListFold S letterEncoding client
    (Classical.choose h)
    (Classical.choose (Classical.choose_spec h))
    (Classical.choose_spec (Classical.choose_spec h))

/-- The fold program prepends the letters in turn. -/
@[simp] theorem actualSquareWordFoldProgram_run
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (initial : ActualSquareWordCode R) (entries : List A) :
    (actualSquareWordFoldProgram R letterEncoding
      signatureEncoding).run (initial, entries) =
      stateAfter
        (actualSquareWordStepProgram R letterEncoding
          signatureEncoding).run initial entries := by
  rw [actualSquareWordFoldProgram, threadedListFold_run,
    foldWords_eq_stateAfter]

/-- The start state is the actual standard-shore identity diagram. -/
def actualSquareWordInitialState
    (R : ActualSquareWordResources palette width A) :
    ActualSquareWordCode R :=
  ⟨([], (R.word []).val), rfl⟩

/-- One source-paid standard TM2 compiles a framed letter word into
the complete actual fixed-palette gadget code. The fold records the
letters in reverse order. -/
noncomputable def actualSquareWordReverseProgram
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (List A) (OrderedGadget F d (width + width))
      (listBitEncoding letterEncoding)
      (rawBackedBitEncoding signatureEncoding) := by
  let L := listBitEncoding letterEncoding
  let G : BitEncoding (OrderedGadget F d (width + width)) :=
    rawBackedBitEncoding signatureEncoding
  let rawStateEncoding := prodBitEncoding L G
  let S := actualSquareWordCodeBitEncoding R letterEncoding
    signatureEncoding
  let initial := constant L S (actualSquareWordInitialState R)
  let foldInput := initial.fanout (Program.identity L)
  let folded := actualSquareWordFoldProgram R letterEncoding
    signatureEncoding
  let erase := Program.eraseSubtype rawStateEncoding
    (fun payload : List A × OrderedGadget F d (width + width) =>
      payload.2 = (R.word payload.1).val)
  let gadget := (projectSecond L G).comp erase
  exact gadget.comp (folded.comp foldInput)

/-- The threaded compiler emits the physical word in reverse order. -/
theorem actualSquareWordReverseProgram_run
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (letters : List A) :
    (actualSquareWordReverseProgram R letterEncoding
      signatureEncoding).run letters =
      (R.word letters.reverse).val := by
  change
    ((actualSquareWordFoldProgram R letterEncoding
      signatureEncoding).run
      (actualSquareWordInitialState R, letters)).val.2 =
        (R.word letters.reverse).val
  rw [actualSquareWordFoldProgram_run]
  let current := stateAfter
    (actualSquareWordStepProgram R letterEncoding
      signatureEncoding).run
    (actualSquareWordInitialState R) letters
  have hletters : current.val.1 = letters.reverse := by
    rw [actualSquareWordStateAfter_letters]
    simp [actualSquareWordInitialState]
  change current.val.2 = (R.word letters.reverse).val
  rw [current.property, hletters]


/-- Reverse the framed source first, so the compiler outputs the
positive matrix word in the source list's stated order. -/
noncomputable def actualSquareWordProgram
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (List A) (OrderedGadget F d (width + width))
      (listBitEncoding letterEncoding)
      (rawBackedBitEncoding signatureEncoding) :=
  (actualSquareWordReverseProgram R letterEncoding
    signatureEncoding).comp (reverseFramedList letterEncoding)

/-- The square word program prints the composite of the square gadgets of the letters of a word. -/
@[simp] theorem actualSquareWordProgram_run
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (letters : List A) :
    (actualSquareWordProgram R letterEncoding
      signatureEncoding).run letters = (R.word letters).val := by
  rw [actualSquareWordProgram, Program.comp_run,
    reverseFramedList_run, actualSquareWordReverseProgram_run,
    List.reverse_reverse]

end SymPlGH.Bridge
