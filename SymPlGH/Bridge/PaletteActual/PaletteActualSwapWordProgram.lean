module

public import SymPlGH.Bridge.PaletteActual.PaletteActualSwapWords
public import SymPlGH.Bridge.Palette.PalettePositiveWordOutputSize
public import SymPlGH.Diagram.OrderedGadgetRectangularVerticalMachine
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Source-paid positive-word compiler for actual adjacent swaps

A finite alphabet supplies complete standard-shore fixed-palette
gadget codes, one for each chosen adjacent slot, and proves their
matrix readings. The compiler consumes a framed word over that
alphabet and composes the supplied actual gadgets by the
raw-backed vertical TM2. The palette certificates are proof-erased;
the decoded output is the complete physical gadget, whose matrix is
the exact weighted permutation word. The fixed generator table and
fixed palette provide the all-prefix encoded-size bound.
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

/-- A finite table of complete actual swap-gadget codes at one fixed
standard cable width. The table may repeat slots; each entry has its
own certified physical gadget and exact weighted-swap matrix. -/
structure ActualAdjacentSwapWordResources
    (palette : Palette F d) (width : ℕ) (A : Type)
    (weight : Domain d → Domain d → F) where
  slot : A → AdjacentCableSlot width
  generator : A →
    {gadget : OrderedGadget F d (width + width) //
      gadget ∈ (paletteRectangularGadgetClass palette).allowed width width}
  matrix : ∀ a,
    (generator a).val.rectangularOperatorMatrix =
      (slot a).matrix weight

/-- The usual adjacent-swap index `i : Fin n` names the two wires at
positions `i` and `i+1` in the width-`n+1` cable. -/
def adjacentSlotOfFin (n : ℕ) (i : Fin n) :
    AdjacentCableSlot (n + 1) where
  left := i.val
  right := n - (i.val + 1)
  width_eq := by
    have := i.isLt
    omega

namespace ActualAdjacentSwapWordResources

variable {weight : Domain d → Domain d → F}
variable (R : ActualAdjacentSwapWordResources palette width A weight)

/-- The physical actual diagram for a positive operator word. The
threaded compiler stores consumed chronological letters in
reverse order, matching this constructor's recursive stack order. -/
def word (letters : List A) :
    {gadget : OrderedGadget F d (width + width) //
      gadget ∈ (paletteRectangularGadgetClass palette).allowed width width} :=
  (paletteRectangularGadgetClass palette).positiveWordActual
    width R.generator letters

/-- The physical word reads as the usual positive matrix product. -/
theorem word_matrix (letters : List A) :
    (R.word letters).val.rectangularOperatorMatrix =
      positiveMatrixWord
        (fun a => (R.slot a).matrix weight) letters := by
  classical
  rw [word,
    (paletteRectangularGadgetClass palette).positiveWordActual_matrix]
  congr 1
  funext a
  exact R.matrix a

/-- Reversing the source list turns the positive operator product
into the chronological adjacent-swap word. -/
theorem word_reverse_matrix (letters : List A) :
    (R.word letters.reverse).val.rectangularOperatorMatrix =
      adjacentWordMatrix weight (letters.map R.slot) := by
  rw [R.word_matrix]
  induction letters with
  | nil =>
      simp [positiveMatrixWord, adjacentWordMatrix]
  | cons a rest ih =>
      rw [List.reverse_cons, positiveMatrixWord_append]
      simp only [List.map_cons, adjacentWordMatrix]
      rw [ih]
      simp [positiveMatrixWord]

variable [Fintype A]

/-- A fixed finite actual generator table and fixed palette bound the
entire printed gadget word by a polynomial in the framed letter-list
input length. This includes every palette signature label. -/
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
  refine ⟨C, E, ?_⟩
  intro letters
  exact hbound letters

end ActualAdjacentSwapWordResources

variable [Fintype A]
variable {weight : Domain d → Domain d → F}

/-- The runtime state carries a framed prefix word and one complete
raw-backed gadget code. The exact actual-word equation is erased from
its bit encoding. -/
abbrev ActualAdjacentSwapWordCode
    (R : ActualAdjacentSwapWordResources palette width A weight) :=
  {payload : List A × OrderedGadget F d (width + width) //
    payload.2 = (R.word payload.1).val}

/-- The bit encoding of `ActualAdjacentSwapWordCode R`. -/
noncomputable def actualAdjacentSwapWordCodeBitEncoding
    (R : ActualAdjacentSwapWordResources palette width A weight)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (ActualAdjacentSwapWordCode R) :=
  BitEncoding.restrict
    (prodBitEncoding (listBitEncoding letterEncoding)
      (rawBackedBitEncoding signatureEncoding)) _

/-- One standard TM2 step prepends the next source letter to the
retained prefix and vertically composes its fixed actual generator
with the complete current gadget. -/
noncomputable def actualAdjacentSwapWordRawStepProgram
    (R : ActualAdjacentSwapWordResources palette width A weight)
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
@[simp] theorem actualAdjacentSwapWordRawStepProgram_run
    (R : ActualAdjacentSwapWordResources palette width A weight)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (payload : List A × OrderedGadget F d (width + width))
    (letter : A) :
    (actualAdjacentSwapWordRawStepProgram R letterEncoding
      signatureEncoding).run (payload, letter) =
      (letter :: payload.1,
        payload.2.rectangularVerticalCompose
          (R.generator letter).val) := by
  simp [actualAdjacentSwapWordRawStepProgram]
  rfl

omit [Fintype A] in
theorem ActualAdjacentSwapWordResources.word_cons_gadget
    (R : ActualAdjacentSwapWordResources palette width A weight)
    (a : A) (tail : List A) :
    (R.word (a :: tail)).val =
      (R.word tail).val.rectangularVerticalCompose
        (R.generator a).val := rfl

/-- The proof-erased state invariant is preserved by the raw vertical
composition machine on every word-certified input state. -/
noncomputable def actualAdjacentSwapWordStepProgram
    (R : ActualAdjacentSwapWordResources palette width A weight)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ActualAdjacentSwapWordCode R × A)
      (ActualAdjacentSwapWordCode R)
      (prodBitEncoding
        (actualAdjacentSwapWordCodeBitEncoding R letterEncoding
          signatureEncoding) letterEncoding)
      (actualAdjacentSwapWordCodeBitEncoding R letterEncoding
        signatureEncoding) := by
  let raw := actualAdjacentSwapWordRawStepProgram R letterEncoding
    signatureEncoding
  let restricted := raw.restrictFirstInput
    (predicate := fun payload =>
      payload.2 = (R.word payload.1).val)
  have hcert (input : ActualAdjacentSwapWordCode R × A) :
      (restricted.run input).2 =
        (R.word (restricted.run input).1).val := by
    rcases input with ⟨⟨⟨letters, gadget⟩, hvalue⟩, a⟩
    change
      (raw.run ((letters, gadget), a)).2 =
        (R.word (raw.run ((letters, gadget), a)).1).val
    rw [actualAdjacentSwapWordRawStepProgram_run]
    change gadget.rectangularVerticalCompose
      (R.generator a).val = (R.word (a :: letters)).val
    change gadget = (R.word letters).val at hvalue
    rw [hvalue, R.word_cons_gadget]
  exact restricted.certifyOutput hcert

/-- The step program prepends a letter to the swap word. -/
@[simp] theorem actualAdjacentSwapWordStepProgram_run_val
    (R : ActualAdjacentSwapWordResources palette width A weight)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (state : ActualAdjacentSwapWordCode R) (a : A) :
    ((actualAdjacentSwapWordStepProgram R letterEncoding
      signatureEncoding).run (state, a)).val =
      (a :: state.val.1, (R.word (a :: state.val.1)).val) := by
  change
    (actualAdjacentSwapWordRawStepProgram R letterEncoding
      signatureEncoding).run (state.val, a) = _
  rw [actualAdjacentSwapWordRawStepProgram_run]
  congr 1
  rw [R.word_cons_gadget, ← state.property]

/-- The threaded state retains consumed letters in reverse order,
which is exactly the recursive physical word order. -/
theorem actualAdjacentSwapWordStateAfter_letters
    (R : ActualAdjacentSwapWordResources palette width A weight)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (initial : ActualAdjacentSwapWordCode R) (consumed : List A) :
    (stateAfter
      (actualAdjacentSwapWordStepProgram R letterEncoding
        signatureEncoding).run initial consumed).val.1 =
      consumed.reverse ++ initial.val.1 := by
  induction consumed generalizing initial with
  | nil => rfl
  | cons a tail ih =>
      change (stateAfter
        (actualAdjacentSwapWordStepProgram R letterEncoding
          signatureEncoding).run
        ((actualAdjacentSwapWordStepProgram R letterEncoding
          signatureEncoding).run (initial, a)) tail).val.1 = _
      rw [ih]
      rw [actualAdjacentSwapWordStepProgram_run_val]
      simp [List.reverse_cons, List.append_assoc]

/-- Every intermediate machine state has polynomial complete-code
size in its original framed word input. The retained prefix pays for
all copied labels, and the fixed finite generator table bounds the
physical gadget at every prefix. -/
theorem actualAdjacentSwapWordStep_prefixBound
    (R : ActualAdjacentSwapWordResources palette width A weight)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    ∃ constant exponent,
      IntermediateStateSizeBound
        (actualAdjacentSwapWordCodeBitEncoding R letterEncoding
          signatureEncoding)
        letterEncoding
        (actualAdjacentSwapWordStepProgram R letterEncoding
          signatureEncoding).run
        (monomialMajorant constant exponent) := by
  obtain ⟨C, E, hword⟩ :=
    R.word_polynomialOutputSize letterEncoding signatureEncoding
  refine ⟨C + 3, E + 1, ?_⟩
  intro initial entries consumed remaining hsplit
  let L := listBitEncoding letterEncoding
  let G : BitEncoding (OrderedGadget F d (width + width)) :=
    rawBackedBitEncoding signatureEncoding
  let S := actualAdjacentSwapWordCodeBitEncoding R letterEncoding
    signatureEncoding
  let N := (inputEncoding S letterEncoding).size (initial, entries)
  let current := stateAfter
    (actualAdjacentSwapWordStepProgram R letterEncoding
      signatureEncoding).run initial consumed
  have hletters : current.val.1 = consumed.reverse ++ initial.val.1 :=
    actualAdjacentSwapWordStateAfter_letters R letterEncoding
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
noncomputable def actualAdjacentSwapWordFoldProgram
    (R : ActualAdjacentSwapWordResources palette width A weight)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ActualAdjacentSwapWordCode R × List A)
      (ActualAdjacentSwapWordCode R)
      (inputEncoding
        (actualAdjacentSwapWordCodeBitEncoding R letterEncoding
          signatureEncoding) letterEncoding)
      (actualAdjacentSwapWordCodeBitEncoding R letterEncoding
        signatureEncoding) := by
  let S := actualAdjacentSwapWordCodeBitEncoding R letterEncoding
    signatureEncoding
  let client := actualAdjacentSwapWordStepProgram R letterEncoding
    signatureEncoding
  let h := actualAdjacentSwapWordStep_prefixBound R letterEncoding
    signatureEncoding
  exact threadedListFold S letterEncoding client
    (Classical.choose h)
    (Classical.choose (Classical.choose_spec h))
    (Classical.choose_spec (Classical.choose_spec h))

/-- The fold program prepends the letters in turn. -/
@[simp] theorem actualAdjacentSwapWordFoldProgram_run
    (R : ActualAdjacentSwapWordResources palette width A weight)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (initial : ActualAdjacentSwapWordCode R) (entries : List A) :
    (actualAdjacentSwapWordFoldProgram R letterEncoding
      signatureEncoding).run (initial, entries) =
      stateAfter
        (actualAdjacentSwapWordStepProgram R letterEncoding
          signatureEncoding).run initial entries := by
  rw [actualAdjacentSwapWordFoldProgram, threadedListFold_run,
    foldWords_eq_stateAfter]

end SymPlGH.Bridge
