module

public import SymPlGH.Bridge.Palette.PaletteLastFirstPositiveNegativeJoinPrinter
public import SymPlGH.Diagram.OrderedGadgetAnyWidthMachine
public import SymPlGH.Diagram.OrderedGadgetBoundaryWidthMachine
public import SymPlGH.Diagram.OrderedGadgetAnyWidthOffsetClosureMachine
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Uniform input-width last-to-first join printer

The host boundary width is read from its complete raw-backed code.
A fixed actual second gadget is appended, and the last host port is
closed against the first second-gadget port. The host width must be
positive; that certificate carries no encoded bits.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

private theorem relabelColour_gadget
    {palette : Palette F d} {n : ℕ}
    {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

omit [Field F] in
private theorem toLabelledCode_castPortCount
    {m n : ℕ} (h : m = n)
    (gadget : OrderedGadget F d m) :
    (gadget.castPortCount h).toLabelledCode =
      gadget.toLabelledCode := by
  cases h
  rfl

omit [Field F] in
private theorem toLabelledCode_closePair_cast
    {m n : ℕ} (h : m = n)
    (gadget : OrderedGadget F d m)
    (first second : Fin m) (hdistinct : first ≠ second)
    (newFirst newSecond : Fin n)
    (hfirst : newFirst.val = first.val)
    (hsecond : newSecond.val = second.val)
    (hnew : newFirst ≠ newSecond) :
    ((gadget.castPortCount h).closePair
      newFirst newSecond hnew).toLabelledCode =
      (gadget.closePair first second hdistinct).toLabelledCode := by
  have hf : newFirst = Fin.cast h first := Fin.ext hfirst
  have hs : newSecond = Fin.cast h second := Fin.ext hsecond
  subst newFirst
  subst newSecond
  cases h
  rfl

/-- A complete varying-width gadget with at least one boundary port. -/
abbrev PositiveAnyWidthGadget (F : Type) (d : ℕ) :=
  {gadget : AnyWidthGadget F d // 0 < gadget.1}

/-- The bit encoding of `PositiveAnyWidthGadget F d`. -/
noncomputable def positiveAnyWidthGadgetBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (PositiveAnyWidthGadget F d) :=
  BitEncoding.restrict (anyWidthGadgetBitEncoding signatureEncoding)
    (fun gadget => 0 < gadget.1)

noncomputable def lastFirstRawRequestProgram
    {palette : Palette F d} {b : ℕ}
    {suffix : Fin b → Bool}
    (second : PaletteFormalBoundary palette (Fin.cons false suffix))
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (AnyWidthGadget F d)
      (AnyWidthGadget F d × ℕ)
      (anyWidthGadgetBitEncoding signatureEncoding)
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding) := by
  let code := anyWidthGadgetBitEncoding signatureEncoding
  let input := Program.identity code
  let fixed := constant code code
    (⟨b+1, second.gadget⟩ : AnyWidthGadget F d)
  let joined := (anyWidthJuxtaposeProgramRawBacked
    signatureEncoding).comp (input.fanout fixed)
  let offset := predecessorUnary.comp
    (anyWidthGadgetWidthProgram signatureEncoding)
  exact joined.fanout offset

theorem lastFirstRawRequestProgram_run
    {palette : Palette F d} {b : ℕ}
    {suffix : Fin b → Bool}
    (second : PaletteFormalBoundary palette (Fin.cons false suffix))
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (host : AnyWidthGadget F d) :
    (lastFirstRawRequestProgram second signatureEncoding).run host =
      (host.juxtapose ⟨b+1, second.gadget⟩, host.1-1) := by
  simp only [lastFirstRawRequestProgram,
    Program.fanout_run, Program.comp_run,
    Program.identity_run,
    anyWidthJuxtaposeProgramRawBacked_run,
    anyWidthGadgetWidthProgram_run,
    predecessorUnary_run]
  rfl

/-- The semantic adjacent-pair request selected from a positive host
width and the fixed second gadget. -/
def lastFirstClosureRequest
    {palette : Palette F d} {b : ℕ}
    {suffix : Fin b → Bool}
    (second : PaletteFormalBoundary palette (Fin.cons false suffix))
    (host : PositiveAnyWidthGadget F d) :
    AnyWidthOffsetClosureRequest F d := by
  let joined := host.val.juxtapose
    (⟨b+1, second.gadget⟩ : AnyWidthGadget F d)
  have hbound : host.val.1-1+1 < joined.1 := by
    dsimp [joined, AnyWidthGadget.juxtapose]
    have hpos := host.property
    omega
  exact ⟨(joined, host.val.1-1), hbound⟩

/-- One standard-TM2 program joins a fixed actual second gadget to a
positive-width host, without fixing the host width in the program. -/
noncomputable def positiveAnyWidthLastFirstJoinGadgetPrinter
    {palette : Palette F d} {b : ℕ}
    {suffix : Fin b → Bool}
    (second : PaletteFormalBoundary palette (Fin.cons false suffix))
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (PositiveAnyWidthGadget F d)
      (AnyWidthGadget F d)
      (positiveAnyWidthGadgetBitEncoding signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) := by
  let selected := (lastFirstRawRequestProgram second
    signatureEncoding).restrictInput
    (predicate := fun gadget : AnyWidthGadget F d => 0 < gadget.1)
  have hbound : ∀ host : PositiveAnyWidthGadget F d,
      (selected.run host).2 + 1 < (selected.run host).1.1 := by
    intro host
    change ((lastFirstRawRequestProgram second signatureEncoding).run
      host.val).2 + 1 <
      ((lastFirstRawRequestProgram second signatureEncoding).run
        host.val).1.1
    rw [lastFirstRawRequestProgram_run]
    change host.val.1-1+1 < host.val.1+(b+1)
    have hpos := host.property
    omega
  let request := selected.certifyOutput
    (predicate := fun output : AnyWidthGadget F d × ℕ =>
      output.2 + 1 < output.1.1) hbound
  exact (anyWidthOffsetClosureProgramRawBacked
    signatureEncoding).comp request

/-- The dynamic machine computes exactly the source-selected pair
closure, including every vertex signature word. -/
theorem positiveAnyWidthLastFirstJoinGadgetPrinter_run
    {palette : Palette F d} {b : ℕ}
    {suffix : Fin b → Bool}
    (second : PaletteFormalBoundary palette (Fin.cons false suffix))
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (host : PositiveAnyWidthGadget F d) :
    (positiveAnyWidthLastFirstJoinGadgetPrinter second
      signatureEncoding).run host =
      (lastFirstClosureRequest second host).close := by
  rfl

/-- At a typed actual host, the uniform writer prints the same
complete raw-backed word as the physical last-to-first join. -/
theorem positiveAnyWidthLastFirstJoinGadgetPrinter_encode
    {palette : Palette F d} (a b : ℕ) (ha : 0 < a)
    (headWord : Fin a → Bool) (suffix : Fin b → Bool)
    (first : PaletteFormalBoundary palette (Fin.snoc headWord true))
    (second : PaletteFormalBoundary palette (Fin.cons false suffix))
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    (anyWidthGadgetBitEncoding signatureEncoding).encode
        ((positiveAnyWidthLastFirstJoinGadgetPrinter second
          signatureEncoding).run
            ⟨⟨a+1, first.gadget⟩,
              by exact Nat.zero_lt_succ a⟩) =
      (rawBackedBitEncoding signatureEncoding).encode
        (lastFirstPositiveNegativeJoin ha palette headWord suffix
          first second).gadget := by
  rw [positiveAnyWidthLastFirstJoinGadgetPrinter_run]
  change (LabelledCode.rawBackedBitEncoding signatureEncoding).encode
      ((lastFirstClosureRequest second
        ⟨⟨a+1, first.gadget⟩,
          by exact Nat.zero_lt_succ a⟩).close.2.toLabelledCode) =
    (LabelledCode.rawBackedBitEncoding signatureEncoding).encode
      (lastFirstPositiveNegativeJoin ha palette headWord suffix
        first second).gadget.toLabelledCode
  congr 1
  rw [← lastFirstPositiveNegativeJoinGadgetPrinter_run
    a b ha palette headWord suffix first second signatureEncoding]
  unfold lastFirstClosureRequest
    AnyWidthOffsetClosureRequest.close
    AnyWidthPairClosureRequest.close
    AnyWidthOffsetClosureRequest.toPairRequest
  simp only [AnyWidthGadget.juxtapose, id,
    PairClosureRequest.close,
    lastFirstPositiveNegativeJoinGadgetPrinter,
    Program.comp_run, castPortCountProgramRawBacked_run,
    closePairProgramRawBacked_run,
    juxtaposeProgramRawBacked, Program.fanout_run,
    Program.identity_run, constant_run]
  rw [toLabelledCode_castPortCount]
  let gadget := first.gadget.juxtapose second.gadget
  let dynamicFirst : Fin ((a+1)+(b+1)) :=
    ⟨a, by omega⟩
  let dynamicSecond : Fin ((a+1)+(b+1)) :=
    ⟨a+1, by omega⟩
  have hdynamic : dynamicFirst ≠ dynamicSecond := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [dynamicFirst, dynamicSecond] at hv
    omega
  have hwidth : (a+1)+(b+1) = (a+b)+2 := by omega
  change (gadget.closePair dynamicFirst dynamicSecond hdynamic).toLabelledCode =
    ((gadget.castPortCount hwidth).closePair
      (middlePairFirst a b) (middlePairSecond a b)
      (middlePair_distinct a b)).toLabelledCode
  exact (toLabelledCode_closePair_cast hwidth gadget
    dynamicFirst dynamicSecond hdynamic
    (middlePairFirst a b) (middlePairSecond a b)
    (by simp [middlePairFirst, dynamicFirst])
    (by simp [middlePairSecond, dynamicSecond])
    (middlePair_distinct a b)).symm

end SymPlGH.Bridge
