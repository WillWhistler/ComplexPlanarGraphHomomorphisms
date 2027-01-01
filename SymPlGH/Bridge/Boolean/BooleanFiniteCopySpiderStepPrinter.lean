module

public import SymPlGH.Bridge.Boolean.BooleanFiniteCopySpiderEncoding
public import SymPlGH.Bridge.Palette.PaletteAnyWidthLastFirstJoinPrinter

/-!
# Uniform machine for one fixed-copy fork extension

The fixed fork has one negative input and two positive output ports.
This standard-TM2 program appends its complete raw-backed code to an
arbitrary positive-width gadget and closes the host's last port with
the fork input. The result has one additional exposed port. The
semantic copy spider uses the same physical construction;
an exact code comparison is a separate theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open SymPlGH.Source

variable {K : Type} [Field K] (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)

/-- The fork word is `false` followed by the all-`true` word of length two. -/
theorem booleanForkWord_eq_cons :
    BooleanFiniteCopyResource.forkWord =
      Fin.cons false (fun _ : Fin 2 => true) := by
  funext index
  fin_cases index
  · exact BooleanFiniteCopyResource.forkWord_zero
  · exact BooleanFiniteCopyResource.forkWord_one
  · exact BooleanFiniteCopyResource.forkWord_two

/-- Source-independent, costed fixed-fork extension on complete
raw-backed variable-width gadget words. -/
noncomputable def spiderStepRawProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K 2 arity)) :
    Program (PositiveAnyWidthGadget K 2) (AnyWidthGadget K 2)
      (positiveAnyWidthGadgetBitEncoding signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) :=
  positiveAnyWidthLastFirstJoinGadgetPrinter
    ((resource.forkBoundary palette).relabelColour
      booleanForkWord_eq_cons) signatureEncoding

/-- The written word is exactly the selected last-to-first physical
closure of the supplied host with one fixed copy fork. -/
theorem spiderStepRawProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (host : PositiveAnyWidthGadget K 2) :
    (spiderStepRawProgram palette resource signatureEncoding).run host =
      (lastFirstClosureRequest
        ((resource.forkBoundary palette).relabelColour
          booleanForkWord_eq_cons) host).close :=
  positiveAnyWidthLastFirstJoinGadgetPrinter_run
    ((resource.forkBoundary palette).relabelColour
      booleanForkWord_eq_cons) signatureEncoding host

/-- On an actual host with at least two exposed ports, the printed
complete word is the public labelled code of an actual planar
fixed-fork extension. The zero-head case has a separate finite seed. -/
theorem spiderStepRawProgram_encode_positiveHead
    (a : ℕ) (ha : 0 < a)
    (headWord : Fin a → Bool)
    (old : PaletteFormalBoundary palette (Fin.snoc headWord true))
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K 2 arity)) :
    (anyWidthGadgetBitEncoding signatureEncoding).encode
      ((spiderStepRawProgram palette resource signatureEncoding).run
        ⟨⟨a + 1, old.gadget⟩, Nat.zero_lt_succ a⟩) =
      (rawBackedBitEncoding signatureEncoding).encode
        (lastFirstPositiveNegativeJoin ha palette headWord
          (fun _ : Fin 2 => true) old
          ((resource.forkBoundary palette).relabelColour
            booleanForkWord_eq_cons)).gadget :=
  positiveAnyWidthLastFirstJoinGadgetPrinter_encode
    a 2 ha headWord (fun _ : Fin 2 => true)
    old ((resource.forkBoundary palette).relabelColour
      booleanForkWord_eq_cons) signatureEncoding

end SymPlGH.Bridge
