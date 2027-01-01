module

public import SymPlGH.Diagram.OrderedGadgetAnyWidthRotationIterateSize
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Uniform repeated boundary rotation

The unary step count is a framed list of actual unit markers. A standard
threaded-list host applies the one-step rotation machine once per marker.
The size certificate controls every intermediate gadget by the initial
complete word, so the loop has one polynomial running-time bound.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {R : Type} {d : ℕ}

/-- Rotate a width-carrying gadget an input-selected number of times. -/
def AnyWidthGadget.rotateN (steps : ℕ)
    (gadget : AnyWidthGadget R d) : AnyWidthGadget R d :=
  ⟨gadget.1, gadget.2.rotateExternalN steps⟩

/-- Rotating a gadget zero times leaves it unchanged. -/
@[simp] theorem AnyWidthGadget.rotateN_zero
    (gadget : AnyWidthGadget R d) :
    gadget.rotateN 0 = gadget := by
  cases gadget
  rfl

/-- Rotating `steps + 1` times is rotating once and then `steps` times. -/
@[simp] theorem AnyWidthGadget.rotateN_succ
    (steps : ℕ) (gadget : AnyWidthGadget R d) :
    gadget.rotateN (steps + 1) = gadget.rotate.rotateN steps := by
  cases gadget
  rfl

/-- Iterated rotation keeps a gadget componentwise outer plane. -/
theorem AnyWidthGadget.rotateN_isComponentwiseOuterPlane
    (steps : ℕ) (gadget : AnyWidthGadget R d)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (gadget.rotateN steps).IsComponentwiseOuterPlane :=
  rotateExternalN_isComponentwiseOuterPlane
    steps gadget.2 hplanar

noncomputable abbrev OrderedGadgetAnyWidthRotationIterateMachine.gadgetEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :=
  anyWidthGadgetBitEncoding signatureEncoding
open OrderedGadgetAnyWidthRotationIterateMachine

noncomputable def rotateStep
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthGadget R d × Unit) (AnyWidthGadget R d)
      (prodBitEncoding (gadgetEncoding signatureEncoding)
        unitBitEncoding)
      (gadgetEncoding signatureEncoding) :=
  (anyWidthRotateProgramRawBacked signatureEncoding).comp
    (projectFirst (gadgetEncoding signatureEncoding)
      unitBitEncoding)

@[simp] theorem rotateStep_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : AnyWidthGadget R d) (marker : Unit) :
    (rotateStep signatureEncoding).run (gadget, marker) =
      gadget.rotate := by
  simp [rotateStep]

theorem fold_rotate
    (gadget : AnyWidthGadget R d) (markers : List Unit) :
    markers.foldl (fun state _ => state.rotate) gadget =
      gadget.rotateN markers.length := by
  induction markers generalizing gadget with
  | nil => simp
  | cons marker rest induction =>
      simp only [List.foldl_cons, List.length_cons]
      rw [AnyWidthGadget.rotateN_succ]
      exact induction gadget.rotate

theorem rotateStep_prefix_size
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    IntermediateStateSizeBound
      (gadgetEncoding signatureEncoding) unitBitEncoding
      (rotateStep signatureEncoding).run
      (monomialMajorant (2 * (1000 * 125001 ^ 3) + 2) 9) := by
  intro initial entries consumed remaining _hprefix
  let inputSize :=
    (inputEncoding (gadgetEncoding signatureEncoding)
      unitBitEncoding).size (initial, entries)
  have hinput :
      (gadgetEncoding signatureEncoding).size initial ≤ inputSize := by
    rw [show inputSize =
      2 * (gadgetEncoding signatureEncoding).size initial + 1 +
        (listBitEncoding unitBitEncoding).size entries by
          exact prodBitEncoding_size _ _ _]
    omega
  have hstate :
      stateAfter (rotateStep signatureEncoding).run
          initial consumed = initial.rotateN consumed.length := by
    change consumed.foldl
      (fun state marker => (rotateStep signatureEncoding).run
        (state, marker)) initial = _
    simp only [rotateStep_run]
    exact fold_rotate initial consumed
  have hsize := rotateExternalN_rawBacked_size_le
    signatureEncoding consumed.length initial.2
  calc
    (gadgetEncoding signatureEncoding).size
        (stateAfter (rotateStep signatureEncoding).run
          initial consumed) =
        (rawBackedBitEncoding signatureEncoding).size
          (initial.2.rotateExternalN consumed.length) := by
        rw [hstate]
        rfl
    _ ≤ (2 * (1000 * 125001 ^ 3) + 2) *
        ((gadgetEncoding signatureEncoding).size initial + 1) ^ 9 :=
      hsize
    _ ≤ (2 * (1000 * 125001 ^ 3) + 2) *
        (inputSize + 1) ^ 9 := by gcongr
    _ = (monomialMajorant
        (2 * (1000 * 125001 ^ 3) + 2) 9).eval inputSize := by
      rw [monomialMajorant_eval]

/-- One standard two-tape program rotates a typed planar gadget for every
unary-specified step count and every input-selected boundary width. -/
noncomputable def anyWidthRotateNProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthGadget R d × ℕ) (AnyWidthGadget R d)
      (prodBitEncoding (gadgetEncoding signatureEncoding)
        unaryNatBitEncoding)
      (gadgetEncoding signatureEncoding) := by
  let step := rotateStep signatureEncoding
  let loop := threadedListFold
    (gadgetEncoding signatureEncoding) unitBitEncoding step
    (2 * (1000 * 125001 ^ 3) + 2) 9
    (rotateStep_prefix_size signatureEncoding)
  let markers := unaryMarkers.mapSecond
    (gadgetEncoding signatureEncoding)
  exact (loop.comp markers).transport
    (fun input => input.1.rotateN input.2)
    (by
      rintro ⟨gadget, steps⟩
      simp only [loop, markers, Program.comp_run,
        Program.mapSecond_run, threadedListFold_run]
      change (List.replicate steps ()).foldl
          (fun state marker => step.run (state, marker)) gadget =
        gadget.rotateN steps
      simp only [step, rotateStep_run]
      rw [fold_rotate, List.length_replicate])

/-- The repeated rotation program prints the gadget rotated the given number of times. -/
@[simp] theorem anyWidthRotateNProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : AnyWidthGadget R d) (steps : ℕ) :
    (anyWidthRotateNProgramRawBacked signatureEncoding).run
        (gadget, steps) = gadget.rotateN steps :=
  rfl

end SymPlGH.Diagram.OrderedGadget
