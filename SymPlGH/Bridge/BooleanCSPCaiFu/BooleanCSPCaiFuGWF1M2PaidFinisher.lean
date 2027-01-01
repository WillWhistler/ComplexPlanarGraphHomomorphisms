module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF1M2CircleFree
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Paid literal F₁/M₂ finisher choices at degree three

The three constant-length planar words are F₁, F₁M₂, F₁M₂².
The standard-TM2 program selects the original Fin 3 index and
retains the original fixed palette labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {K : Type} [Field K]

noncomputable section

abbrev BooleanCSPCaiFuGWF1M2PaidFinisher.RightCode (a b : K) :=
  PaletteLabelledOpenBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)
open BooleanCSPCaiFuGWF1M2PaidFinisher

abbrev BooleanCSPCaiFuGWF1M2PaidFinisher.LeftCode (a b : K) :=
  PaletteLabelledOpenBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true)

abbrev BooleanCSPCaiFuGWF1M2PaidFinisher.rightBits (a b : K) : BitEncoding (RightCode a b) :=
  paletteLabelledOpenBoundaryEncoding (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)

abbrev BooleanCSPCaiFuGWF1M2PaidFinisher.leftBits (a b : K) : BitEncoding (LeftCode a b) :=
  paletteLabelledOpenBoundaryEncoding (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true)

def m2ThreeActionProgram (a b : K) :
    Program (RightCode a b) (RightCode a b)
      (rightBits a b) (rightBits a b) :=
  let palette := guoWilliamsF2Palette a b
  let fixedBlock := PaletteLabelledOpenBoundary.ofBoundary (m2ThreeGrouped a b)
  let blockBits := paletteLabelledOpenBoundaryEncoding palette ![false,false,true,true]
  (PaletteLabelledOpenBoundary.applyLastPairProgram palette false false).comp
    ((Program.identity (rightBits a b)).fanout
      (constant (rightBits a b) blockBits fixedBlock))

private theorem m2ThreeActionProgram_exact (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false)) :
    (m2ThreeActionProgram a b).run (PaletteLabelledOpenBoundary.ofBoundary source) =
      PaletteLabelledOpenBoundary.ofBoundary
        (guoWilliamsM2ThreeBoundaryAction a b source) :=
  PaletteLabelledOpenBoundary.applyLastPairProgram_ofBoundary source
    (m2ThreeGrouped a b)

def f1ActionProgram (a b : K) :
    Program (RightCode a b) (LeftCode a b)
      (rightBits a b) (leftBits a b) :=
  let palette := guoWilliamsF2Palette a b
  let fixedBlock := PaletteLabelledOpenBoundary.ofBoundary
    (guoWilliamsF2ThreeForPair a b)
  let blockBits := paletteLabelledOpenBoundaryEncoding palette ![true,true,true,true]
  (PaletteLabelledOpenBoundary.applyLastPairProgram palette false true).comp
    ((Program.identity (rightBits a b)).fanout
      (constant (rightBits a b) blockBits fixedBlock))

private theorem f1ActionProgram_exact (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false)) :
    (f1ActionProgram a b).run (PaletteLabelledOpenBoundary.ofBoundary source) =
      PaletteLabelledOpenBoundary.ofBoundary
        (guoWilliamsF2ThreeBoundaryAction a b source) :=
  PaletteLabelledOpenBoundary.applyLastPairProgram_ofBoundary source
    (guoWilliamsF2ThreeForPair a b)

def f1m2ThreeListProgram (a b : K) :
    Program (RightCode a b) (List (LeftCode a b))
      (rightBits a b) (listBitEncoding (leftBits a b)) :=
  let F := f1ActionProgram a b
  let M := m2ThreeActionProgram a b
  listFixedPrograms (rightBits a b) (leftBits a b)
    [F, F.comp M, F.comp (M.comp M)]

/-- A single paid three-way choice from the actual F₁/M₂ words. -/
def guoWilliamsF1M2ThreeFinisherProgram (a b : K) :
    Program (ℕ × RightCode a b) (LeftCode a b)
      (prodBitEncoding natBitEncoding (rightBits a b))
      (leftBits a b) :=
  let source := guoWilliamsF2GeneratorBoundary a b
  let fallback := PaletteLabelledOpenBoundary.ofBoundary
    (guoWilliamsF1M2ThreeFinishedBoundary a b 0 source)
  let label := projectFirst natBitEncoding (rightBits a b)
  let code := projectSecond natBitEncoding (rightBits a b)
  (selectFramedListGetD (leftBits a b) fallback).comp
    (label.fanout ((f1m2ThreeListProgram a b).comp code))

/-- The finisher program returns the degree-three `F₁`/`M₂` finished boundary selected by the
    label. -/
theorem guoWilliamsF1M2ThreeFinisherProgram_exact (a b : K)
    (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false)) :
    (guoWilliamsF1M2ThreeFinisherProgram a b).run
      (label.val, PaletteLabelledOpenBoundary.ofBoundary source) =
        PaletteLabelledOpenBoundary.ofBoundary
          (guoWilliamsF1M2ThreeFinishedBoundary a b label source) := by
  unfold guoWilliamsF1M2ThreeFinisherProgram f1m2ThreeListProgram
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, selectFramedListGetD_run, listFixedPrograms_run,
    List.map_cons, List.map_nil, m2ThreeActionProgram_exact,
    f1ActionProgram_exact]
  fin_cases label <;> rfl

end

end SymPlGH.Bridge
