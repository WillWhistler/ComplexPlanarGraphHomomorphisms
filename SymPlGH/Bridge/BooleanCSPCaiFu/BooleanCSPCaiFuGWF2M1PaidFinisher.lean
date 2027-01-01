module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF2M1FinishedBoundary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWM1ActualBoundary
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveRightStarterLabelProgram
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Paid literal F₂ M₁^j finisher codes

For each specified degree k=3,4, the three fixed programs return the
actual planar left boundary for j=0,1,2. The program keeps every
original palette label and uses the physical two-port pair-action word
machine at each step. The selector receives the original Fin 3 label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {K : Type} [Field K]

noncomputable section

abbrev F2M1RightCode (a b : K) :=
  PaletteLabelledOpenBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)

abbrev F2M1LeftCode (a b : K) :=
  PaletteLabelledOpenBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true)

abbrev f2m1RightBits (a b : K) : BitEncoding (F2M1RightCode a b) :=
  paletteLabelledOpenBoundaryEncoding (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)

abbrev f2m1LeftBits (a b : K) : BitEncoding (F2M1LeftCode a b) :=
  paletteLabelledOpenBoundaryEncoding (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true)

def m1ThreeActionProgram (a b : K) :
    Program (F2M1RightCode a b) (F2M1RightCode a b)
      (f2m1RightBits a b) (f2m1RightBits a b) :=
  let palette := guoWilliamsF2Palette a b
  let fixedBlock := PaletteLabelledOpenBoundary.ofBoundary (guoWilliamsM1ThreeGrouped a b)
  let blockBits := paletteLabelledOpenBoundaryEncoding palette ![false,false,true,true]
  (PaletteLabelledOpenBoundary.applyLastPairProgram palette false false).comp
    ((Program.identity (f2m1RightBits a b)).fanout
      (constant (f2m1RightBits a b) blockBits fixedBlock))

def m1FourActionProgram (a b : K) :
    Program (F2M1RightCode a b) (F2M1RightCode a b)
      (f2m1RightBits a b) (f2m1RightBits a b) :=
  let palette := guoWilliamsF2Palette a b
  let fixedBlock := PaletteLabelledOpenBoundary.ofBoundary (guoWilliamsM1FourGrouped a b)
  let blockBits := paletteLabelledOpenBoundaryEncoding palette ![false,false,true,true]
  (PaletteLabelledOpenBoundary.applyLastPairProgram palette false false).comp
    ((Program.identity (f2m1RightBits a b)).fanout
      (constant (f2m1RightBits a b) blockBits fixedBlock))

private theorem m1FourActionProgram_exact (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)) :
    (m1FourActionProgram a b).run (PaletteLabelledOpenBoundary.ofBoundary source) =
      PaletteLabelledOpenBoundary.ofBoundary
        (guoWilliamsM1FourBoundaryAction a b source) :=
  PaletteLabelledOpenBoundary.applyLastPairProgram_ofBoundary source
    (guoWilliamsM1FourGrouped a b)

def f2ThreeActionProgram (a b : K) :
    Program (F2M1RightCode a b) (F2M1LeftCode a b)
      (f2m1RightBits a b) (f2m1LeftBits a b) :=
  let palette := guoWilliamsF2Palette a b
  let fixedBlock := PaletteLabelledOpenBoundary.ofBoundary (guoWilliamsF2ThreeForPair a b)
  let blockBits := paletteLabelledOpenBoundaryEncoding palette ![true,true,true,true]
  (PaletteLabelledOpenBoundary.applyLastPairProgram palette false true).comp
    ((Program.identity (f2m1RightBits a b)).fanout
      (constant (f2m1RightBits a b) blockBits fixedBlock))

def f2FourActionProgram (a b : K) :
    Program (F2M1RightCode a b) (F2M1LeftCode a b)
      (f2m1RightBits a b) (f2m1LeftBits a b) :=
  let palette := guoWilliamsF2Palette a b
  let fixedBlock := PaletteLabelledOpenBoundary.ofBoundary (guoWilliamsF2FourForPair a b)
  let blockBits := paletteLabelledOpenBoundaryEncoding palette ![true,true,true,true]
  (PaletteLabelledOpenBoundary.applyLastPairProgram palette false true).comp
    ((Program.identity (f2m1RightBits a b)).fanout
      (constant (f2m1RightBits a b) blockBits fixedBlock))

private theorem f2FourActionProgram_exact (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)) :
    (f2FourActionProgram a b).run (PaletteLabelledOpenBoundary.ofBoundary source) =
      PaletteLabelledOpenBoundary.ofBoundary
        (guoWilliamsF2FourBoundaryAction a b source) :=
  PaletteLabelledOpenBoundary.applyLastPairProgram_ofBoundary source
    (guoWilliamsF2FourForPair a b)

def f2m1ThreeListProgram (a b : K) :
    Program (F2M1RightCode a b) (List (F2M1LeftCode a b))
      (f2m1RightBits a b) (listBitEncoding (f2m1LeftBits a b)) :=
  let F := f2ThreeActionProgram a b
  let M := m1ThreeActionProgram a b
  listFixedPrograms (f2m1RightBits a b) (f2m1LeftBits a b)
    [F, F.comp M, F.comp (M.comp M)]

def f2m1FourListProgram (a b : K) :
    Program (F2M1RightCode a b) (List (F2M1LeftCode a b))
      (f2m1RightBits a b) (listBitEncoding (f2m1LeftBits a b)) :=
  let F := f2FourActionProgram a b
  let M := m1FourActionProgram a b
  listFixedPrograms (f2m1RightBits a b) (f2m1LeftBits a b)
    [F, F.comp M, F.comp (M.comp M)]

/-- Degree-three paid selector for literal F₂, F₂M₁, F₂M₁² words. -/
def guoWilliamsF2M1ThreeFinisherProgram (a b : K) :
    Program (ℕ × F2M1RightCode a b) (F2M1LeftCode a b)
      (prodBitEncoding natBitEncoding (f2m1RightBits a b))
      (f2m1LeftBits a b) :=
  let source := guoWilliamsF2GeneratorBoundary a b
  let fallback := PaletteLabelledOpenBoundary.ofBoundary
    (guoWilliamsF2M1ThreeFinishedBoundary a b 0 source)
  let label := projectFirst natBitEncoding (f2m1RightBits a b)
  let code := projectSecond natBitEncoding (f2m1RightBits a b)
  (selectFramedListGetD (f2m1LeftBits a b) fallback).comp
    (label.fanout ((f2m1ThreeListProgram a b).comp code))

/-- Degree-four paid selector for literal F₂, F₂M₁, F₂M₁² words. -/
def guoWilliamsF2M1FourFinisherProgram (a b : K) :
    Program (ℕ × F2M1RightCode a b) (F2M1LeftCode a b)
      (prodBitEncoding natBitEncoding (f2m1RightBits a b))
      (f2m1LeftBits a b) :=
  let source := guoWilliamsF2GeneratorBoundary a b
  let fallback := PaletteLabelledOpenBoundary.ofBoundary
    (guoWilliamsF2M1FourFinishedBoundary a b 0 source)
  let label := projectFirst natBitEncoding (f2m1RightBits a b)
  let code := projectSecond natBitEncoding (f2m1RightBits a b)
  (selectFramedListGetD (f2m1LeftBits a b) fallback).comp
    (label.fanout ((f2m1FourListProgram a b).comp code))

/-- The degree-four finisher program writes the finished boundary. -/
theorem guoWilliamsF2M1FourFinisherProgram_exact (a b : K) (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)) :
    (guoWilliamsF2M1FourFinisherProgram a b).run
      (label.val, PaletteLabelledOpenBoundary.ofBoundary source) =
        PaletteLabelledOpenBoundary.ofBoundary
          (guoWilliamsF2M1FourFinishedBoundary a b label source) := by
  unfold guoWilliamsF2M1FourFinisherProgram f2m1FourListProgram
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    selectFramedListGetD_run, listFixedPrograms_run, List.map_cons, List.map_nil,
    m1FourActionProgram_exact, f2FourActionProgram_exact]
  fin_cases label <;> rfl

end

end SymPlGH.Bridge
