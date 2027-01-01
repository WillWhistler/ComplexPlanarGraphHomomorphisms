module

public import SymPlGH.Geometry.PlaneTreeTables
public import SymPlGH.Problem.Components
public import SymPlGH.Problem.ComputedRotationTableProgram
public import SymPlGH.Source.Numeric.NumericOrbitTourProgram
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListMap
public import PlanarHom.ListCodecMachines
public import PlanarHom.ListMapMachines
public import PlanarHom.PairProjectionMachines

/-!
# Programs for the plane tree code

Lemma 17.22.

Costed programs of the structured interface for the pieces of `treeCodeOf`: the mixed code of
a public plane graph (`publicMixedCodeProgram`), the sources and targets of its edge
occurrences (`mixedSourcesProgram`, `mixedTargetsProgram`), the mate of a dart
(`mateProgram`), the contour table (`contourTableNProgram`), the step at a position of the walk
(`stepClient`) and the whole code from the number lists (`treeCodeProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Geometry

open SymPlGH.Complexity.Structured SymPlGH.Source
open PlanarHom.Complexity (MixedCode FP)
open PlanarCounting.Statement SymPlGH.GHStatement

abbrev N_planeTreePrograms := natBitEncoding
abbrev B_planeTreePrograms := boolBitEncoding
abbrev LN_planeTreePrograms := listBitEncoding natBitEncoding
abbrev PlaneTreePrograms.LB := listBitEncoding boolBitEncoding
open PlaneTreePrograms
abbrev NN_planeTreePrograms := prodBitEncoding natBitEncoding natBitEncoding

/-- The mixed code of a public plane graph. -/
def publicMixedCodeProgram :
    Program PlaneGraphInput MixedCode publicInputBits.toFinEncoding
      MixedCode.encoding.toFinEncoding := by
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hgraph : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput MixedCode.encoding.encode
      (fun input : PlaneGraphInput => input.val.toPlanarHomMixedCode)) := by
    obtain ⟨machine⟩ := GraphCode.toPlanarHomMixedCode_polytime
    refine ⟨{ machine with outputsFun := ?_ }⟩
    intro input
    simpa only [encodePlaneGraphInput, id_eq] using machine.outputsFun input.val
  have hsource := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses hunbit hgraph
  have hpoly : SymPlGH.Complexity.PolytimeComputable publicInputBits.toFinEncoding
      MixedCode.encoding.toFinEncoding (fun input : PlaneGraphInput => input.val.toPlanarHomMixedCode) :=
    hsource
  exact Program.ofPolytime _ _ _ hpoly

/-- The mixed code program returns the mixed code of the input. -/
@[simp] theorem publicMixedCodeProgram_run (input : PlaneGraphInput) :
    publicMixedCodeProgram.run input = input.val.toPlanarHomMixedCode := rfl

theorem natRow_local (function : MixedCode → List ℕ)
    (hsource : FP MixedCode.encoding PlanarHom.Complexity.BitEncoding.nat.list function) :
    SymPlGH.Complexity.PolytimeComputable MixedCode.encoding.toFinEncoding LN_planeTreePrograms function := by
  have hlocal := hsource.comp (PlanarHom.LocalListRecode.fp_recode PlanarHom.Complexity.BitEncoding.nat)
  exact hlocal

/-- The sources of the edge occurrences of a mixed code. -/
def mixedSourcesProgram : Program MixedCode (List ℕ) MixedCode.encoding.toFinEncoding LN_planeTreePrograms :=
  Program.ofPolytime _ _ (fun g => g.edges.map Prod.fst) (natRow_local _ (by
    have h := PlanarHom.Complexity.MixedCode.fp_edges.comp
      (PlanarHom.ListMapMachines.fp_map _ _ Prod.fst
        (PlanarHom.Complexity.PairProjectionMachines.fp_fst _ _))
    exact h))

/-- The sources program lists the sources of the edges. -/
@[simp] theorem mixedSourcesProgram_run (g : MixedCode) :
    mixedSourcesProgram.run g = g.edges.map Prod.fst := rfl

/-- The targets of the edge occurrences of a mixed code. -/
def mixedTargetsProgram : Program MixedCode (List ℕ) MixedCode.encoding.toFinEncoding LN_planeTreePrograms :=
  Program.ofPolytime _ _ (fun g => g.edges.map fun e => e.2.1) (natRow_local _ (by
    have h := PlanarHom.Complexity.MixedCode.fp_edges.comp
      (PlanarHom.ListMapMachines.fp_map _ _ (fun e : ℕ × (ℕ × ℕ) => e.2.1)
        ((PlanarHom.Complexity.PairProjectionMachines.fp_snd _ _).comp
          (PlanarHom.Complexity.PairProjectionMachines.fp_fst _ _)))
    exact h))

/-- The targets program lists the targets of the edges. -/
@[simp] theorem mixedTargetsProgram_run (g : MixedCode) :
    mixedTargetsProgram.run g = g.edges.map fun e => e.2.1 := rfl

/-- The mate of a dart. -/
def mateProgram : Program ℕ ℕ N_planeTreePrograms N_planeTreePrograms :=
  (selectByBool N_planeTreePrograms).comp (parity.fanout
    ((subtract.comp ((Program.identity N_planeTreePrograms).fanout (constant N_planeTreePrograms N_planeTreePrograms 1))).fanout successor))

/-- `mateProgram` computes `mateN`. -/
@[simp] theorem mateProgram_run (d : ℕ) : mateProgram.run d = mateN d := by
  simp [mateProgram, mateN]

abbrev PlaneTreePrograms.CE := prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding
  (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)))

/-- One entry of the contour table. -/
def contourTableClient : Program ((List Bool × List ℕ) × (ℕ × ℕ)) ℕ
    (prodBitEncoding (prodBitEncoding LB LN_planeTreePrograms) NN_planeTreePrograms) N_planeTreePrograms := by
  let ctx := projectFirst (prodBitEncoding LB LN_planeTreePrograms) NN_planeTreePrograms
  let entry := projectSecond (prodBitEncoding LB LN_planeTreePrograms) NN_planeTreePrograms
  let d := (projectFirst N_planeTreePrograms N_planeTreePrograms).comp entry
  let flags := (projectFirst LB LN_planeTreePrograms).comp ctx
  let rot := (projectSecond LB LN_planeTreePrograms).comp ctx
  let isTree := (selectFramedListGetD B_planeTreePrograms false).comp (d.fanout flags)
  let a := (selectFramedListGetD N_planeTreePrograms 0).comp ((mateProgram.comp d).fanout rot)
  let b := (selectFramedListGetD N_planeTreePrograms 0).comp (d.fanout rot)
  exact (selectByBool N_planeTreePrograms).comp (isTree.fanout (a.fanout b))

/-- The contour table client reads the rotation at the mate of `d` when `d` is flagged, and at `d`
    otherwise. -/
theorem contourTableClient_run (flags : List Bool) (rot : List ℕ) (d v : ℕ) :
    contourTableClient.run ((flags, rot), (d, v)) =
      if flags.getD d false then rot.getD (mateN d) 0 else rot.getD d 0 := by
  simp [contourTableClient, List.getD_eq_getElem?_getD]

/-- **The contour table** of the tree flags and the rotation table. -/
def contourTableNProgram : Program (List Bool × List ℕ) (List ℕ) (prodBitEncoding LB LN_planeTreePrograms) LN_planeTreePrograms :=
  (retainedWordRow contourTableClient).comp ((Program.identity (prodBitEncoding LB LN_planeTreePrograms)).fanout
    ((enumerateFramedList N_planeTreePrograms).comp (projectSecond LB LN_planeTreePrograms)))

/-- `contourTableNProgram` computes `contourTableN`. -/
@[simp] theorem contourTableNProgram_run (flags : List Bool) (rot : List ℕ) :
    contourTableNProgram.run (flags, rot) = contourTableN flags rot := by
  simp only [contourTableNProgram, Program.comp_run, Program.fanout_run, retainedWordRow_run,
    enumerateFramedList_run, projectSecond_run, Program.identity_run]
  apply List.ext_getElem (by simp [contourTableN])
  intro i h1 h2
  simp [contourTableN, contourTableClient_run]

/-- The step at one position of the walk. -/
def stepClient : Program ((List Bool × List ℕ) × (ℕ × ℕ)) (ℕ × ℕ)
    (prodBitEncoding (prodBitEncoding LB LN_planeTreePrograms) NN_planeTreePrograms) NN_planeTreePrograms := by
  let ctx := projectFirst (prodBitEncoding LB LN_planeTreePrograms) NN_planeTreePrograms
  let entry := projectSecond (prodBitEncoding LB LN_planeTreePrograms) NN_planeTreePrograms
  let k := (projectFirst N_planeTreePrograms N_planeTreePrograms).comp entry
  let x := (projectSecond N_planeTreePrograms N_planeTreePrograms).comp entry
  let flags := (projectFirst LB LN_planeTreePrograms).comp ctx
  let walk := (projectSecond LB LN_planeTreePrograms).comp ctx
  let isTree := (selectFramedListGetD B_planeTreePrograms false).comp (x.fanout flags)
  let idx := (firstIndexFramedList N_planeTreePrograms).comp ((mateProgram.comp x).fanout walk)
  let seen := lessThan.comp (idx.fanout k)
  let e := divTwo.comp x
  let up := constant (prodBitEncoding (prodBitEncoding LB LN_planeTreePrograms) NN_planeTreePrograms) NN_planeTreePrograms (1, 0)
  let down := (constant (prodBitEncoding (prodBitEncoding LB LN_planeTreePrograms) NN_planeTreePrograms) N_planeTreePrograms 0).fanout e
  let leg := (constant (prodBitEncoding (prodBitEncoding LB LN_planeTreePrograms) NN_planeTreePrograms) N_planeTreePrograms 2).fanout e
  exact (selectByBool NN_planeTreePrograms).comp
    (isTree.fanout (((selectByBool NN_planeTreePrograms).comp (seen.fanout (up.fanout down))).fanout leg))

/-- The step client program computes one step of the tree walk. -/
theorem stepClient_run (flags : List Bool) (walk : List ℕ) (k x : ℕ) :
    stepClient.run ((flags, walk), (k, x)) = stepAt flags walk k x := by
  simp only [stepClient, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, selectFramedListGetD_run, firstIndexFramedList_run, mateProgram_run,
    lessThan_run, divTwo_run, constant_run, selectByBool_run, stepAt,
    List.getD_eq_getElem?_getD]
  cases (flags[x]?.getD false) <;> by_cases h : walk.idxOf (mateN x) < k <;> simp [h]

/-- **The steps of the walk.** -/
def stepsProgram : Program (List Bool × List ℕ) (List (ℕ × ℕ)) (prodBitEncoding LB LN_planeTreePrograms)
    (listBitEncoding NN_planeTreePrograms) :=
  (retainedWordRow stepClient).comp ((Program.identity (prodBitEncoding LB LN_planeTreePrograms)).fanout
    ((enumerateFramedList N_planeTreePrograms).comp (projectSecond LB LN_planeTreePrograms)))

/-- The steps program computes the step at each walk position. -/
@[simp] theorem stepsProgram_run (flags : List Bool) (walk : List ℕ) :
    stepsProgram.run (flags, walk) = walk.mapIdx (fun k x => stepAt flags walk k x) := by
  simp only [stepsProgram, Program.comp_run, Program.fanout_run, retainedWordRow_run,
    enumerateFramedList_run, projectSecond_run, Program.identity_run]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [stepClient_run]

/-- **The plane tree code from number lists** (`treeCodeOf`). -/
def treeCodeProgram : Program ((List ℕ × List ℕ) × (List ℕ × ContourCode)) PlaneTreeCode
    (prodBitEncoding (prodBitEncoding LN_planeTreePrograms LN_planeTreePrograms) (prodBitEncoding LN_planeTreePrograms contourCodeBits))
    planeTreeCodeBits := by
  let I := prodBitEncoding (prodBitEncoding LN_planeTreePrograms LN_planeTreePrograms) (prodBitEncoding LN_planeTreePrograms contourCodeBits)
  let lists := projectFirst (prodBitEncoding LN_planeTreePrograms LN_planeTreePrograms) (prodBitEncoding LN_planeTreePrograms contourCodeBits)
  let rest := projectSecond (prodBitEncoding LN_planeTreePrograms LN_planeTreePrograms) (prodBitEncoding LN_planeTreePrograms contourCodeBits)
  let srcs := (projectFirst LN_planeTreePrograms LN_planeTreePrograms).comp lists
  let dsts := (projectSecond LN_planeTreePrograms LN_planeTreePrograms).comp lists
  let rot := (projectFirst LN_planeTreePrograms contourCodeBits).comp rest
  let cc := (projectSecond LN_planeTreePrograms contourCodeBits).comp rest
  let flags := (projectFirst LB (listBitEncoding CE)).comp cc
  let comps := (projectSecond LB (listBitEncoding CE)).comp cc
  let head := (selectFramedListGetD CE (0, 0, [], [])).comp ((constant I N_planeTreePrograms 0).fanout comps)
  let r := (projectFirst N_planeTreePrograms (prodBitEncoding N_planeTreePrograms (prodBitEncoding LN_planeTreePrograms LN_planeTreePrograms))).comp head
  let capsRaw := (projectFirst LN_planeTreePrograms LN_planeTreePrograms).comp ((projectSecond N_planeTreePrograms (prodBitEncoding LN_planeTreePrograms LN_planeTreePrograms)).comp
    ((projectSecond N_planeTreePrograms (prodBitEncoding N_planeTreePrograms (prodBitEncoding LN_planeTreePrograms LN_planeTreePrograms))).comp head))
  let caps := (mapFramedList divTwo).comp capsRaw
  let table := contourTableNProgram.comp (flags.fanout rot)
  let walk := numericOrbitTourProgram.comp (table.fanout r)
  let steps := stepsProgram.comp (flags.fanout walk)
  let half := divTwo.comp r
  let rootV := (selectByBool N_planeTreePrograms).comp ((parity.comp r).fanout
    (((selectFramedListGetD N_planeTreePrograms 0).comp (half.fanout srcs)).fanout
      ((selectFramedListGetD N_planeTreePrograms 0).comp (half.fanout dsts))))
  exact ((constant I B_planeTreePrograms false).fanout rootV).fanout (steps.fanout caps)

/-- The tree code program computes the tree code from the contour. -/
@[simp] theorem treeCodeProgram_run (srcs dsts rot : List ℕ) (cc : ContourCode) :
    treeCodeProgram.run ((srcs, dsts), (rot, cc)) = treeCodeOf srcs dsts rot cc := by
  have hh : ∀ l : List (ℕ × ℕ × List ℕ × List ℕ),
      l[0]?.getD (0, 0, [], []) = l.headD (0, 0, [], []) := by
    intro l; cases l <;> rfl
  simp only [treeCodeProgram, contourCodeBits, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run]
  simp [treeCodeOf, List.getD_eq_getElem?_getD, hh]

end SymPlGH.Geometry
