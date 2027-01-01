module

public import SymPlGH.Paper.Section14PlusC1CupDataRot
public import SymPlGH.Paper.Section14PlusDiscKeyRotProg

/-!
# The path to the disc of the map of the form, as a program (Lemma 14.36)

The program `rotPathP` reads the symbolic data of the disc with the seams of a map of a rotated form
(`rotDataSInP`, on the node and the context of the record) and prints the path `rotPathOfS`; at a map of a rotated form
of a well-typed linear record of the target shape it prints `Record.rotPathData'` (`rotPathP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (PB TB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (flatMapWithProgram flatMapWithProgram_run entProgram entProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

variable {P : PlusData} {Cat : PlusCatalogue P}

section Path

variable {Z : Type} {eZ : BitEncoding Z}

/-- The steps of an inclusion, if present, as a program. -/
def inclPreP (o : Program Z (Option (SRotSide P)) eZ (optionBitEncoding (srotSideBits P))) :
    Program Z (List Step) eZ stepsBits :=
  ifProgram ((optionIsSome _).comp o) (constant _ _ [Step.compR, Step.tens_l]) (constant _ _ [])

theorem inclPreP_run (o : Program Z (Option (SRotSide P)) eZ (optionBitEncoding (srotSideBits P))) (z : Z) :
    (inclPreP o).run z = inclPre (o.run z) := by
  cases h : o.run z <;> simp [inclPreP, ifProgram_run, h, optionIsSome_run, constant_run, inclPre]

/-- The steps of a wrap and of the seam after it, as a program on a seam. -/
def seamWrapP : Program (SSeam P × Z) (List Step) (prodBitEncoding (SSeamB P) eZ) stepsBits :=
  let s := entProgram (eI := eZ) (SSeamB P)
  let a := inclPreP ((projectFirst _ _).comp s)
  let b := inclPreP ((projectSecond _ _).comp s)
  appP (constant _ _ wrapStepsR) (appP (appP (appP b b) a) a)

theorem seamWrapP_run (s : SSeam P) (z : Z) : (seamWrapP (eZ := eZ)).run (s, z) = wrapStepsR ++ seamPre s := by
  simp [seamWrapP, inclPreP_run, constant_run, seamPre, List.append_assoc]

/-- **The path to the disc of the map of the form from the symbolic data with the seams**, as a program. -/
def rotPathOfSP (d : Program Z (Option (SRotSide P) × Option (SRotSide P) × List (SSeam P) × List Item × List Item) eZ
    (RotDataSB P)) : Program Z (List Step) eZ stepsBits :=
  let a := inclPreP ((projectFirst _ _).comp d)
  let b := inclPreP ((projectFirst _ _).comp ((projectSecond _ _).comp d))
  let f := flatMapWithProgram ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp d)))
    seamWrapP
  appP (appP (appP (appP (appP (appP (constant _ _ [Step.compL]) a) b) f) (constant _ _ wrapStepsR)) b) a

theorem rotPathOfSP_run (d : Program Z (Option (SRotSide P) × Option (SRotSide P) × List (SSeam P) × List Item ×
    List Item) eZ (RotDataSB P)) (z : Z) : (rotPathOfSP d).run z = rotPathOfS (d.run z) := by
  simp [rotPathOfSP, inclPreP_run, seamWrapP_run, constant_run, rotPathOfS]

end Path

variable (CP : Cat.Programs) (cands : Bool → List Letter) {K : RecordKit} (isWire : Program Letter Bool PB BB)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (lens gapP : Program I (List ℕ) eI LNB)
  (legsP : Program I (List (Option (List Item × List Item))) eI LAccB)

/-- The input of the program of a node at `(x, i)`: the node `i` with no earlier tokens, in the context of the
record. -/
def keyNodeInP : Program (I × ℕ) (SIn P) (prodBitEncoding eI NB) (sinBits P) :=
  (((projectSecond eI NB).fanout (keyNodeAtP recP)).fanout (constant _ (listBitEncoding (tokPartsBits P)) [])).fanout
    ((keyCtxP recP lens gapP legsP).comp (projectFirst eI NB))

/-- **The path to the disc of the map of the form in the disc with the seams**, as a program on `(x, i)`. -/
def rotPathP : Program (I × ℕ) (Option (List Step)) (prodBitEncoding eI NB) (optionBitEncoding stepsBits) :=
  let d := (rotDataSInP CP cands isWire legP legOf hleg).comp (keyNodeInP recP lens gapP legsP)
  ifProgram ((optionIsSome _).comp d)
    ((optionSome stepsBits).comp (rotPathOfSP ((optionGetD (RotDataSB P) (none, none, [], [], [])).comp d)))
    (constant _ _ none)

open Classical in
theorem rotPathP_run (hW : ∀ a, isWire.run a = decide (∃ w, a = K.wire w)) (x : I) (i : ℕ) {tR tL j k : ℕ}
    (hE : (recP.run x).exprs[i]? = some (.rotMap tR tL j k))
    (hL : ∀ a, (legsP.run x).getD a none = (recP.run x).exprLegs K a)
    (hwt : (recP.run x).WellTyped K) (hlin : (recP.run x).ExprsLinear) (hs : ExprsTgtShape (recP.run x).exprs) :
    (rotPathP CP cands isWire legP legOf hleg recP lens gapP legsP).run (x, i) =
      Record.rotPathData' Cat K (recP.run x) (legOf (recP.run x)) cands i tR tL j k := by
  set y := (keyNodeInP recP lens gapP legsP).run (x, i) with hy
  have hyv : y = (((i, .rotMap tR tL j k), []), (keyCtxP recP lens gapP legsP).run x) := by
    simp only [hy, keyNodeInP, Program.fanout_run, projectSecond_run, keyNodeAtP_run _ _ _ hE, constant_run,
      Program.comp_run, projectFirst_run]
  have hlegs : ((keyCtxP recP lens gapP legsP).run x).legs = (recP.run x).exprLegs K := by
    funext a; exact hL a
  have hdata : (rotDataInP CP isWire legP legOf hleg).run y =
      rotMapData Cat (recP.run x).program (legOf (recP.run x)) K ((recP.run x).exprLegs K) tR tL j k i := by
    rw [hyv, rotDataInP_run CP isWire legP legOf hleg hW i tR tL j k [] _, hlegs]
    rfl
  have hd : (rotDataSInP CP cands isWire legP legOf hleg).run y =
      rotMapDataS2 Cat (recP.run x).program (legOf (recP.run x)) cands K ((recP.run x).exprLegs K) i tR tL j k := by
    rw [rotDataSInP, rotDataSP_run CP cands legP legOf hleg sxWs sxR sxI _ K ((recP.run x).exprLegs K) tR tL j k y
      (by rw [hdata, hyv]; rfl), hyv]
    rfl
  rw [rotPathData'_eq Cat K (legOf (recP.run x)) cands (recP.run x) hE hwt hlin hs]
  simp only [rotPathP, ifProgram_run, Program.comp_run, optionIsSome_run, ← hy, hd]
  rcases h : rotMapDataS2 Cat (recP.run x).program (legOf (recP.run x)) cands K ((recP.run x).exprLegs K) i tR tL j k
    with _ | d
  · simp [constant_run]
  · simp only [optionSome_run, rotPathOfSP_run, optionGetD_run, Program.comp_run, ← hy, hd, h]
    rfl

end SymPlGH.Paper.Section14Composite
