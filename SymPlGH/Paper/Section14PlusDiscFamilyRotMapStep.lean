module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapAsm
public import SymPlGH.Paper.Section14PlusDiscFamilyCtx

/-!
# The program of the map of a rotated form (Lemma 14.36)

The program of a node `.rotMap tR tL j k` (`rotMapStepP`): it reads the tokens of the disc of the map `j` of the form
from the tokens of the earlier nodes, the data of the disc from the context (`rotDataP`), and prints the tokens of the
disc and of its construction (`rotDiscTP`, `bodyOneP`). It meets the specification of the program of a node
(`rotMapStepP_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run WInfo wIsB windowsOf
  windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData} {Cat : PlusCatalogue P}

/-! ## The front of a disc from its tokens -/

/-- The token read where there is none. -/
def dfltTok : DTok P := (0, [], none, [], 0)

/-- **The first token of a symbolic disc carries the length of its spelled front.** -/
theorem stoks_front (ws : WordProgram) (Δ : SDisc P) : ((Disc.stoks Cat ws Δ).getD 0 dfltTok).2.2.2.2 = sFrontLen Cat ws Δ := by
  cases Δ with
  | «local» p l b => cases l <;> simp [Disc.stoks, sFrontLen]
  | wrap p X chi d => simp [Disc.stoks]
  | bend X => simp [Disc.stoks]
  | pairing d L Y R a => simp [Disc.stoks, sFrontLen]
  | bendFront p d X => simp [Disc.stoks]

/-! ## The input of the program of a node -/

/-- The address of the node. -/
abbrev sxI : Program (SIn P) ℕ (sinBits P) NB :=
  (projectFirst NB enodeBits).comp ((projectFirst _ _).comp (projectFirst _ sctxBits))

/-- The node. -/
abbrev sxE : Program (SIn P) ENode (sinBits P) enodeBits :=
  (projectSecond NB enodeBits).comp ((projectFirst _ _).comp (projectFirst _ sctxBits))

/-- The tokens of the earlier nodes. -/
abbrev sxSL : Program (SIn P) (List (TokParts P)) (sinBits P) (listBitEncoding (tokPartsBits P)) :=
  (projectSecond _ _).comp (projectFirst _ sctxBits)

/-- The record. -/
abbrev sxR : Program (SIn P) Record (sinBits P) recordData := (projectFirst recordData _).comp (projectSecond _ sctxBits)

/-- The items of the nodes. -/
abbrev sxLegs : Program (SIn P) (List (Option (List Item × List Item))) (sinBits P) LAccB :=
  (projectFirst LAccB _).comp ((projectSecond recordData _).comp (projectSecond _ sctxBits))

/-- The lengths of the words of the program of the expansion. -/
abbrev sxPLens : Program (SIn P) (List ℕ) (sinBits P) LNB :=
  (projectSecond LNB LNB).comp ((projectSecond LAccB _).comp ((projectSecond recordData _).comp (projectSecond _ sctxBits)))

/-- The program of the record. -/
abbrev sxWs : Program (SIn P) WordProgram (sinBits P) programBits := programP sxR

/-- The windows of one letter of the words of the program. -/
abbrev sxWins : Program (SIn P) (List WInfo) (sinBits P) wIsB := (windowsProgram 1).comp sxWs

/-- The lengths of the words of the program. -/
abbrev sxLens : Program (SIn P) (List ℕ) (sinBits P) LNB := wordLensProgram.comp sxWs

/-! ## The program -/

section Step

variable (CP : Cat.Programs) {K : RecordKit} (isWire : Program Letter Bool PB BB)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)

/-- The tokens of the disc of the map of the form, if any. -/
def dJToksP : Program (SIn P) (Option (List (DTok P))) (sinBits P) (optionBitEncoding (dtoksBits P)) :=
  (projectFirst _ _).comp (getDP (numP sxE 2) sxSL (none, none, none))

/-- The data of the disc. -/
def rotDataInP : Program (SIn P) (Option (Option (SRotSide P) × Option (SRotSide P) × List Item × List Item)) (sinBits P)
    (optionBitEncoding (RotDataB P)) :=
  rotDataP CP isWire legP legOf hleg sxWs sxR sxI sxWins sxLens sxLegs (numP sxE 0) (numP sxE 1) (numP sxE 2) (numP sxE 3)

/-- The data of the disc, or none. -/
abbrev dataOr : Program (SIn P) (Option (SRotSide P) × Option (SRotSide P) × List Item × List Item) (sinBits P) (RotDataB P) :=
  (optionGetD (RotDataB P) (none, none, [], [])).comp (rotDataInP CP isWire legP legOf hleg)

/-- The tokens of the disc of the map of the form with the length of its front. -/
def dJTdP : Program (SIn P) (TD P) (sinBits P) (TDB P) :=
  let t := (optionGetD (dtoksBits P) []).comp (dJToksP (P := P))
  t.fanout ((projectSecond (listBitEncoding compressBits) NB).comp
    ((projectSecond (optionBitEncoding (spieceBits P)) _).comp ((projectSecond (listBitEncoding swBits) _).comp
      ((projectSecond NB _).comp (getDP (natProgram 0) t (dfltTok (P := P)))))))

/-- The tokens of the disc of the map of a rotated form. -/
def rotToksP : Program (SIn P) (List (DTok P)) (sinBits P) (dtoksBits P) :=
  (projectFirst (dtoksBits P) NB).comp (rotDiscTP CP sxWs sxPLens
    ((projectFirst _ _).comp (dataOr CP isWire legP legOf hleg))
    ((projectFirst _ _).comp ((projectSecond _ _).comp (dataOr CP isWire legP legOf hleg)))
    ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (dataOr CP isWire legP legOf hleg))))
    ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (dataOr CP isWire legP legOf hleg))))
    (dJTdP (P := P)))

/-- **The program of the map of a rotated form.** -/
def rotMapStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  ifProgram (andP ((optionIsSome _).comp (rotDataInP CP isWire legP legOf hleg)) ((optionIsSome _).comp (dJToksP (P := P))))
    (((optionSome _).comp (rotToksP CP isWire legP legOf hleg)).fanout
      (((optionSome _).comp (bodyOneP (rotToksP CP isWire legP legOf hleg))).fanout (constant _ _ none)))
    (constant _ (tokPartsBits P) (none, none, none))

theorem getD_map_toks (ws : WordProgram) (sl : List (SNodeParts P)) (j : ℕ) :
    (sl.map (SNodeParts.toks Cat ws)).getD j (none, none, none) = (sl.getD j sNone).toks Cat ws := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases sl[j]? <;> rfl

open Classical in
/-- **The program of the map of a rotated form meets the specification of the program of a node.** -/
theorem rotMapStepP_spec (hW : ∀ a, isWire.run a = decide (∃ w, a = K.wire w)) (c : SDiscCtx) (sl : List (SNodeParts P))
    (i tR tL j k : ℕ) (hc : c.Sound Cat) :
    (rotMapStepP CP isWire legP legOf hleg).run (((i, .rotMap tR tL j k), sl.map (SNodeParts.toks Cat c.1.program)), c) =
      (sRotMapParts Cat K c.1.program (legOf c.1) c.legs c.2.2.1 (fun j => sl.getD j sNone) i tR tL j k).toks Cat
        c.1.program := by
  set x : SIn P := (((i, .rotMap tR tL j k), sl.map (SNodeParts.toks Cat c.1.program)), c) with hx
  have hws : sxWs.run x = c.1.program := rfl
  have hdata : (rotDataInP CP isWire legP legOf hleg).run x =
      rotMapData Cat c.1.program (legOf c.1) K c.legs tR tL j k i := by
    rw [rotDataInP, rotDataP_run CP isWire legP legOf hleg _ _ _ _ _ _ _ _ _ _ hW x
      (by simp [hx, windowsProgram_run]) (by simp [hx, wordLensProgram_run])]
    exact rotMapDataE_eq (legOf c.1) CP K c.legs tR tL j k i
  have hdJ : (dJToksP (P := P)).run x = ((sl.getD j sNone).disc).map (Disc.stoks Cat c.1.program) := by
    simp only [dJToksP, Program.comp_run, getDP_run, numP_run, hx, ENode.fields, List.getD_cons_succ,
      List.getD_cons_zero, projectFirst_run, projectSecond_run]
    rw [getD_map_toks]; rfl
  have hpl : sxPLens.run x = wordLens (Cat.plusProgram (sxWs.run x)) := hc
  unfold sRotMapParts
  rw [sRotMapDisc_eq]
  rcases hd : (sl.getD j sNone).disc with _ | Δ
  · have hn : (dJToksP (P := P)).run x = none := by rw [hdJ, hd]; rfl
    simp [rotMapStepP, ifProgram_run, hn, constant_run, SNodeParts.toks, sNone]
  · rcases hr : rotMapData Cat c.1.program (legOf c.1) K c.legs tR tL j k i with _ | d
    · simp [rotMapStepP, ifProgram_run, hdata, hr, constant_run, SNodeParts.toks, sNone]
    · have hs : (dJToksP (P := P)).run x = some (Disc.stoks Cat c.1.program Δ) := by rw [hdJ, hd]; rfl
      have htd : (dJTdP (P := P)).run x = tdOf Cat c.1.program Δ := by
        simp only [dJTdP, Program.fanout_run, Program.comp_run, hs, optionGetD_run, getDP_run, natProgram_run,
          projectSecond_run, tdOf]
        rw [← stoks_front c.1.program Δ]; rfl
      have htok : (rotToksP CP isWire legP legOf hleg).run x =
          Disc.stoks Cat c.1.program (sRotDisc Cat c.1.program d.1 d.2.1 d.2.2.1 d.2.2.2 Δ) := by
        have e := congrArg Prod.fst (tdOf_sRotDisc (Cat := Cat) (ws := c.1.program) d.1 d.2.1 d.2.2.1 d.2.2.2 Δ)
        simp only [tdOf] at e
        rw [e]
        simp only [rotToksP, Program.comp_run]
        rw [rotDiscTP_run CP sxWs sxPLens _ _ _ _ _ x hpl]
        simp only [Program.comp_run, optionGetD_run, hdata, hr, projectFirst_run, projectSecond_run, htd, hws]
        rfl
      simp only [rotMapStepP, ifProgram_run, andP_run, Program.comp_run, optionIsSome_run, hdata, hr, hs,
        Option.isSome_some, Bool.and_self, if_true, Program.fanout_run, optionSome_run, constant_run, htok,
        Option.bind_some, Option.map_some, SNodeParts.toks, Option.map_none]
      rw [bodyOneP_run c.1.program (rotToksP CP isWire legP legOf hleg) x _ htok]

end Step

end SymPlGH.Paper.Section14Record
