module

public import SymPlGH.Paper.Section14PlusC1BandKeys

/-!
# The rows of the cups of the bends and of the wraps by one band of a node, as a program (Lemma 14.36)

The program of a node (`bandNodeP`) chooses the rule of its kind on the table of the keys of the rows of the earlier
nodes (`bandKK`, the rows as keys); at a kept node, where the data programs are right (`BandData`: those of the rows of
the cups in the local tensors and the letters before the blocks of a placed cup, `Record.placeStarts`) and the table
holds the rows of its children at the leaf zero, it prints the rows of the node at the leaf zero (`bandNodeP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run natPairP natPairP_run takeP takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run isNatProgram
  isNatProgram_run singleProgram singleProgram_run)

/-- **The rows of a node as keys**: those of its disc and those of its construction (C1). -/
def bandKK (R : List CupRow × List CupRow) : KK := (R.1.map (cupEncR 0), R.2.map (cupEncR 0))

theorem bandKK_shift (u : ℕ) (R : List CupRow × List CupRow) :
    bandKK (bandShift u R) = (shiftK u (bandKK R).1, shiftK u (bandKK R).2) := by
  simp only [bandKK, bandShift, shiftK_enc]

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The letters before the blocks of a placed cup of the node `p`.** -/
def Record.placeStarts (r : Record) (p : ℕ) : List ℕ :=
  (List.range (cupBlocks Cat r.program p (Record.gapPlan Cat K r)).length).map fun j =>
    (((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).take j).map List.length).sum

/-- The keys of a child in the table are its rows at the leaf zero; none for a later node. -/
def BTabOK (r : Record) (tab : List KK) (i a : ℕ) : Prop :=
  tab.getD a ([], []) = bandKK (if a < i then Record.bandRows Cat K r leg cands a 0 else ([], []))

theorem band_child_shift (r : Record) (i a : ℕ) (p : List Step) :
    (if h : a < i then Record.bandRows Cat K r leg cands a (Record.childOff Cat K r i p 0) else ([], [])) =
      bandShift (Record.childOff Cat K r i p 0) (if a < i then Record.bandRows Cat K r leg cands a 0 else ([], [])) := by
  by_cases ha : a < i
  · simp only [dif_pos ha, if_pos ha]
    have := Record.bandRows_add Cat K r leg cands a (Record.childOff Cat K r i p 0) 0
    simpa using this
  · simp only [dif_neg ha, if_neg ha]; rfl

variable {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
  (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)))
  (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (rotPathP : Program (I × ℕ) (Option (List Step)) (prodBitEncoding eI NB) (optionBitEncoding stepsBits))
  (portLeafP : Program (I × (ℕ × ℕ)) ℕ (prodBitEncoding eI (prodBitEncoding NB NB)) NB)
  (placePortP : Program (I × ℕ) (Option ℕ) (prodBitEncoding eI NB) (optionBitEncoding NB))
  (cupLenP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB)
  (closeP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (startsP : Program (I × ℕ) (List ℕ) (prodBitEncoding eI NB) LNB)

/-- **The data programs are right at the node `i`** of the kind `E`, for the rows of the bends and the wraps. -/
def BandData (i : ℕ) (x : I) (E : ENode) : Prop :=
  CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP i x E ∧
    ∀ p a n, E = .placeCup p a n → startsP.run (x, i) = Record.placeStarts Cat K (recP.run x) p

/-- **The rows of the cup of a node.** -/
def bandCupP : Program (KJ I) KK (kjB eI) kkB :=
  constant _ kkB (bandKK ([bandRow [] 0 0], cupPrefR [Step.tens_l] [bandRow [] 0 0]))

/-- **The rows of a map applied**, those of the construction (C1) of the map. -/
def bandApplyP : Program (KJ I) KK (kjB eI) kkB :=
  kDiscP (kPrefP [Step.compR] (kShiftP (kOffP offP [Step.compR]) (kSnd (kChildP 0))))

/-- **The rows of a composite**, with the choice read by `mcompP`. -/
def bandMcompP : Program (KJ I) KK (kjB eI) kkB :=
  kDiscP (ifProgram (mcompP.comp (kXP.fanout kIP)) (kShiftP (kOffP offP [Step.compL]) (kFst (kChildP 0)))
    (kPrefP [Step.compR] (kShiftP (kOffP offP [Step.compR]) (kSnd (kChildP 1)))))

/-- The key of the row of the cup of the wrap number `t` of a rotation, at the leaf zero. -/
def bandRotKeyP : Program (ℕ × KJ I) (List Step × OccKey) (prodBitEncoding NB (kjB eI)) keyB :=
  let t := entProgram (eI := kjB eI) NB
  let items := (optionGetD _ []).comp (rotItemsP.comp (kXP.fanout kIP))
  (appP (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (constant _ stepBits Step.compL)
      (p36WrapStepsP (takeP t (inProgram items)))) (constant _ stepsBits [Step.compL, Step.tens_r])).fanout
    ((natProgram 0).fanout ((SymPlGH.Evaluation.Odd.Record.EvenProg.consP ((natProgram 0).fanout (natProgram 0))
      (constant _ _ [])).fanout (natPairP (addP t t) (natProgram 0))))

/-- **The rows of a rotation**, with its first items read by `rotItemsP`: those of the disc inside the wraps, and the
cups of the wraps. -/
def bandRotateP : Program (KJ I) KK (kjB eI) kkB :=
  let it := rotItemsP.comp (kXP.fanout kIP)
  ifProgram ((optionIsSome _).comp it)
    (kDiscP (appP (prefKeysP (appP (constant _ stepsBits [Step.compL]) (p36WrapStepsP ((optionGetD _ []).comp it)))
        (kShiftP (kOffP offP [Step.compR, Step.compL, Step.tens_r, Step.tens_l]) (kFst (kChildP 0))))
      (mapWithProgram (((SymPlGH.Record.Direct.CoreProg.idxsProgram Section14Record.itemBits).comp ((optionGetD _ []).comp it))) (bandRotKeyP rotItemsP))))
    (constant _ kkB ([], []))

/-- The key of the new bend of a block of a placed cup, from the letters before it, at the leaf of the cup of `D⁺`. -/
def bandNewKeyP : Program (ℕ × KJ I) OccKey (prodBitEncoding NB (kjB eI)) wrapKeyBits :=
  (natProgram 0).fanout ((SymPlGH.Evaluation.Odd.Record.EvenProg.consP ((natProgram 0).fanout
      (entProgram (eI := kjB eI) NB)) (constant _ _ [])).fanout
    (natPairP (inProgram (kOffP offP [Step.compR, Step.tens_r, Step.tens_l])) (natProgram 0)))

/-- **The rows of a placed cup**, with the traces read by `tracesP` and the letters before the blocks by `startsP`. -/
def bandPlaceP : Program (KJ I) KK (kjB eI) kkB :=
  let tr := tracesP.comp (kXP.fanout kIP)
  let kl := mapWithProgram (startsP.comp (kXP.fanout kIP)) (bandNewKeyP offP)
  let disc : Program (KJ I) KeyList (kjB eI) geomKeysBits :=
    ifProgram ((optionIsSome _).comp tr)
      (bandKeysInsP.comp (((optionGetD _ []).comp tr).fanout (kl.fanout
        (kShiftP (kOffP offP [Step.compL]) (kFst (kChildP 1))))))
      (constant _ geomKeysBits [])
  disc.fanout (kPrefP [Step.tens_l] disc)

/-- **The program of a node**: the rows of its kind at a kept node, none otherwise. -/
def bandNodeP : Program (KJ I) KK (kjB eI) kkB :=
  let t := kTagP (I := I) (eI := eI)
  let none : Program (KJ I) KK (kjB eI) kkB := constant _ kkB ([], [])
  ifProgram kMarkP
    (ifProgram (isNatProgram t 1) bandCupP <|
      ifProgram (isNatProgram t 2) (cupJuxtP offP bodyP portLeafP false) <|
      ifProgram (isNatProgram t 11) (cupJuxtP offP bodyP portLeafP false) <|
      ifProgram (isNatProgram t 3) (bandPlaceP offP tracesP startsP) <|
      ifProgram (isNatProgram t 4) (bandRotateP offP rotItemsP) <|
      ifProgram (isNatProgram t 5) (cupCloseNP offP closeP) <|
      ifProgram (isNatProgram t 6) (bandApplyP offP) <|
      ifProgram (isNatProgram t 7) (cupScalarP offP) <|
      ifProgram (isNatProgram t 12) (bandMcompP offP mcompP) <|
      ifProgram (isNatProgram t 15) (cupRotMapP offP rotPathP) none)
    none

end SymPlGH.Paper.Section14Composite
