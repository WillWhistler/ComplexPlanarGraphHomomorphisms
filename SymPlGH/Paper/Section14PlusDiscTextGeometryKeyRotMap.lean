module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyData
public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapData
public import SymPlGH.Paper.Section14RecordFormCodesTargets

/-! Computing the first items, inclusion flags and wrap offset of a rotated map. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (PB ifProgram ifProgram_run windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run subP_run isNatProgram isNatProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {I : Type} {eI : BitEncoding I}

namespace KeyRot

abbrev Output := List Item × Bool × Bool × ℕ
abbrev outputB : BitEncoding Output := prodBitEncoding ItemsB (prodBitEncoding BB (prodBitEncoding BB NB))
abbrev RotData (P : PlusData) := Option (SRotSide P) × Option (SRotSide P) × List Item × List Item

def rotExtract (d : Option (RotData P)) (m : ℕ) : Option Output :=
  d.map fun u => (u.2.2.1, u.1.isSome, u.2.1.isSome, m)

def sideCut (ws : WordProgram) (l : Option (List Item × List Item)) (k : ℕ) : List Item :=
  let a := (l.getD noLegs).1
  ((splitItems ws ((itemsWord ws a).length - k) a).getD noLegs).1

def rotOffset (Cat : PlusCatalogue P) (ws : WordProgram) (legs : ℕ → Option (List Item × List Item))
    (tR tL k : ℕ) : ℕ :=
  max 1 (Cat.ports ws (sideCut ws (legs tR) k ++ sideCut ws (legs tL) k)).length

/-- The symbolic computation checks that all first items are program nodes. -/
theorem extract_rot (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i tR tL j k : ℕ) :
    rotExtract (rotMapData Cat r.program leg K (r.exprLegs K) tR tL j k i)
      (rotOffset Cat r.program (r.exprLegs K) tR tL k) =
      (Record.rotMapData Cat K r leg i tR tL j k).filter fun d => d.1.all (itemIsNode r.program) := by
  unfold rotMapData Record.rotMapData rotOffset sideCut
  rcases r.exprLegs K tR with _ | lR
  · rfl
  rcases r.exprLegs K tL with _ | lL
  · rfl
  rcases r.exprLegs K j with _ | lJ
  · rfl
  simp only [Option.getD_some]
  rcases splitItems r.program k lJ.2 with _ | cJ
  · rfl
  rcases splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR
  · rfl
  rcases splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL
  · rfl
  rcases splitItems r.program k lL.2 with _ | cLt
  · rfl
  rcases splitItems r.program k lR.2 with _ | cRt
  · rfl
  simp only [Option.getD_some]
  rcases rotSidePieces Cat r.program leg K i 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR <;>
    rcases rotSidePieces Cat r.program leg K i 1 2 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL <;>
    cases h : cJ.1.all (itemIsNode r.program) <;> simp [rotExtract, Option.filter, h]

/-- A reference to the body of a rotated map cannot be a transport. Consequently
the transferred first items all have valid node addresses. -/
theorem all_items (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    {i tR tL j k : ℕ} (hE : r.exprs[i]? = some (.rotMap tR tL j k))
    (hwt : r.WellTyped K) (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs)
    {d : Output} (hd : Record.rotMapData Cat K r leg i tR tL j k = some d) :
    d.1.all (itemIsNode r.program) = true := by
  obtain ⟨_, _, l, c, _, _, _, _, _, _, _, _, hl, hcut, _, _, _, _, _, _, rfl⟩ :=
    Record.rotMapData_some Cat K r leg hd
  have hj : j ∈ r.exprs.flatMap ENode.bodyRefs :=
    List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hE, by simp [ENode.bodyRefs]⟩
  have hn := exprLegs_tgt_nodeItems hlin hs j (fun _ he => not_transport_of_bodyRefs hlin hs hj he) l.1 l.2 hl
  obtain ⟨src, tgt, hl', _, _, hin⟩ := hwt j (Record.exprLegs_lt hl)
  rw [hl] at hl'
  have et : l.2 = tgt := (Prod.mk.inj (Option.some.inj hl')).2
  obtain ⟨he, _⟩ := splitItems_spec' _ _ _ _ hcut
  change c.1.all (itemIsNode r.program) = true
  rw [List.all_eq_true]
  intro a ha
  have hm : a ∈ l.2 := by rw [he]; exact List.mem_append_left _ ha
  obtain ⟨p, b, rfl⟩ := hn a hm
  simpa [itemIsNode, Item.InProgram] using hin _ (List.mem_append_right _ (et ▸ hm))

def rotExtractP (d : Program I (Option (RotData P)) eI (optionBitEncoding (RotDataB P))) (m : Program I ℕ eI NB) :
    Program I (Option Output) eI (optionBitEncoding outputB) :=
  let val := (optionGetD (RotDataB P) (none, none, [], [])).comp d
  let rest := (projectSecond _ _).comp val
  let inclR := (optionIsSome (srotSideBits P)).comp ((projectFirst _ _).comp val)
  let inclL := (optionIsSome (srotSideBits P)).comp ((projectFirst _ _).comp rest)
  let first := (projectFirst ItemsB ItemsB).comp ((projectSecond _ _).comp rest)
  ifProgram ((optionIsSome (RotDataB P)).comp d)
    ((optionSome outputB).comp (first.fanout (inclR.fanout (inclL.fanout m))))
    (constant _ _ none)

private theorem extract_eq (z : Option (RotData P)) (m : ℕ) :
    (if z.isSome then some ((z.getD (none, none, [], [])).2.2.1, (z.getD (none, none, [], [])).1.isSome,
      (z.getD (none, none, [], [])).2.1.isSome, m) else none) = rotExtract z m := by
  cases z <;> rfl

theorem rotExtractP_run (d : Program I (Option (RotData P)) eI (optionBitEncoding (RotDataB P)))
    (m : Program I ℕ eI NB) (x : I) :
    (rotExtractP d m).run x = rotExtract (d.run x) (m.run x) := by
  simp only [rotExtractP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    optionIsSome_run, optionSome_run, optionGetD_run, ifProgram_run, constant_run]
  exact extract_eq (d.run x) (m.run x)

def rotPosP (m : Program I ℕ eI NB) : Program I ℕ eI NB :=
  ifProgram (isNatProgram m 0) (constant eI NB 1) m

theorem rotPosP_run (m : Program I ℕ eI NB) (x : I) : (rotPosP m).run x = max 1 (m.run x) := by
  simp only [rotPosP, ifProgram_run, isNatProgram_run, constant_run, decide_eq_true_eq]
  split <;> omega

variable (CP : Cat.Programs) (isWire : Program Letter Bool PB BB)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  (recP : Program I Record eI recordData)
  (legsP : Program I (List (Option (List Item × List Item))) eI LAccB)
  (iP tRP tLP jP kP : Program I ℕ eI NB)

def rotOffsetP : Program I ℕ eI NB :=
  let ws := programP recP
  let lens := wordLensProgram.comp ws
  let cR := fstIt (orNo (cutRP lens legsP tRP kP))
  let cL := fstIt (orNo (cutLP lens legsP tLP kP))
  rotPosP (lengthProgram (portsP CP ws (appP cR cL)))

theorem rotOffsetP_run (x : I) :
    (rotOffsetP CP recP legsP tRP tLP kP).run x =
      rotOffset Cat (recP.run x).program (fun a => (legsP.run x).getD a none) (tRP.run x) (tLP.run x) (kP.run x) := by
  simp only [rotOffsetP, rotOffset, sideCut, rotPosP_run, lengthProgram_run, portsProgram_run, appP_run,
    fstIt, orNo, cutRP, cutLP, legsOrP, legsAtP, splitP_run, sumLenP_run, getDP_run, subP_run,
    Program.comp_run, wordLensProgram_run, projectFirst_run, optionGetD_run,
    programP_run, ← splitItems_eq, ← itemsWord_length]

def rotCoreP : Program I (Option Output) eI (optionBitEncoding outputB) :=
  let ws := programP recP
  let d := rotDataP CP isWire legP legOf hleg ws recP iP ((windowsProgram 1).comp ws)
    (wordLensProgram.comp ws) legsP tRP tLP jP kP
  rotExtractP d (rotOffsetP CP recP legsP tRP tLP kP)

open Classical in
theorem rotCoreP_run (hW : ∀ a, isWire.run a = decide (∃ w, a = K.wire w)) (x : I)
    (hlegs : ∀ a, (legsP.run x).getD a none = (recP.run x).exprLegs K a) :
    (rotCoreP CP isWire legP legOf hleg recP legsP iP tRP tLP jP kP).run x =
      (Record.rotMapData Cat K (recP.run x) (legOf (recP.run x)) (iP.run x) (tRP.run x) (tLP.run x)
        (jP.run x) (kP.run x)).filter fun d => d.1.all (itemIsNode (recP.run x).program) := by
  rw [rotCoreP, rotExtractP_run, rotOffsetP_run, rotDataP_run CP isWire legP legOf hleg _ _ _ _ _ _ _ _ _ _ hW x
    (by rw [Program.comp_run, windowsProgram_run]) (by rw [Program.comp_run, wordLensProgram_run]),
    programP_run, funext hlegs, rotMapDataE_eq _ CP, extract_rot]

end KeyRot

variable (CP : Cat.Programs) (isWire : Program Letter Bool PB BB)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  (recP : Program I Record eI recordData)
  (legsP : Program I (List (Option (List Item × List Item))) eI LAccB)

/-- Look up the four arguments of a rotated map and compute its key data. -/
def keyRotMapP :
    Program (I × ℕ) (Option (List Item × Bool × Bool × ℕ)) (prodBitEncoding eI NB)
      (optionBitEncoding (prodBitEncoding ItemsB (prodBitEncoding BB (prodBitEncoding BB NB)))) :=
  let r := recP.comp (projectFirst eI NB)
  let i := projectSecond eI NB
  let E := getDP i (exprsP r) (.cup 0)
  KeyRot.rotCoreP CP isWire legP legOf hleg r (legsP.comp (projectFirst eI NB)) i
    (numP E 0) (numP E 1) (numP E 2) (numP E 3)

open Classical in
theorem keyRotMapP_run_guard (hW : ∀ a, isWire.run a = decide (∃ w, a = K.wire w)) (x : I) (i : ℕ)
    {tR tL j k : ℕ} (hE : (recP.run x).exprs[i]? = some (.rotMap tR tL j k))
    (hlegs : ∀ a, (legsP.run x).getD a none = (recP.run x).exprLegs K a) :
    (keyRotMapP CP isWire legP legOf hleg recP legsP).run (x, i) =
      (Record.rotMapData Cat K (recP.run x) (legOf (recP.run x)) i tR tL j k).filter fun d =>
        d.1.all (itemIsNode (recP.run x).program) := by
  have he : (recP.run x).exprs.getD i (.cup 0) = .rotMap tR tL j k := by
    simp only [List.getD_eq_getElem?_getD, hE, Option.getD_some]
  rw [keyRotMapP, KeyRot.rotCoreP_run CP isWire legP legOf hleg _ _ _ _ _ _ _ hW (x,i) hlegs]
  simp only [numP_run, getDP_run, exprsP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, he, ENode.fields, List.getD_cons_zero, List.getD_cons_succ]

open Classical in
/-- The guard in the symbolic rotation program holds on a well-typed linear
record with the target shape. The key rule then reads the exact physical data. -/
theorem keyRotMapP_run (hW : ∀ a, isWire.run a = decide (∃ w, a = K.wire w)) (x : I) (i : ℕ)
    {tR tL j k : ℕ} (hE : (recP.run x).exprs[i]? = some (.rotMap tR tL j k))
    (hlegs : ∀ a, (legsP.run x).getD a none = (recP.run x).exprLegs K a)
    (hwt : (recP.run x).WellTyped K) (hlin : (recP.run x).ExprsLinear)
    (hs : ExprsTgtShape (recP.run x).exprs) :
    (keyRotMapP CP isWire legP legOf hleg recP legsP).run (x, i) =
      Record.rotMapData Cat K (recP.run x) (legOf (recP.run x)) i tR tL j k := by
  rw [keyRotMapP_run_guard CP isWire legP legOf hleg recP legsP hW x i hE hlegs]
  cases hd : Record.rotMapData Cat K (recP.run x) (legOf (recP.run x)) i tR tL j k with
  | none => rfl
  | some d =>
    have hall := KeyRot.all_items (recP.run x) _ hE hwt hlin hs hd
    simp [Option.filter, hall]


end SymPlGH.Paper.Section14Composite
