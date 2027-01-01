module

public import SymPlGH.Even.Direct.RetireStepProgram
public import SymPlGH.Even.Direct.RayBridge

/-!
# The retirement step, as a program

Lemmas 14.22 and 14.34: one
retirement step reads the first detached COPY node of the drawing (`findDetachedProgram`); with no leg it deletes it
(`deleteBareProgram`), otherwise it reads the tree at it (`readTreeP`), chooses the vacuum by the table automaton of the shore
of the tree (`chooseAtProgram`, the ray tables of the two shores), and writes the state with the tree replaced by its owner
(`retireStateProgram`) at the letter and the raw chart of the vacuum. On a state whose tree at the first detached COPY node is
good, the program computes the retirement step (`retireStepP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run tableAddr tableAddrProgram tableAddrProgram_run tableB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run optCaseE optCaseE_run)

/-- The nodes of a state. -/
def sNodes : Program MacroState (List MacroVertex) macroStateBits VsB :=
  (projectSecond ribB VsB).comp ((projectSecond WPB _).comp (projectFirst MB _))

/-- Running the program `sNodes` on `s` returns `s.1.2.2`. -/
@[simp] theorem sNodes_run (s : MacroState) : sNodes.run s = s.1.2.2 := rfl

/-- **The choice of the vacuum of a tree by the table automaton of its shore.** -/
def chooseAtProgram (A : Bool → RayTabs) (vac : Bool → List ℕ) :
    Program (RootTree × Macro) (Option ℕ) (prodBitEncoding rootTreeBits MB) (optionBitEncoding NB) :=
  ifProgram (tShore (projectFirst rootTreeBits MB)) ((A true).chooseP vac) ((A false).chooseP vac)

/-- Running the program `chooseAtProgram A vac` on `(t,m)` returns `(A t.shore).chooseSym (vac t.shore)
m.1 (tableAddr m.2.1) t`. -/
theorem chooseAtProgram_run (A : Bool → RayTabs) (vac : Bool → List ℕ) (t : RootTree) (m : Macro) :
    (chooseAtProgram A vac).run (t,m) = (A t.shore).chooseSym (vac t.shore) m.1 (tableAddr m.2.1) t := by
  simp only [chooseAtProgram, ifProgram_run, tShore_run, projectFirst_run, RayTabs.chooseProgram_run]
  cases t.shore <;> rfl

/-- The letter of a vacuum, read off its table. -/
def retireVacLetterProgram (R : RetireTabs) : Program ℕ ℕ NB NB :=
  tableAddrProgram.comp ((Program.identity NB).fanout (constant _ tableB R.vacLetter))

/-- Running the program `retireVacLetterProgram R` on `ω` returns `tableAddr R.vacLetter ω`. -/
theorem retireVacLetterProgram_run (R : RetireTabs) (ω : ℕ) : (retireVacLetterProgram R).run ω = tableAddr R.vacLetter ω := by
  simp [retireVacLetterProgram, tableAddrProgram_run]

/-- The raw chart of a vacuum of a shore, read off its table. -/
def chartRawProgram (R : RetireTabs) : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB :=
  ifProgram (projectFirst BB NB)
    (tableAddrProgram.comp ((projectSecond BB NB).fanout (constant _ tableB (R.chartRaw true))))
    (tableAddrProgram.comp ((projectSecond BB NB).fanout (constant _ tableB (R.chartRaw false))))

/-- Running the program `chartRawProgram R` on `(s,ω)` returns `tableAddr (R.chartRaw s) ω`. -/
theorem chartRawProgram_run (R : RetireTabs) (s : Bool) (ω : ℕ) : (chartRawProgram R).run (s,ω) = tableAddr (R.chartRaw s) ω := by
  cases s <;> simp [chartRawProgram, tableAddrProgram_run]

/-- The first detached COPY node and the state. -/
abbrev StepIn := MacroVertex × MacroState
/-- The bit encoding of the input of the retirement step. -/
abbrev StepInB : BitEncoding StepIn := prodBitEncoding VB macroStateBits
/-- The strand leg ribbon, the node and the state. -/
abbrev LegIn := ℕ × StepIn
/-- The bit encoding of the input of the leg step. -/
abbrev legInB : BitEncoding LegIn := prodBitEncoding NB StepInB
/-- The vacuum, the strand leg ribbon, the node and the state. -/
abbrev VacIn := ℕ × LegIn
/-- The bit encoding of the input of the vacuum step. -/
abbrev vacInB : BitEncoding VacIn := prodBitEncoding NB legInB

/-- The tree at a node of the state. -/
def treeAtProgram (C : CoreLabels) (R : ReadTabs) : Program StepIn RootTree StepInB rootTreeBits :=
  (readTreeP C R).comp ((projectFirst VB macroStateBits).fanout (sNodes.comp (projectSecond VB macroStateBits)))

/-- **The retirement of the tree at a node with a vacuum**: the state, the tree, the letter and the raw chart of the
vacuum, the vacuum and the strand leg ribbon, fed to the state after the retirement. -/
def retireAtProgram (C : CoreLabels) (R : RetireTabs) : Program VacIn MacroState vacInB macroStateBits :=
  let ω : Program VacIn ℕ vacInB NB := projectFirst NB legInB
  let ℓ : Program VacIn ℕ vacInB NB := (projectFirst NB StepInB).comp (projectSecond NB legInB)
  let st : Program VacIn StepIn vacInB StepInB := (projectSecond NB StepInB).comp (projectSecond NB legInB)
  let s : Program VacIn MacroState vacInB macroStateBits := (projectSecond VB macroStateBits).comp st
  let t : Program VacIn RootTree vacInB rootTreeBits := (treeAtProgram C R.read).comp st
  (retireStateProgram C R).comp (s.fanout (t.fanout (((retireVacLetterProgram R).comp ω).fanout
    (((chartRawProgram R).comp ((tShore t).fanout ω)).fanout (ω.fanout ℓ)))))

/-- **A step at a node with legs**: the vacuum of the tree chosen by the tables, and the retirement with it. -/
def legStepProgram (C : CoreLabels) (R : RetireTabs) (A : Bool → RayTabs) :
    Program LegIn (Option MacroState) legInB (optionBitEncoding macroStateBits) :=
  let st : Program LegIn StepIn legInB StepInB := projectSecond NB StepInB
  let t : Program LegIn RootTree legInB rootTreeBits := (treeAtProgram C R.read).comp st
  let m : Program LegIn Macro legInB MB := (projectFirst MB _).comp ((projectSecond VB macroStateBits).comp st)
  optCaseE ((chooseAtProgram A R.vac).comp (t.fanout m)) ((optionSome macroStateBits).comp (retireAtProgram C R))
    (constant _ (optionBitEncoding macroStateBits) none)

/-- **One retirement step**: the first detached COPY node deleted when it has no leg, its tree retired otherwise. -/
def retireStepProgram (C : CoreLabels) (R : RetireTabs) (A : Bool → RayTabs) :
    Program MacroState (Option MacroState) macroStateBits (optionBitEncoding macroStateBits) :=
  let legs : Program StepIn (List ℕ) StepInB (listBitEncoding NB) :=
    (mapFramedList (projectFirst NB BB)).comp (portsOfProgram.comp (projectFirst VB macroStateBits))
  let bare : Program StepIn (Option MacroState) StepInB (optionBitEncoding macroStateBits) :=
    (optionSome macroStateBits).comp ((deleteBareProgram C).comp (projectSecond VB macroStateBits))
  let withLegs : Program StepIn (Option MacroState) StepInB (optionBitEncoding macroStateBits) :=
    (legStepProgram C R A).comp ((getDP (constant _ NB 0) legs 0).fanout (Program.identity StepInB))
  optCaseE ((findDetachedProgram C R.read).comp sNodes)
    (ifProgram (eqP ((lengthFramedList NB).comp legs) (constant _ NB 0)) bare withLegs)
    (constant _ (optionBitEncoding macroStateBits) none)

variable {K : Type} [Field K] [StarRing K] [DecidableEq K] (T : ReplayTable K)

omit [DecidableEq K] in
/-- Running the program `treeAtProgram (ofTable T) (readTabsOf T)` on `(u,s)` returns `T.readTree s.1.2.2
u`. -/
theorem treeAtProgram_run (u : MacroVertex) (s : MacroState) :
    (treeAtProgram (ofTable T) (readTabsOf T)).run (u,s) = T.readTree s.1.2.2 u := by
  simp only [treeAtProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, sNodes_run]
  exact readTreeProgram_run T u s.1.2.2

omit [DecidableEq K] in
/-- The tables of a vacuum of a shore read its letter and its raw chart. -/
theorem vacTables_run (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) {sh : Bool} {ω : ℕ}
    (hω : ω ∈ T.vacua sh) :
    (retireVacLetterProgram (retireTabsOf T X I)).run ω = X.vacLetter ω ∧
      (chartRawProgram (retireTabsOf T X I)).run (sh,ω) = (I sh).chartRaw ω := by
  rw [retireVacLetterProgram_run, chartRawProgram_run]
  have hmem : ω ∈ T.vacua false ++ T.vacua true := by
    cases sh
    · exact List.mem_append_left _ hω
    · exact List.mem_append_right _ hω
  unfold tableAddr retireTabsOf
  simp only
  rw [List.lookup_graph _ hmem, List.lookup_graph _ hω]
  exact ⟨rfl,rfl⟩

/-- **The program of a retirement step computes the step** (for Lemma 14.13), the vacuum chosen by the ray tables of
the two shores, on a state whose tree at the first detached COPY node with legs is good. -/
theorem retireStepP_run (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b)
    {Act : Bool → Set (GramMsg T.q K)} (F : ∀ b, T.RayFamily b (Act b)) (typeWord : Bool → ℕ → Word)
    (offType : ∀ b, ∀ dec ∈ T.decoders b, ∀ Z : Word, Z ≠ typeWord b dec → T.decoderRay b dec Z = none)
    (s : MacroState)
    (good : ∀ u, s.1.2.2.find? (T.isDetachedCopy s.1.2.2) = some u → u.2 ≠ [] →
      (T.readTree s.1.2.2 u).Good T (macroWord s.1)) :
    (retireStepProgram (ofTable T) (retireTabsOf T X I) fun b => (F b).rayTabs I (typeWord b)).run s =
      T.retireStep X I s := by
  have hread : (retireTabsOf T X I).read = readTabsOf T := rfl
  have hvac : (retireTabsOf T X I).vac = T.vacua := rfl
  have hmw : (fun e => s.1.1.word (tableAddr s.1.2.1 e)) = macroWord s.1 := rfl
  unfold retireStepProgram ReplayTable.retireStep
  rw [optCaseE_run]
  simp only [Program.comp_run, sNodes_run]
  rw [hread, findDetachedProgram_run T s.1.2.2]
  cases hu : s.1.2.2.find? (T.isDetachedCopy s.1.2.2) with
  | none => rfl
  | some u =>
      obtain ⟨uk, ups⟩ := u
      cases ups with
      | nil =>
          simp [ifProgram_run, eqP_run, lengthFramedList_run, mapFramedList_run, constant_run, optionSome_run,
            deleteBareProgram_run]
      | cons p ps =>
          have hgood := good _ hu (List.cons_ne_nil _ _)
          have hpf : (projectFirst NB BB).run = Prod.fst := funext fun _ => rfl
          dsimp only
          rw [ifProgram_run]
          split_ifs with hc
          · simp [eqP_run, lengthFramedList_run, mapFramedList_run, constant_run] at hc
          · simp only [legStepProgram, Program.comp_run, Program.fanout_run, getDP_run, constant_run, Program.identity_run,
              mapFramedList_run, projectFirst_run, hpf, List.map_cons]
            rw [optCaseE_run]
            simp only [Program.comp_run, Program.fanout_run, projectSecond_run, projectFirst_run, hread, hvac,
              treeAtProgram_run T _ s, chooseAtProgram_run]
            rw [(F (T.readTree s.1.2.2 (uk, p :: ps)).shore).rayTabs_chooseSym I (typeWord _) (offType _)
              (ws := s.1.1) (addr := tableAddr s.1.2.1) rfl hgood, hmw]
            cases hω : (T.readTree s.1.2.2 (uk, p :: ps)).chooseVacuum (I (T.readTree s.1.2.2 (uk, p :: ps)).shore)
                (macroWord s.1) with
            | none => rfl
            | some ω =>
                have hmem : ω ∈ T.vacua (T.readTree s.1.2.2 (uk, p :: ps)).shore := List.mem_of_find?_eq_some hω
                obtain ⟨hN,hch⟩ := vacTables_run T X I hmem
                simp only [Option.map_some, optionSome_run, retireAtProgram, Program.comp_run, Program.fanout_run,
                  projectFirst_run, projectSecond_run, tShore_run, hread, treeAtProgram_run T _ s, hN, hch, List.map_cons,
                  List.getD_cons_zero]
                rw [retireStateProgram_run T X I s _ _ ω p.1 ((I _).chartRawMem ω hmem)]

end SymPlGH.Record.Direct.CoreProg
