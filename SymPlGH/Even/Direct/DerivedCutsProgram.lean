module

public import SymPlGH.Even.Direct.DerivedCuts
public import SymPlGH.Even.Direct.DerivedAddrsProgram
public import SymPlGH.Even.Direct.Compile.CompileProgramCircleCuts

/-!
# The pieces of the cuts of the decorated replay as programs

See Section 14.
The pieces of the cuts of the decorated replay are those of the same cuts on the labelled program of the drawing,
moved by the difference of the lengths (`derivedCuts_shadow`), and the pieces of the cuts at the strand starts are those
on the replay of the starts with its wrappers (`startPieces_derived_shadow`). Both shadows are polynomial programs, so
the pieces, the length of the decorated replay and the strand starts with their pieces are programs on the state and the
cuts of the recipe datum (`derivedCutTriplesProgram`, `derivedLenProgram`, `derivedCutsTableProgram`,
`derivedStartsProgram`), whenever the cuts lie on recipe words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.DerivedProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.DecoProgram (shiftCut)
open SymPlGH.Record.Direct.CompileProg (NB BB tableB TSB sSB CodeB dCB tableAddr cutsProgram cutsProgram_run
  cutTableProgram cutTableProgram_run drawingProgProgram drawingProgProgram_run labelStartsProgram
  labelStartsProgram_run)
open SymPlGH.Record.Direct.CoreProg (nsB mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run zipP zipP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run subP subP_run appP appP_run)

/-- The encoding of the input of the cut programs: the state and the cuts of the recipe datum. -/
abbrev SCB : BitEncoding (MacroState × List StrandStart) := prodBitEncoding macroStateBits (listBitEncoding sSB)

section Generic

variable {I : Type} {eI : BitEncoding I}

/-- The pieces of cuts moved from after one program to after another (`shiftCut`). -/
def shiftCutsProgram (a b : Program I ℕ eI NB) (ts : Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding CodeB)) :
    Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding CodeB) :=
  let E := prodBitEncoding CodeB eI
  let mv (x : Program _ ℕ E NB) : Program _ ℕ E NB := subP (addP x (inProgram b)) (inProgram a)
  mapWithProgram ts ((mv ((projectFirst NB _).comp (entProgram CodeB))).fanout
    ((mv ((projectFirst NB NB).comp ((projectSecond NB _).comp (entProgram CodeB)))).fanout
      (mv ((projectSecond NB NB).comp ((projectSecond NB _).comp (entProgram CodeB))))))

/-- Running the program `shiftCutsProgram a b ts` on `i` returns `(ts.run i).map (shiftCut (a.run i)
(b.run i))`. -/
@[simp] theorem shiftCutsProgram_run (a b : Program I ℕ eI NB) (ts : Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding CodeB))
    (i : I) : (shiftCutsProgram a b ts).run i = (ts.run i).map (shiftCut (a.run i) (b.run i)) := by
  simp [shiftCutsProgram, shiftCut]

end Generic

/-! ## The cuts of the recipe words -/

/-- The state of an input. -/
def stP : Program (MacroState × List StrandStart) MacroState SCB macroStateBits := projectFirst _ _

/-- The cuts of an input. -/
def cutsInProgram : Program (MacroState × List StrandStart) (List StrandStart) SCB (listBitEncoding sSB) := projectSecond _ _

/-- The length of the word program of the drawing. -/
def drawLenProgram : Program (MacroState × List StrandStart) ℕ SCB NB :=
  (lengthFramedList wordNodeBits).comp ((projectFirst _ _).comp ((projectFirst _ _).comp stP))

/-- Running the program `drawLenProgram` on `x` returns `x.1.1.1.length`. -/
theorem drawLenProgram_run (x : MacroState × List StrandStart) : drawLenProgram.run x = x.1.1.1.length := by
  simp [drawLenProgram, stP]

/-- **The cuts on the labelled program of the drawing**: the program and the pieces. -/
def shadowCutsProgram : Program (MacroState × List StrandStart) (DecoProgram × List (ℕ × ℕ × ℕ)) SCB
    CompileProg.cutOutB :=
  cutsProgram.comp ((drawingProgProgram.comp stP).fanout
    ((cutTableProgram.comp (cutsInProgram.fanout drawLenProgram)).fanout (cutsInProgram.fanout drawLenProgram)))

/-- Running the program `shadowCutsProgram` on `(p, cuts)` returns `cutStarts p.1.1.length
(drawingRa p) (drawingProg p) cuts`. -/
theorem shadowCutsProgram_run (p : MacroState) (cuts : List StrandStart) :
    shadowCutsProgram.run (p, cuts) = cutStarts p.1.1.length (drawingRa p) (drawingProg p) cuts := by
  simp only [shadowCutsProgram, Program.comp_run, Program.fanout_run, cutsProgram_run, cutTableProgram_run,
    drawLenProgram_run, drawingProgProgram_run]
  exact CompileProg.cutStarts_cutTable p cuts

/-- **The pieces of the cuts of the decorated replay**: those on the labelled program of the drawing, moved after the
recipe chains. -/
def derivedCutTriplesProgram : Program (MacroState × List StrandStart) (List (ℕ × ℕ × ℕ)) SCB
    (listBitEncoding CodeB) :=
  shiftCutsProgram (addP drawLenProgram (natProgram 1)) (chainsLenProgram.comp stP) ((projectSecond _ _).comp shadowCutsProgram)

/-- Under `hcuts`, running the program `derivedCutTriplesProgram` on `(p, (dd p).cuts)` returns
`(cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).2`. -/
theorem derivedCutTriplesProgram_run (dd : MacroState → RecipeDatum) (p : MacroState)
    (hcuts : ∀ s ∈ (dd p).cuts, s.1 ∈ recipeAddrs p) :
    derivedCutTriplesProgram.run (p, (dd p).cuts) =
      (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).2 := by
  rw [derivedCuts_shadow dd p p.1.1.length hcuts, length_drawingProg, length_derivedChains_program p (dd p)]
  simp only [derivedCutTriplesProgram, shiftCutsProgram_run, addP_run, drawLenProgram_run, natProgram_run, Program.comp_run,
    projectSecond_run, shadowCutsProgram_run, stP]
  rfl

/-- **The length of the decorated replay**: the length of the cuts on the labelled program of the drawing, moved after
the recipe chains. -/
def derivedLenProgram : Program (MacroState × List StrandStart) ℕ SCB NB :=
  subP (addP (lengthProgram ((projectFirst _ _).comp shadowCutsProgram)) (chainsLenProgram.comp stP))
    (addP drawLenProgram (natProgram 1))

/-- Under `hcuts`, running the program `derivedLenProgram` on `(p, (dd p).cuts)` returns
`(derivedProg dd p).length`. -/
theorem derivedLenProgram_run (dd : MacroState → RecipeDatum) (p : MacroState)
    (hcuts : ∀ s ∈ (dd p).cuts, s.1 ∈ recipeAddrs p) :
    derivedLenProgram.run (p, (dd p).cuts) = (derivedProg dd p).length := by
  have h := length_derivedProg_shadow dd p p.1.1.length hcuts
  rw [length_drawingProg, length_derivedChains_program p (dd p)] at h
  simp only [derivedLenProgram, subP_run, addP_run, lengthProgram_run, Program.comp_run, projectFirst_run,
    shadowCutsProgram_run, drawLenProgram_run, natProgram_run, stP]
  omega

/-- The pieces of the cuts at the word of a cut, from the cuts with the pieces. -/
def cutsOfWordProgram {J : Type} {eJ : BitEncoding J} (w : Program J ℕ eJ NB)
    (cps : Program J (List (StrandStart × (ℕ × ℕ × ℕ))) eJ (listBitEncoding (prodBitEncoding sSB CodeB))) :
    Program J (List (ℕ × ℕ × ℕ)) eJ (listBitEncoding CodeB) :=
  (mapFramedList (projectSecond sSB CodeB)).comp (CoreProg.filterWithProgram cps
    (equal.comp (((projectFirst NB NB).comp ((projectFirst sSB CodeB).comp (entProgram _))).fanout (inProgram w))))

/-- Running the program `cutsOfWordProgram w cps` on `j` returns `((cps.run j).filter fun c => decide
(c.1.1 = w.run j)).map Prod.snd`. -/
theorem cutsOfWordProgram_run {J : Type} {eJ : BitEncoding J} (w : Program J ℕ eJ NB)
    (cps : Program J (List (StrandStart × (ℕ × ℕ × ℕ))) eJ (listBitEncoding (prodBitEncoding sSB CodeB))) (j : J) :
    (cutsOfWordProgram w cps).run j = ((cps.run j).filter fun c => decide (c.1.1 = w.run j)).map Prod.snd := by
  simp [cutsOfWordProgram, CoreProg.filterWithProgram_run]

/-- **The table of the cuts of the decorated replay at the words of the cuts**: at the word of every cut the addresses
of the pieces of the cuts of that word. -/
def derivedCutsTableProgram : Program (MacroState × List StrandStart) (List (ℕ × List (ℕ × ℕ × ℕ))) SCB
    (listBitEncoding (prodBitEncoding NB (listBitEncoding CodeB))) :=
  let cps : Program _ (List (StrandStart × (ℕ × ℕ × ℕ))) SCB (listBitEncoding (prodBitEncoding sSB CodeB)) :=
    zipP (0, 0, 0) cutsInProgram derivedCutTriplesProgram
  mapWithProgram cutsInProgram (((projectFirst NB NB).comp (entProgram sSB)).fanout
    (cutsOfWordProgram ((projectFirst NB NB).comp (entProgram sSB)) (inProgram cps)))

/-- Filtering cut pieces by address and projecting is the filter map form. -/
theorem filter_zip_map_snd (cps : List (StrandStart × (ℕ × ℕ × ℕ))) (w : ℕ) :
    ((cps.filter fun c => decide (c.1.1 = w)).map Prod.snd) =
      (cps.filterMap fun c => if c.1.1 = w then some (c.1.2, c.2) else none).map Prod.snd := by
  induction cps with
  | nil => rfl
  | cons c cps ih =>
      by_cases h : c.1.1 = w
      · simp [h, ih]
      · simp [h, ih]

/-- Looking up in the cuts table is the value at the address when it is a cut address. -/
theorem lookup_cutsTable (f : ℕ → List (ℕ × ℕ × ℕ)) (w : ℕ) : ∀ cuts : List StrandStart,
    (cuts.map fun s => (s.1, f s.1)).lookup w = if w ∈ cuts.map Prod.fst then some (f w) else none
  | [] => rfl
  | s :: cuts => by
      by_cases h : w = s.1
      · subst h
        simp [List.lookup]
      · have hb : (w == s.1) = false := by simp [h]
        simp only [List.map_cons, List.lookup, hb, lookup_cutsTable f w cuts, List.mem_cons, h, false_or]

/-- **The table of the cuts gives, at every word, the pieces of the cuts of the decorated replay of that word**, when
the cuts lie on recipe words. -/
theorem derivedCutsTable_eq (dd : MacroState → RecipeDatum) (p : MacroState)
    (hcuts : ∀ s ∈ (dd p).cuts, s.1 ∈ recipeAddrs p) (w : ℕ) :
    ((derivedCutsTableProgram.run (p, (dd p).cuts)).lookup w).getD [] = (derivedCutsAt dd p w).map Prod.snd := by
  have hrun : derivedCutsTableProgram.run (p, (dd p).cuts) = (dd p).cuts.map fun s =>
      (s.1, (((dd p).cuts.zip (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).2).filter
        fun c => decide (c.1.1 = s.1)).map Prod.snd) := by
    simp only [derivedCutsTableProgram, mapWithProgram_run, cutsOfWordProgram_run, inProgram_run, zipP_run, entProgram_run,
      Program.comp_run, Program.fanout_run, projectFirst_run, cutsInProgram, projectSecond_run,
      derivedCutTriplesProgram_run dd p hcuts]
    rfl
  rw [hrun]
  unfold derivedCutsAt
  rw [lookup_cutsTable (fun w => (((dd p).cuts.zip (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1
    (dd p).cuts).2).filter fun c => decide (c.1.1 = w)).map Prod.snd) w (dd p).cuts]
  split_ifs with hw
  · rw [Option.getD_some, filter_zip_map_snd]
  · rw [Option.getD_none]
    symm
    rw [List.map_eq_nil_iff, List.filterMap_eq_nil_iff]
    intro c hc
    have hc1 : c.1 ∈ (dd p).cuts := (List.of_mem_zip hc).1
    have hne : c.1.1 ≠ w := fun e => hw (List.mem_map.mpr ⟨c.1, hc1, e⟩)
    simp [hne]

/-! ## The cuts at the strand starts -/

/-- **The wrappers of the ribbons over the replay of the starts.** -/
def wrappersProgram : Program MacroState DecoProgram macroStateBits decoProgramBits :=
  let tbl : Program MacroState (List (ℕ × ℕ)) macroStateBits tableB := (projectSecond _ tableB).comp labelTableProgram
  let codes : Program MacroState (List (ℕ × ℕ × ℕ × ℕ × Bool)) macroStateBits (listBitEncoding dCB) :=
    mapWithProgram ribbonsP ((constant _ NB 2).fanout ((CoreProg.lookupDP ((projectFirst NB NB).comp (entProgram _)) (inProgram tbl)
      (constant _ NB 0)).fanout ((constant _ NB 0).fanout ((constant _ NB 0).fanout (constant _ BB false)))))
  Structured.Program.ofEncodedWord decoProgramBits ((encodeAsBits (listBitEncoding dCB)).comp codes)
    ribbonWrappers fun p => by
      have : codes.run p = (ribbonWrappers p).map decoNodeCode := by
        simp only [codes, mapWithProgram_run, Program.fanout_run, Program.comp_run, constant_run, CoreProg.lookupDP_run,
          entProgram_run, inProgram_run, projectFirst_run, projectSecond_run, ribbonsP_run, tbl, labelTableProgram_run,
          ribbonWrappers, List.map_map]
        rfl
      simp only [Program.comp_run, encodeAsBits_run, this]
      exact listBitEncoding_encode_map_of_encode_eq decoNodeBits dCB decoNodeCode (fun _ => rfl) _

/-- Running the program `wrappersProgram` on `p` returns `ribbonWrappers p`. -/
theorem wrappersProgram_run (p : MacroState) : wrappersProgram.run p = ribbonWrappers p := rfl

/-- **The replay of the starts with the wrappers of the ribbons** (`ribbonShadow`). -/
def ribbonShadowProgram : Program MacroState DecoProgram macroStateBits decoProgramBits :=
  appP ((projectFirst _ tableB).comp labelTableProgram) wrappersProgram

/-- Running the program `ribbonShadowProgram` on `p` returns `ribbonShadow p`. -/
theorem ribbonShadowProgram_run (p : MacroState) : ribbonShadowProgram.run p = ribbonShadow p := by
  simp only [ribbonShadowProgram, appP_run, Program.comp_run, projectFirst_run, labelTableProgram_run,
    wrappersProgram_run, ribbonShadow]

/-- **The strand starts of the decorated replay with the addresses of their pieces**: the cuts at the starts on the
replay of the starts with its wrappers, moved after the decorated replay. -/
def derivedStartsProgram : Program (MacroState × List StrandStart) (List (StrandStart × (ℕ × ℕ × ℕ))) SCB
    (listBitEncoding (prodBitEncoding sSB CodeB)) :=
  let sts : Program _ (List StrandStart) SCB (listBitEncoding sSB) := labelStartsProgram.comp stP
  let cut : Program _ (DecoProgram × List (ℕ × ℕ × ℕ)) SCB CompileProg.cutOutB :=
    cutsProgram.comp ((ribbonShadowProgram.comp stP).fanout ((wrapperTableProgram.comp stP).fanout
      (sts.fanout (constant _ NB 0))))
  zipP (0, 0, 0) sts (shiftCutsProgram (lengthProgram (ribbonShadowProgram.comp stP)) (addP derivedLenProgram (natProgram 1))
    ((projectSecond _ _).comp cut))

/-- Under `hcuts`, running the program `derivedStartsProgram` on `(p, (dd p).cuts)` returns
`startPieces (derivedProg dd) wrapperAddr p`. -/
theorem derivedStartsProgram_run (dd : MacroState → RecipeDatum) (p : MacroState)
    (hcuts : ∀ s ∈ (dd p).cuts, s.1 ∈ recipeAddrs p) :
    derivedStartsProgram.run (p, (dd p).cuts) = startPieces (derivedProg dd) wrapperAddr p := by
  rw [startPieces_derived_shadow dd p 0]
  simp only [derivedStartsProgram, zipP_run, shiftCutsProgram_run, lengthProgram_run, addP_run, natProgram_run, Program.comp_run,
    Program.fanout_run, projectSecond_run, cutsProgram_run, ribbonShadowProgram_run, labelStartsProgram_run,
    derivedLenProgram_run dd p hcuts, constant_run, stP, projectFirst_run, ← wrapperAddr_program]

end SymPlGH.Record.Direct.DerivedProg
