module

public import SymPlGH.Paper.Section14RecordPlusDecoRunLegLeaf

/-!
# The starts of the runs at the legs, as a program (Section 14.10)

The start of a run at a leg (`Record.runStarts`) is read off the words of the local tensor (`Record.legWords`): the
leg leaves the tensor when its letter is read forwards at the target or as its dual at the source, and it is auxiliary
when its letter is no colour letter (`startOfWords`, `runStarts_eq`). The words of a fixed tensor are words of the
record of at most `K.arity` letters at a record of the run (`RunInv.fixedArity`); they are read off the windows of
that length of the program, and the catalogue names the tensor (`fixedWordsP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run windowsProgram windowsProgram_run
  winfo windowsOf windowsOf_getD WInfo WIB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run flatMapWithProgram flatMapWithProgram_run wordLens wordLensProgram wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run leP leP_run subP subP_run
  appP appP_run notP notP_run addP addP_run)

/-- The equality of two numbers, as a test. -/
abbrev eqNP {J : Type} {eJ : BitEncoding J} (a b : Program J ℕ eJ NB) : Program J Bool eJ BB :=
  andP (notP (ltP a b)) (notP (ltP b a))

@[simp] theorem eqNP_run {J : Type} {eJ : BitEncoding J} (a b : Program J ℕ eJ NB) (x : J) :
    (eqNP a b).run x = decide (a.run x = b.run x) := by
  simp only [eqNP, andP_run, notP_run, ltP_run]
  by_cases h1 : a.run x < b.run x <;> by_cases h2 : b.run x < a.run x <;> simp [h1, h2] <;> omega

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-! ## The start at a leg from the words of its tensor -/

/-- **The start of a run at the leg `o`** of a tensor with the words `uv`. -/
def startOfWords (uv : Option (Word × Word)) (o : ℕ) : Bool :=
  match uv with
  | some uv => (if o < uv.1.length then ((uv.1 ++ uv.2).getD o (0, false)).2
      else !((uv.1 ++ uv.2).getD o (0, false)).2) &&
      (match (uv.1 ++ uv.2)[o]? with
        | some a => !Cat.isColour a
        | none => false)
  | none => false

/-- The word of a list of nodes, each cut after `b` letters, is the word of the nodes when it is short. -/
theorem legWordW_eq' (b : ℕ) (ws : WordProgram) (s : List ℕ) (h : (legWord ws s).length ≤ b) :
    (s.flatMap fun q => (ws.word q).take b) = legWord ws s := by
  unfold legWord at h ⊢
  apply List.flatMap_congr
  intro q hq
  apply List.take_of_length_le
  have : (ws.word q).length ≤ (s.flatMap ws.word).length := by
    rw [List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map_of_mem hq)
  omega

theorem runStarts_eq (r : Record) (i j o : ℕ) :
    Record.runStarts Cat K r i j o = startOfWords Cat (Record.legWords Cat K r i j) o := by
  unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter startOfWords
  cases Record.legWords Cat K r i j <;> rfl

/-! ## The programs -/

section Prog

open SymPlGH.Evaluation.Odd.Record.EvenProg (optCaseE optCaseE_run)

variable {J : Type} {eJ : BitEncoding J}

/-- The encoding of the words of a tensor. -/
abbrev UVB : BitEncoding (Word × Word) := prodBitEncoding (listBitEncoding PB) (listBitEncoding PB)

/-- **A colour letter, as a test.** -/
def isColourP {I : Type} {eI : BitEncoding I} (a : Program I Letter eI PB) : Program I Bool eI BB :=
  orB (eqNP ((projectFirst NB BB).comp a) (natProgram (Cat.colour false).1))
    (eqNP ((projectFirst NB BB).comp a) (natProgram (Cat.colour true).1))

theorem isColourP_run {I : Type} {eI : BitEncoding I} (a : Program I Letter eI PB) (x : I) :
    (isColourP Cat a).run x = Cat.isColour (a.run x) := by
  unfold isColourP PlusCatalogue.isColour
  simp only [orB, ifProgram_run, eqNP_run, Program.comp_run, projectFirst_run, natProgram_run, constant_run]
  by_cases h1 : (a.run x).1 = (Cat.colour false).1 <;> by_cases h2 : (a.run x).1 = (Cat.colour true).1 <;>
    simp [h1, h2]

/-- **The start of a run at a leg as a program**, from the words of its tensor. -/
def startOfWordsP (uvP : Program J (Option (Word × Word)) eJ (optionBitEncoding UVB)) (oP : Program J ℕ eJ NB) :
    Program J Bool eJ BB :=
  let u : Program ((Word × Word) × J) Word (prodBitEncoding UVB eJ) (listBitEncoding PB) :=
    (projectFirst _ _).comp (entProgram UVB)
  let w := appP u ((projectSecond (listBitEncoding PB) _).comp (entProgram UVB))
  let c := getDP (inProgram oP) w (0, false)
  optCaseE uvP
    (andP (ifProgram (ltP (inProgram oP) (lengthProgram u)) ((projectSecond NB BB).comp c) (notP ((projectSecond NB BB).comp c)))
      (ifProgram (ltP (inProgram oP) (lengthProgram w)) (notP (isColourP Cat c)) (constant _ BB false)))
    (constant eJ BB false)

theorem startOfWordsP_run (uvP : Program J (Option (Word × Word)) eJ (optionBitEncoding UVB))
    (oP : Program J ℕ eJ NB) (x : J) :
    (startOfWordsP Cat uvP oP).run x = startOfWords Cat (uvP.run x) (oP.run x) := by
  unfold startOfWordsP startOfWords
  rw [optCaseE_run]
  cases uvP.run x with
  | none => simp [constant_run]
  | some uv =>
      simp only [andP_run, ifProgram_run, ltP_run, inProgram_run, lengthProgram_run, Program.comp_run, projectFirst_run,
        projectSecond_run, entProgram_run, appP_run, getDP_run, notP_run, isColourP_run, constant_run]
      by_cases ho : oP.run x < (uv.1 ++ uv.2).length
      · have ho' : oP.run x < uv.1.length + uv.2.length := by simpa using ho
        rw [List.getElem?_eq_getElem ho]
        simp [ho', List.getElem?_eq_getElem ho]
      · have ho' : ¬ oP.run x < uv.1.length + uv.2.length := by simpa using ho
        rw [List.getElem?_eq_none (by omega)]
        simp [ho']

end Prog

/-! ## The words of a fixed tensor -/

section Fixed

open SymPlGH.Evaluation.Odd.Record.EvenProg (optCaseE optCaseE_run)

variable {J : Type} {eJ : BitEncoding J} (rP : Program J Record eJ recordData) (iP jProgram oP : Program J ℕ eJ NB)
  (fixedP : Program (ℕ × (Word × Word)) (Option ℕ) (prodBitEncoding NB UVB) (optionBitEncoding NB))
  (wlP : Program Letter Word PB (listBitEncoding PB)) (b : ℕ)
  (detP : Program J (Option (Word × Word)) eJ (optionBitEncoding UVB))

/-- The fields of the node `i` of the expressions. -/
abbrev nodeFP : Program J ENodeFields eJ enodeFieldsBits := enodeFieldsP (getDP iP (exprsP rP) (.cup 0))

/-- The word of a list of nodes, each cut after `b` letters, read off the windows of the program. -/
def cutWordP (sP : Program J (List ℕ) eJ LNB) : Program J Word eJ (listBitEncoding PB) :=
  flatMapWithProgram sP ((projectFirst RB _).comp (getDP (entProgram NB) (inProgram ((windowsProgram b).comp (programP rP))) (winfo b [])))

theorem cutWordP_run (sP : Program J (List ℕ) eJ LNB) (x : J) :
    (cutWordP rP b sP).run x = (sP.run x).flatMap fun q => ((rP.run x).program.word q).take b := by
  simp only [cutWordP, flatMapWithProgram_run, Program.comp_run, projectFirst_run, getDP_run, entProgram_run, inProgram_run,
    windowsProgram_run, programP_run]
  congr 1
  funext q
  rw [windowsOf_getD]
  rfl

/-- The number of letters of the word of a list of nodes. -/
def lenWordP (sP : Program J (List ℕ) eJ LNB) : Program J ℕ eJ NB :=
  naturalListSum.comp (mapWithProgram sP (getDP (entProgram NB) (inProgram (wordLensProgram.comp (programP rP))) 0))

theorem lenWordP_run (sP : Program J (List ℕ) eJ LNB) (x : J) :
    (lenWordP rP sP).run x = (legWord (rP.run x).program (sP.run x)).length := by
  simp only [lenWordP, Program.comp_run, naturalListSum_run, mapWithProgram_run, getDP_run, entProgram_run, inProgram_run,
    wordLensProgram_run, programP_run]
  unfold legWord
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro q _
  rw [word_length]

/-- **The words of a fixed tensor**, when the catalogue names it and its words have at most `b` letters. -/
def fixedWordsP : Program J (Option (Word × Word)) eJ (optionBitEncoding UVB) :=
  let F := nodeFP rP iP
  let t := getDP (natProgram 0) ((projectFirst LNB _).comp ((projectSecond NB _).comp F)) 0
  let s := (projectFirst LNB _).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp F))
  let g := (projectFirst LNB _).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp
    ((projectSecond NB _).comp F)))
  let ls := cutWordP rP b s
  let lg := cutWordP rP b g
  ifProgram (andP (leP (addP (lenWordP rP s) (lenWordP rP g)) (natProgram b))
      (andP (isNatProgram jProgram 0) ((optionIsSome NB).comp (fixedP.comp (t.fanout (ls.fanout lg))))))
    ((optionSome UVB).comp ((flatMapWithProgram ls (wlP.comp (entProgram PB))).fanout (flatMapWithProgram lg (wlP.comp (entProgram PB)))))
    (constant eJ _ none)

/-- **The words of the local tensor of a node as a program**: of a fixed tensor, of a detached tree (`detP`). -/
def legWordsP : Program J (Option (Word × Word)) eJ (optionBitEncoding UVB) :=
  let t := (projectFirst NB _).comp (nodeFP rP iP)
  ifProgram (orB (isNatProgram t 0) (isNatProgram t 8)) (fixedWordsP rP iP jProgram fixedP wlP b)
    (ifProgram (isNatProgram t 10) detP (constant eJ _ none))

theorem legWordsP_run (x : J) (hfix : ∀ t u v, fixedP.run (t, (u, v)) = (Cat.fixed t u v).map Fin.val)
    (hwl : ∀ a, wlP.run a = Cat.wl a)
    (hb : ∀ e ∈ (rP.run x).exprs, match e with
      | .fixed _ s g => (legWord (rP.run x).program s).length + (legWord (rP.run x).program g).length ≤ b
      | .fixedMap _ s g => (legWord (rP.run x).program s).length + (legWord (rP.run x).program g).length ≤ b
      | _ => True)
    (hdet : ∀ t w, (rP.run x).exprs.getD (iP.run x) (.cup 0) = .detached t w →
      detP.run x = Record.legWords Cat K (rP.run x) (iP.run x) (jProgram.run x)) :
    (legWordsP rP iP jProgram fixedP wlP b detP).run x = Record.legWords Cat K (rP.run x) (iP.run x) (jProgram.run x) := by
  have hmem : ∀ e, (rP.run x).exprs.getD (iP.run x) (.cup 0) = e → e ≠ .cup 0 → e ∈ (rP.run x).exprs := by
    intro e he hne
    by_cases hi : iP.run x < (rP.run x).exprs.length
    · rw [← he, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at he; exact absurd he.symm hne
  have hfw : ∀ s g, (legWord (rP.run x).program s).length + (legWord (rP.run x).program g).length ≤ b →
      ∀ (sP gP : Program J (List ℕ) eJ LNB), sP.run x = s → gP.run x = g →
      ((cutWordP rP b sP).run x = legWord (rP.run x).program s ∧ (cutWordP rP b gP).run x = legWord (rP.run x).program g) := by
    intro s g hsg sP gP hs hg
    rw [cutWordP_run, cutWordP_run, hs, hg]
    constructor
    · exact legWordW_eq' b _ s (by omega)
    · exact legWordW_eq' b _ g (by omega)
  have hflat : ∀ w : Word, w.flatMap (fun a => wlP.run a) = Cat.flatW w := by
    intro w; unfold PlusCatalogue.flatW; congr 1; funext a; exact hwl a
  have hnode0 : (getDP iP (exprsP rP) (.cup 0)).run x = (rP.run x).exprs.getD (iP.run x) (.cup 0) := by
    simp only [getDP_run, exprsP_run]
  unfold legWordsP fixedWordsP Record.legWords
  simp only [ifProgram_run, orB, isNatProgram_run, Program.comp_run, nodeFP, enodeFieldsP_run, hnode0, getDP_run, exprsP_run,
    projectFirst_run,
    projectSecond_run, constant_run, andP_run, leP_run, addP_run, lenWordP_run, natProgram_run, optionIsSome_run,
    Program.fanout_run, hfix, optionSome_run, flatMapWithProgram_run, entProgram_run, hflat, cutWordP_run]
  generalize hN : (rP.run x).exprs.getD (iP.run x) (.cup 0) = N at hdet hmem ⊢
  cases N with
  | detached t w =>
      rw [hdet t w rfl, Record.legWords, hN]
      simp [ENode.fields]
  | fixed t s g =>
      have hsg := hb _ (hmem _ rfl (by simp))
      simp only at hsg
      have h1 := legWordW_eq' b (rP.run x).program s (by omega)
      have h2 := legWordW_eq' b (rP.run x).program g (by omega)
      simp only [ENode.fields, h1, h2]
      by_cases hj : jProgram.run x = 0 <;> simp [hj, hsg, Option.isSome_map]
  | fixedMap t s g =>
      have hsg := hb _ (hmem _ rfl (by simp))
      simp only at hsg
      have h1 := legWordW_eq' b (rP.run x).program s (by omega)
      have h2 := legWordW_eq' b (rP.run x).program g (by omega)
      simp only [ENode.fields, h1, h2]
      by_cases hj : jProgram.run x = 0 <;> simp [hj, hsg, Option.isSome_map]
  | _ => simp [ENode.fields]

/-- **The start of a run at the leg `o` of the local tensor `j` of the node `i`, as a program.** -/
def legStartP : Program J Bool eJ BB := startOfWordsP Cat (legWordsP rP iP jProgram fixedP wlP b detP) oP

theorem legStartP_run (x : J) (hfix : ∀ t u v, fixedP.run (t, (u, v)) = (Cat.fixed t u v).map Fin.val)
    (hwl : ∀ a, wlP.run a = Cat.wl a)
    (hb : ∀ e ∈ (rP.run x).exprs, match e with
      | .fixed _ s g => (legWord (rP.run x).program s).length + (legWord (rP.run x).program g).length ≤ b
      | .fixedMap _ s g => (legWord (rP.run x).program s).length + (legWord (rP.run x).program g).length ≤ b
      | _ => True)
    (hdet : ∀ t w, (rP.run x).exprs.getD (iP.run x) (.cup 0) = .detached t w →
      detP.run x = Record.legWords Cat K (rP.run x) (iP.run x) (jProgram.run x)) :
    (legStartP Cat rP iP jProgram oP fixedP wlP b detP).run x =
      Record.runStarts Cat K (rP.run x) (iP.run x) (jProgram.run x) (oP.run x) := by
  rw [legStartP, startOfWordsP_run, legWordsP_run Cat K rP iP jProgram fixedP wlP b detP x hfix hwl hb hdet, runStarts_eq]

end Fixed

end SymPlGH.Paper.Section14Record
