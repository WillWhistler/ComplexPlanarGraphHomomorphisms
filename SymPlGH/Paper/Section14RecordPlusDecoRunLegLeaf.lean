module

public import SymPlGH.Paper.Section14RecordPlusDecoRunTrace

/-!
# The leaf letter that a leg carries, as a program (Section 14.10)

The leaf letter at the letter `o` of the string of a list of nodes (`PlusCatalogue.traceList`) is the leaf letter at
the letter that is left of `o` in the first node whose string reaches it (`traceListPos`, by a fold over the nodes
with their numbers of letters). The leaf letter that a leg carries (`Record.legLeaf`) is read at the source or the
target of a fixed tensor, and at a readout leaf of a detached tree (`legLeafP`).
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
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run subP subP_run)

/-! ## The node of a letter of a list of nodes -/

/-- The state of the search: the letter left, the node and letter found. -/
abbrev PState := ℕ × Option (ℕ × ℕ)

/-- **One step of the search** over a node with its number of letters. -/
def posStep (st : PState) (e : ℕ × ℕ) : PState :=
  match st.2 with
  | some _ => st
  | none => if st.1 < e.2 then (0, some (e.1, st.1)) else (st.1 - e.2, none)

variable {P : PlusData} (Cat : PlusCatalogue P)

theorem foldl_posStep_some : ∀ (l : List (ℕ × ℕ)) (st : PState) (x : ℕ × ℕ), st.2 = some x →
    l.foldl posStep st = st
  | [], _, _, _ => rfl
  | e :: l, st, x, h => by
      rw [List.foldl_cons, show posStep st e = st by simp [posStep, h]]
      exact foldl_posStep_some l st x h

/-- **The search finds the node and the letter at which the descent of `traceList` starts.** -/
theorem traceList_eq (ws : WordProgram) : ∀ (s : List ℕ) (o : ℕ),
    Cat.traceList ws s o = ((s.map fun n => (n, Cat.flatLen ws n)).foldl posStep (o, none)).2.bind
      fun nk => Cat.traceLeaf ws (nk.1 + 1) nk.1 nk.2
  | [], o => rfl
  | n :: s, o => by
      rw [PlusCatalogue.traceList, List.map_cons, List.foldl_cons]
      by_cases h : o < Cat.flatLen ws n
      · rw [if_pos h, show posStep (o, none) (n, Cat.flatLen ws n) = (0, some (n, o)) by simp [posStep, h],
          foldl_posStep_some _ _ (n, o) rfl]
        rfl
      · rw [if_neg h, show posStep (o, none) (n, Cat.flatLen ws n) = (o - Cat.flatLen ws n, none) by
          simp [posStep, h], traceList_eq ws s]

/-- The encoding of a state of the search. -/
abbrev PSB : BitEncoding PState := prodBitEncoding NB (optionBitEncoding (prodBitEncoding NB NB))

/-- **One step of the search as a program.** -/
def posStepP : Program (PState × (ℕ × ℕ)) PState (prodBitEncoding PSB (prodBitEncoding NB NB)) PSB :=
  let st : Program _ PState (prodBitEncoding PSB (prodBitEncoding NB NB)) PSB := projectFirst _ _
  let o := (projectFirst NB _).comp st
  let n := (projectFirst NB NB).comp (projectSecond PSB _)
  let L := (projectSecond NB NB).comp (projectSecond PSB _)
  ifProgram ((optionIsSome (prodBitEncoding NB NB)).comp ((projectSecond NB _).comp st)) st
    (ifProgram (ltP o L) ((natProgram 0).fanout ((optionSome (prodBitEncoding NB NB)).comp (n.fanout o)))
      ((subP o L).fanout (constant _ (optionBitEncoding (prodBitEncoding NB NB)) none)))

theorem posStepP_run (st : PState) (e : ℕ × ℕ) : posStepP.run (st, e) = posStep st e := by
  obtain ⟨o, r⟩ := st
  unfold posStepP posStep
  cases r with
  | some x => simp [constant_run]
  | none => by_cases h : o < e.2 <;> simp [constant_run, h] <;> omega

theorem posStepP_size (st : PState) (e : ℕ × ℕ) :
    PSB.size (posStepP.run (st, e)) ≤ PSB.size st + 4 * (prodBitEncoding NB NB).size e + 10 := by
  rw [posStepP_run]
  obtain ⟨o, r⟩ := st
  obtain ⟨n, L⟩ := e
  have h0 : natBitEncoding.size 0 ≤ 1 := by decide
  have hs := natSize_sub_le o L
  cases r with
  | some x => simp only [posStep]; omega
  | none =>
      simp only [posStep]
      by_cases h : o < L <;>
        simp only [h, ↓reduceIte, PSB, prodBitEncoding_size, optionBitEncoding_size_none, optionBitEncoding_size_some,
          CompileProg.NB, Section14Record.NB] <;> omega

/-- **The search as a program**, on the letter and the nodes with their numbers of letters. -/
def posFoldP : Program (PState × List (ℕ × ℕ)) PState (prodBitEncoding PSB (listBitEncoding (prodBitEncoding NB NB)))
    PSB :=
  linFold PSB (prodBitEncoding NB NB) posStepP 4 10 posStepP_size

theorem posFoldP_run (st : PState) (l : List (ℕ × ℕ)) : posFoldP.run (st, l) = l.foldl posStep st := by
  rw [posFoldP, linFold_run]
  congr 1
  funext s x
  exact posStepP_run s x

/-! ## The leaf letter of a leg -/

section Leg

open SymPlGH.Evaluation.Odd.Record.EvenProg (optCaseE optCaseE_run leP leP_run)
open SymPlGH.Record.Direct.CoreProg (lookupDP lookupDP_run)

variable {J : Type} {eJ : BitEncoding J} (rP : Program J Record eJ recordData)
  (flP : Program J (List ℕ) eJ (listBitEncoding NB)) (iP jProgram oP : Program J ℕ eJ NB)
  (rdP : Program (RTree × J) (List (ℕ × ℕ)) (prodBitEncoding rtreeBits eJ) (listBitEncoding (prodBitEncoding NB NB)))

/-- The nodes of a list with their numbers of letters. -/
abbrev withLensP (sP : Program J (List ℕ) eJ LNB) : Program J (List (ℕ × ℕ)) eJ (listBitEncoding (prodBitEncoding NB NB)) :=
  mapWithProgram sP ((entProgram NB).fanout (getDP (entProgram NB) (inProgram flP) 0))

/-- **The leaf letter at a letter of the string of a list of nodes, as a program.** -/
def traceListP (sP : Program J (List ℕ) eJ LNB) (kP : Program J ℕ eJ NB) :
    Program J (Option (ℕ × ℕ)) eJ (optionBitEncoding (prodBitEncoding NB NB)) :=
  optCaseE ((projectSecond NB _).comp (posFoldP.comp ((kP.fanout (constant eJ (optionBitEncoding (prodBitEncoding NB NB))
      none)).fanout (withLensP flP sP))))
    (traceLeafP (inProgram (programP rP)) (inProgram flP) ((projectFirst NB NB).comp (entProgram _)) ((projectSecond NB NB).comp (entProgram _)))
    (constant eJ _ none)

theorem traceListP_run (sP : Program J (List ℕ) eJ LNB) (kP : Program J ℕ eJ NB) (x : J)
    (hfl : ∀ a, (flP.run x).getD a 0 = Cat.flatLen (rP.run x).program a) :
    (traceListP rP flP sP kP).run x = Cat.traceList (rP.run x).program (sP.run x) (kP.run x) := by
  rw [traceList_eq]
  unfold traceListP
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, constant_run, posFoldP_run, projectSecond_run, mapWithProgram_run,
    entProgram_run, getDP_run, inProgram_run, hfl]
  cases h : ((List.map (fun n => (n, Cat.flatLen (rP.run x).program n)) (sP.run x)).foldl posStep (kP.run x, none)).2 with
  | none => simp [h, constant_run]
  | some nk =>
      have hm : ((sP.run x).map fun a => (a, (flP.run x).getD a 0)) =
          (sP.run x).map fun n => (n, Cat.flatLen (rP.run x).program n) := by
        apply List.map_congr_left; intro a _; rw [hfl]
      simp only [hm, h, Option.bind_some]
      rw [traceLeafP_run Cat (inProgram (programP rP)) (inProgram flP) _ _ (nk, x) hfl]
      rfl

theorem length_flatW_legWord (ws : WordProgram) (s : List ℕ) :
    (Cat.flatW (legWord ws s)).length = (s.map fun n => Cat.flatLen ws n).sum := by
  induction s with
  | nil => rfl
  | cons n s ih =>
      simp only [legWord, PlusCatalogue.flatW, List.flatMap_cons, List.flatMap_append, List.length_append,
        List.map_cons, List.sum_cons, PlusCatalogue.flatLen] at ih ⊢
      rw [ih]

/-- **The leaf letter that the leg `o` of the local tensor `j` of the node `i` carries, as a program.** -/
def legLeafP : Program J (Option (ℕ × ℕ)) eJ (optionBitEncoding (prodBitEncoding NB NB)) :=
  let F := enodeFieldsP (getDP iP (exprsP rP) (.cup 0))
  let t := (projectFirst NB _).comp F
  let s := (projectFirst LNB _).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp F))
  let g := (projectFirst LNB _).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp
    ((projectSecond NB _).comp F)))
  let tr := (optionGetD rtreeBits (.corner 0)).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp
    ((projectSecond LNB _).comp ((projectSecond NB _).comp F))))
  let Ls := naturalListSum.comp (mapWithProgram s (getDP (entProgram NB) (inProgram flP) 0))
  let none' := constant eJ (optionBitEncoding (prodBitEncoding NB NB)) none
  let tbl : Program J (List (ℕ × Option ℕ)) eJ (listBitEncoding (prodBitEncoding NB (optionBitEncoding NB))) :=
    mapWithProgram (rdP.comp (tr.fanout (Program.identity eJ)))
      (((projectFirst NB NB).comp (entProgram _)).fanout ((optionSome NB).comp ((projectSecond NB NB).comp (entProgram _))))
  ifProgram (orB (isNatProgram t 0) (isNatProgram t 8))
    (ifProgram (isNatProgram jProgram 0)
      (ifProgram (ltP oP Ls) (traceListP rP flP s oP) (traceListP rP flP g (subP oP Ls)))
      none')
    (ifProgram (isNatProgram t 10)
      (optCaseE (lookupDP jProgram tbl (constant eJ (optionBitEncoding NB) none))
        (ifProgram (leP (natProgram 1) (inProgram oP))
          (traceLeafP (inProgram (programP rP)) (inProgram flP) (entProgram NB) (subP (getDP (entProgram NB) (inProgram flP) 0) (inProgram oP)))
          (constant _ _ none))
        none')
      none')

theorem find?_lookup (l : List (ℕ × ℕ)) (j : ℕ) :
    ((l.map fun jp => (jp.1, some jp.2)).lookup j).getD none = (l.find? fun jp => jp.1 = j).map Prod.snd := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases h : a.1 = j
      · simp [List.lookup, List.find?, h]
      · have : (j == a.1) = false := by simp; omega
        simp [List.lookup, List.find?, h, this, ih]

theorem legLeafP_run (x : J)
    (hfl : ∀ a, (flP.run x).getD a 0 = Cat.flatLen (rP.run x).program a)
    (hrd : ∀ t, rdP.run (t, x) = (RTree.readoutLegs (rP.run x).program t 2).1) :
    (legLeafP rP flP iP jProgram oP rdP).run x = Record.legLeaf Cat (rP.run x) (iP.run x) (jProgram.run x) (oP.run x) := by
  have hL : ∀ sl : List ℕ, ((sl.map fun a => (flP.run x).getD a 0)).sum =
      (Cat.flatW (legWord (rP.run x).program sl)).length := by
    intro sl; rw [length_flatW_legWord]; congr 1; apply List.map_congr_left; intro a _; rw [hfl]
  have hT := fun (sP : Program J (List ℕ) eJ LNB) (kP : Program J ℕ eJ NB) => traceListP_run Cat rP flP sP kP x hfl
  unfold legLeafP Record.legLeaf
  simp only [ifProgram_run, isNatProgram_run, Program.comp_run, getDP_run, exprsP_run, enodeFieldsP_run, orB, constant_run,
    hT, ltP_run, subP_run, naturalListSum_run, mapWithProgram_run, entProgram_run, inProgram_run, hL, projectFirst_run,
    projectSecond_run, optCaseE_run, lookupDP_run, Program.fanout_run, Program.identity_run, optionGetD_run, hrd,
    optionSome_run]
  generalize (rP.run x).exprs.getD (iP.run x) (.cup 0) = N
  cases N with
  | fixed t s g =>
      by_cases hj : jProgram.run x = 0
      · by_cases ho : oP.run x < (Cat.flatW (legWord (rP.run x).program s)).length <;> simp [ENode.fields, hj, ho]
      · simp [ENode.fields, hj]
  | fixedMap t s g =>
      by_cases hj : jProgram.run x = 0
      · by_cases ho : oP.run x < (Cat.flatW (legWord (rP.run x).program s)).length <;> simp [ENode.fields, hj, ho]
      · simp [ENode.fields, hj]
  | detached t w =>
      simp (config := { decide := true }) only [ENode.fields, Option.getD_some, ↓reduceIte, Bool.false_eq_true]
      rw [find?_lookup]
      cases hf : (RTree.readoutLegs (rP.run x).program t 2).1.find? (fun jp => decide (jp.1 = jProgram.run x)) with
      | none => rfl
      | some jp =>
          simp only [Option.map_some, leP_run, natProgram_run, inProgram_run]
          by_cases ho : 1 ≤ oP.run x
          · simp only [ho, decide_true, ↓reduceIte]
            rw [traceLeafP_run Cat (inProgram (programP rP)) (inProgram flP) _ _ (jp.2, x) hfl]
            simp only [subP_run, getDP_run, entProgram_run, inProgram_run, hfl]
            rfl
          · simp [ho]
  | _ => simp [ENode.fields]

end Leg

end SymPlGH.Paper.Section14Record
