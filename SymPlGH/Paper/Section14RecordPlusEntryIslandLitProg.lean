module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandLit

/-!
# The island sites on the output form, as a program (Section 14.10; Lemma 14.37)

The island sites on the output form of the pass over the tokens (`islandSitesN`) are computed by a program from the
local tensors, the decoders and a program of the forced coupons (`islandSitesNP`, `islandSitesNP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run takeP takeP_run
  enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run isNatProgram
  isNatProgram_run)

variable {d : ℕ}

set_option hygiene false in
local notation "LBB" => listBitEncoding BB
set_option hygiene false in
local notation "ONB" => optionBitEncoding NB
set_option hygiene false in
local notation "LONB" => listBitEncoding (optionBitEncoding NB)

section Helpers

variable {Z : Type} {eZ : BitEncoding Z}

/-- The marked entries of a list of marks, as a program. -/
def filterTrueP (l : Program Z (List Bool) eZ LBB) : Program Z (List Bool) eZ LBB :=
  flatMapWithProgram l (ifProgram (entProgram BB) (singleProgram (entProgram BB)) (constant _ LBB []))

@[simp] theorem filterTrueP_run (l : Program Z (List Bool) eZ LBB) (z : Z) :
    (filterTrueP l).run z = (l.run z).filter id := by
  simp only [filterTrueP, flatMapWithProgram_run, ifProgram_run, entProgram_run, singleProgram_run, constant_run]
  induction l.run z with
  | nil => rfl
  | cons b l ih => cases b <;> simp_all [List.filter_cons]

/-- The marks of the source legs of a local tensor. -/
abbrev srcFlP (u : Program Z UUnit eZ uunitBits) : Program Z (List Bool) eZ LBB :=
  (projectFirst LBB LBB).comp ((projectSecond NB _).comp u)
/-- The marks of the target legs of a local tensor. -/
abbrev tgtFlP (u : Program Z UUnit eZ uunitBits) : Program Z (List Bool) eZ LBB :=
  (projectSecond LBB LBB).comp ((projectSecond NB _).comp u)
/-- The coupon of a local tensor. -/
abbrev cpnP (u : Program Z UUnit eZ uunitBits) : Program Z ℕ eZ NB := (projectFirst NB _).comp u

/-- The variables of a local tensor, one mark each, as a program. -/
def unitMarksP (u : Program Z UUnit eZ uunitBits) : Program Z (List Bool) eZ LBB :=
  appP (appP (filterTrueP (srcFlP u)) (constant _ LBB [true])) (filterTrueP (tgtFlP u))

@[simp] theorem unitMarksP_run (u : Program Z UUnit eZ uunitBits) (z : Z) :
    (unitMarksP u).run z = unitMarks (u.run z) := by
  simp [unitMarksP, unitMarks, Program.comp_run, projectFirst_run, projectSecond_run]

/-- The position of the variable of an output of a listed readout, as a program. -/
def outPosNP (off : Program Z ℕ eZ NB) (u : Program Z UUnit eZ uunitBits) (o : Program Z ℕ eZ NB) :
    Program Z (Option ℕ) eZ ONB :=
  ifProgram (getDP o (tgtFlP u) false)
    ((optionSome NB).comp (addP (addP (addP off (lengthProgram (filterTrueP (srcFlP u)))) (natProgram 1))
      (lengthProgram (filterTrueP (takeP o (tgtFlP u))))))
    (constant _ ONB none)

@[simp] theorem outPosNP_run (off : Program Z ℕ eZ NB) (u : Program Z UUnit eZ uunitBits) (o : Program Z ℕ eZ NB)
    (z : Z) : (outPosNP off u o).run z = outPosN (off.run z) (u.run z) (o.run z) := by
  simp only [outPosNP, outPosN, ifProgram_run, getDP_run, Program.comp_run, projectFirst_run, projectSecond_run,
    optionSome_run, addP_run, lengthProgram_run, filterTrueP_run, takeP_run, natProgram_run, constant_run]

/-- The sources of the variables of a decoder, read off a listed readout, as a program. -/
def decoderSrcNP (ru : Program Z (Option (ℕ × UUnit)) eZ (optionBitEncoding (prodBitEncoding NB uunitBits)))
    (marks : Program Z (List Bool) eZ LBB) : Program Z (List (Option ℕ)) eZ LONB :=
  optCase ru (0, (0, [], []))
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP
      ((optionSome NB).comp (addP ((projectFirst NB _).comp (projectFirst _ eZ))
        (lengthProgram (filterTrueP (srcFlP ((projectSecond NB _).comp (projectFirst _ eZ)))))))
      (mapWithProgram (enumProgram (inProgram marks))
        (outPosNP (inProgram ((projectFirst NB _).comp (projectFirst _ eZ)))
          (inProgram ((projectSecond NB _).comp (projectFirst _ eZ))) ((projectFirst NB BB).comp (entProgram _)))))
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (constant _ ONB none) (mapWithProgram marks (constant _ ONB none)))

@[simp] theorem decoderSrcNP_run (ru : Program Z (Option (ℕ × UUnit)) eZ (optionBitEncoding (prodBitEncoding NB uunitBits)))
    (marks : Program Z (List Bool) eZ LBB) (z : Z) :
    (decoderSrcNP ru marks).run z = decoderSrcN (ru.run z) (marks.run z) := by
  unfold decoderSrcNP
  rw [optCase_run]
  cases ru.run z with
  | none => simp [decoderSrcN, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run]
  | some p =>
      obtain ⟨off, u⟩ := p
      simp only [decoderSrcN, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, Program.comp_run, optionSome_run,
        addP_run, projectFirst_run, projectSecond_run, lengthProgram_run, filterTrueP_run, mapWithProgram_run, enumProgram_run,
        inProgram_run, outPosNP_run, entProgram_run, List.cons.injEq, true_and]
      apply List.ext_getElem (by simp)
      intro j h₁ h₂
      simp

end Helpers

section Main

variable {X : Type} {eX : BitEncoding X} (fcP : Program ℕ Bool NB BB) (fcN : ℕ → Bool) (hfcP : ∀ k, fcP.run k = fcN k)
  (Uo : Program X (List UUnit) eX (listBitEncoding uunitBits))
  (Do : Program X (List (ℕ × List Bool)) eX (listBitEncoding (prodBitEncoding NB LBB)))

/-- The forced labels of the variables of the local tensors, as a program. -/
def unitsForcedNP (c₁ : Fin d) : Program X (List (Option (Fin d))) eX
    (listBitEncoding (optionBitEncoding (finBitEncoding d))) :=
  flatMapWithProgram Uo
    (appP (appP (mapWithProgram (filterTrueP (srcFlP (entProgram uunitBits))) (constant _ (optionBitEncoding (finBitEncoding d)) none))
      (singleProgram (ifProgram (fcP.comp (cpnP (entProgram uunitBits))) (constant _ _ (some c₁)) (constant _ _ none))))
      (mapWithProgram (filterTrueP (tgtFlP (entProgram uunitBits))) (constant _ (optionBitEncoding (finBitEncoding d)) none)))

include hfcP in
theorem unitsForcedNP_run (c₁ : Fin d) (x : X) :
    (unitsForcedNP fcP Uo c₁).run x = unitsForcedN fcN c₁ (Uo.run x) := by
  simp [unitsForcedNP, unitsForcedN, hfcP, ifProgram_run]

/-- The listed readouts with the positions of their first variables, as a program. -/
def readoutsNP : Program X (List (ℕ × UUnit)) eX (listBitEncoding (prodBitEncoding NB uunitBits)) :=
  flatMapWithProgram (enumProgram Uo)
    (ifProgram (fcP.comp (cpnP ((projectSecond NB uunitBits).comp (entProgram _)))) (constant _ _ [])
      (singleProgram ((lengthProgram (flatMapWithProgram (takeP ((projectFirst NB uunitBits).comp (entProgram _)) (inProgram Uo))
          (unitMarksP (entProgram uunitBits)))).fanout ((projectSecond NB uunitBits).comp (entProgram _)))))

include hfcP in
theorem readoutsNP_run (x : X) : (readoutsNP fcP Uo).run x = readoutsN fcN (Uo.run x) := by
  simp only [readoutsNP, readoutsN, flatMapWithProgram_run, enumProgram_run, ifProgram_run, Program.comp_run, projectSecond_run,
    projectFirst_run, entProgram_run, hfcP, constant_run, singleProgram_run, Program.fanout_run, lengthProgram_run, takeP_run, inProgram_run,
    unitMarksP_run, unitOff]

/-- The bank start on the output form, as a program. -/
def bankSrcNP : Program X (List (Option ℕ)) eX LONB :=
  let u0 := getDP (natProgram 0) Uo (0, [], [])
  ifProgram (isNatProgram (lengthProgram Uo) 0) (constant _ LONB [])
    (ifProgram (fcP.comp (cpnP u0))
      (flatMapWithProgram (enumProgram (srcFlP u0))
        (ifProgram ((projectSecond NB BB).comp (entProgram _))
          (singleProgram ((optionSome NB).comp (lengthProgram (filterTrueP (takeP ((projectFirst NB BB).comp (entProgram _))
            (inProgram (srcFlP u0)))))))
          (constant _ LONB [])))
      (constant _ LONB []))

include hfcP in
theorem bankSrcNP_run (x : X) : (bankSrcNP fcP Uo).run x = bankSrcN fcN (Uo.run x) := by
  unfold bankSrcNP
  cases h : Uo.run x with
  | nil => simp [h, ifProgram_run, bankSrcN]
  | cons u U =>
      simp only [ifProgram_run, isNatProgram_run, lengthProgram_run, h, List.length_cons, Nat.add_one_ne_zero, decide_false,
        Bool.false_eq_true, ↓reduceIte, Program.comp_run, getDP_run, natProgram_run, List.getD_cons_zero, hfcP,
        projectFirst_run, bankSrcN]
      split_ifs
      · simp only [flatMapWithProgram_run, enumProgram_run, Program.comp_run, projectSecond_run, projectFirst_run, entProgram_run,
          ifProgram_run, singleProgram_run, optionSome_run, lengthProgram_run, filterTrueP_run, takeP_run, inProgram_run, getDP_run, natProgram_run,
          h, List.getD_cons_zero, constant_run]
      · rfl

/-- **The island sites on the output form**, as a program. -/
def islandSitesNP (c₁ : Fin d) : Program X (List (Option ℕ) × List (Option (Fin d))) eX
    (prodBitEncoding LONB (listBitEncoding (optionBitEncoding (finBitEncoding d)))) :=
  (appP (bankSrcNP fcP Uo)
    (flatMapWithProgram (enumProgram Do)
      (decoderSrcNP (getDP ((projectFirst NB _).comp (entProgram _))
          (mapWithProgram (inProgram (readoutsNP fcP Uo)) ((optionSome (prodBitEncoding NB uunitBits)).comp (entProgram _))) none)
        ((projectSecond NB LBB).comp ((projectSecond NB _).comp (entProgram _)))))).fanout
    (unitsForcedNP fcP Uo c₁)

include hfcP in
theorem islandSitesNP_run (c₁ : Fin d) (x : X) :
    (islandSitesNP fcP Uo Do c₁).run x = islandSitesN fcN c₁ (Uo.run x) (Do.run x) := by
  simp only [islandSitesNP, islandSitesN, Program.fanout_run, appP_run, bankSrcNP_run fcP fcN hfcP,
    unitsForcedNP_run fcP fcN hfcP, flatMapWithProgram_run, enumProgram_run, decoderSrcNP_run, getDP_run, Program.comp_run,
    projectFirst_run, projectSecond_run, entProgram_run, mapWithProgram_run, inProgram_run, readoutsNP_run fcP fcN hfcP,
    optionSome_run]
  congr 2
  apply List.flatMap_congr
  intro p _
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (readoutsN fcN (Uo.run x))[p.1]? <;> rfl

end Main

end SymPlGH.Paper.Section14Record
