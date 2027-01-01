module

public import SymPlGH.Paper.Section14RecordProgramClearSecs

/-!
# The machines of the sectors of a cleared tree (proof of Theorem 14.10, `Clearing`)

The contour of the chains with their gaps (`chainToksP`), the tagged tokens (`secTagsP`), a sector (`secOfP`), the
items of a sector (`secItemsP`) and the cups of a sector at their letters (`secCupsP`, by `secCups_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run takeP takeP_run filterWithProgram filterWithProgram_run
  wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  subP subP_run isNatProgram isNatProgram_run ltP ltP_run)

/-! ## The cups of a sector -/

/-- The letters of a token: those of the string of an item, none otherwise. -/
def clearTokLen (ws : WordProgram) : CTok → ℕ
  | .item it => (ws.word it.node).length
  | _ => 0

/-- The cup of a token at the letter `m`: a gap below a stack. -/
def tokCup (ws : WordProgram) (m : ℕ) : CTok → List (ℕ × ℕ)
  | .gap (some q) => [(m - (ws.word q).length, q)]
  | _ => []

@[simp] theorem tokLen_item (ws : WordProgram) (it : RItem) : clearTokLen ws (.item it) = (ws.word it.node).length := rfl
@[simp] theorem tokLen_corner (ws : WordProgram) (c : ℕ) : clearTokLen ws (.corner c) = 0 := rfl
@[simp] theorem tokLen_gap (ws : WordProgram) (g : Option ℕ) : clearTokLen ws (.gap g) = 0 := by cases g <;> rfl
@[simp] theorem tokCup_item (ws : WordProgram) (m : ℕ) (it : RItem) : tokCup ws m (.item it) = [] := rfl
@[simp] theorem tokCup_corner (ws : WordProgram) (m c : ℕ) : tokCup ws m (.corner c) = [] := rfl
@[simp] theorem tokCup_none (ws : WordProgram) (m : ℕ) : tokCup ws m (.gap none) = [] := rfl
@[simp] theorem tokCup_some (ws : WordProgram) (m q : ℕ) :
    tokCup ws m (.gap (some q)) = [(m - (ws.word q).length, q)] := rfl

theorem mapIdx_flatMap_cons {α β : Type} (a : α) (l : List α) (F : ℕ × α → List β) :
    ((a :: l).mapIdx fun k t => (k, t)).flatMap F =
      F (0, a) ++ (l.mapIdx fun k t => (k, t)).flatMap fun p => F (p.1 + 1, p.2) := by
  rw [mapIdx_pair_cons, List.flatMap_cons, List.flatMap_map]

/-- **The cups of a sector in closed form**: each gap below a stack at the letters of the items before it. -/
theorem secCups_eq (ws : WordProgram) : ∀ (s : List CTok) (n : ℕ), secCups ws s n =
    (s.mapIdx fun k t => (k, t)).flatMap fun p => tokCup ws (n + ((s.take p.1).map (clearTokLen ws)).sum) p.2
  | [], _ => rfl
  | t :: rest, n => by
    rw [mapIdx_flatMap_cons]
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.map_cons,
      List.sum_cons]
    rcases t with it | c | _ | q
    · rw [secCups, secCups_eq ws rest]
      simp only [tokCup_item, tokLen_item, List.nil_append, Nat.add_assoc]
    · change secCups ws rest n = _
      rw [secCups_eq ws rest]
      simp only [tokCup_corner, tokLen_corner, List.nil_append, Nat.zero_add]
    · change secCups ws rest n = _
      rw [secCups_eq ws rest]
      simp only [tokCup_none, tokLen_gap, List.nil_append, Nat.zero_add]
    · rw [secCups, secCups_eq ws rest]
      simp only [tokCup_some, tokLen_gap, List.singleton_append, Nat.zero_add, Nat.add_zero]

/-! ## Machines of tokens -/

section Tok

variable {J : Type} {eJ : BitEncoding J} (t : Program J CTok eJ cTokBits)

/-- The tag of a token. -/
def tokTagP : Program J ℕ eJ NB := (projectFirst NB LNB).comp (cTokCodeP t)
/-- A number of a token. -/
def tokNumP (k : ℕ) : Program J ℕ eJ NB := getDP (natProgram k) ((projectSecond NB LNB).comp (cTokCodeP t)) 0

@[simp] theorem tokTagP_run (j : J) : (tokTagP t).run j = (t.run j).code.1 := rfl
@[simp] theorem tokNumP_run (k : ℕ) (j : J) : (tokNumP t k).run j = (t.run j).code.2.getD k 0 := by simp [tokNumP]

theorem isCorner_code (x : CTok) : x.isCorner = decide (x.code.1 = 1) := by
  rcases x with _ | _ | _ | _ <;> simp [CTok.isCorner, CTok.code]

/-- A corner leaf. -/
def isCornerP : Program J Bool eJ BB := isNatProgram (tokTagP t) 1

@[simp] theorem isCornerP_run (j : J) : (isCornerP t).run j = (t.run j).isCorner := by
  simp only [isCornerP, isNatProgram_run, tokTagP_run, isCorner_code]
  exact decide_eq_decide.mpr Iff.rfl

theorem tokLen_code (ws : WordProgram) (x : CTok) :
    clearTokLen ws x = if x.code.1 = 0 then (wordLens ws).getD (x.code.2.getD 2 0) 0 else 0 := by
  rcases x with ⟨k, s, p⟩ | _ | _ | _ <;> simp [clearTokLen, CTok.code, word_length]

/-- The letters of a token. -/
def tokLenP (ws : Program J WordProgram eJ programBits) : Program J ℕ eJ NB :=
  ifProgram (isNatProgram (tokTagP t) 0) (getDP (tokNumP t 2) (SymPlGH.Record.Direct.CoreProg.wordLensProgram.comp ws) 0) (natProgram 0)

@[simp] theorem tokLenP_run (ws : Program J WordProgram eJ programBits) (j : J) :
    (tokLenP t ws).run j = clearTokLen (ws.run j) (t.run j) := by
  rw [tokLen_code]
  simp only [tokLenP, ifProgram_run, isNatProgram_run, tokTagP_run, getDP_run, tokNumP_run, Program.comp_run,
    Function.comp_apply, SymPlGH.Record.Direct.CoreProg.wordLensProgram_run, natProgram_run]
  by_cases hc : (t.run j).code.1 = 0 <;> simp [hc]

end Tok

/-- The letters of the first tokens of a list. -/
def tokLensP {J : Type} {eJ : BitEncoding J} (ws : Program J WordProgram eJ programBits)
    (s : Program J (List CTok) eJ (listBitEncoding cTokBits)) (k : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  naturalListSum.comp (mapWithProgram (takeP k s) (tokLenP (entProgram cTokBits) (inProgram ws)))

@[simp] theorem tokLensP_run {J : Type} {eJ : BitEncoding J} (ws : Program J WordProgram eJ programBits)
    (s : Program J (List CTok) eJ (listBitEncoding cTokBits)) (k : Program J ℕ eJ NB) (j : J) :
    (tokLensP ws s k).run j = (((s.run j).take (k.run j)).map (clearTokLen (ws.run j))).sum := by
  simp [tokLensP, Program.comp_run]

theorem tokCup_code (ws : WordProgram) (m : ℕ) (x : CTok) :
    tokCup ws m x = if x.code.1 = 3 then [(m - (wordLens ws).getD (x.code.2.getD 0 0) 0, x.code.2.getD 0 0)]
      else [] := by
  rcases x with _ | _ | _ | q <;> simp [tokCup, CTok.code, word_length]

/-- **The cups of a sector at their letters** from `n`. -/
def secCupsP {J : Type} {eJ : BitEncoding J} (ws : Program J WordProgram eJ programBits)
    (s : Program J (List CTok) eJ (listBitEncoding cTokBits)) (n : Program J ℕ eJ NB) :
    Program J (List (ℕ × ℕ)) eJ (listBitEncoding (prodBitEncoding NB NB)) :=
  let e : Program ((ℕ × CTok) × J) (ℕ × CTok) (prodBitEncoding (prodBitEncoding NB cTokBits) eJ)
    (prodBitEncoding NB cTokBits) := entProgram _
  let t := (projectSecond NB cTokBits).comp e
  let k := (projectFirst NB cTokBits).comp e
  flatMapWithProgram (enumProgram s) (ifProgram (isNatProgram (tokTagP t) 3)
    (singleProgram ((subP (addP (inProgram n) (tokLensP (inProgram ws) (inProgram s) k)) (getDP (tokNumP t 0) (SymPlGH.Record.Direct.CoreProg.wordLensProgram.comp (inProgram ws)) 0)).fanout
      (tokNumP t 0)))
    (constant _ _ []))

theorem secCupsP_run {J : Type} {eJ : BitEncoding J} (ws : Program J WordProgram eJ programBits)
    (s : Program J (List CTok) eJ (listBitEncoding cTokBits)) (n : Program J ℕ eJ NB) (j : J) :
    (secCupsP ws s n).run j = secCups (ws.run j) (s.run j) (n.run j) := by
  rw [secCups_eq]
  simp only [secCupsP, flatMapWithProgram_run, enumProgram_run]
  congr 1
  funext p
  rw [tokCup_code]
  by_cases hc : p.2.code.1 = 3 <;> simp [hc, SymPlGH.Record.Direct.CoreProg.wordLensProgram_run]

/-! ## The contour of the chains, the sectors and their items -/

theorem mapIdx_flatMap_range {α β : Type} (l : List α) (d : α) (F : ℕ × α → List β) :
    (l.mapIdx fun k t => (k, t)).flatMap F = (List.range l.length).flatMap fun i => F (i, l.getD i d) := by
  have : (l.mapIdx fun k t => (k, t)) = (List.range l.length).map fun i => (i, l.getD i d) := by
    apply List.ext_getElem (by simp); intro n h₁ h₂
    have hn : n < l.length := by simpa using h₁
    simp [List.getElem?_eq_getElem hn]
  rw [this, List.flatMap_map]

theorem cdFilterMap_eq_flatMap {α β : Type} (f : α → Option β) (l : List α) :
    l.filterMap f = l.flatMap fun a => (f a).toList := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [List.filterMap_cons, h, ih]

section Lists

variable {J : Type} {eJ : BitEncoding J}

/-- A gap token. -/
def gapTokP (o : Program J (Option ℕ) eJ optNB) : Program J CTok eJ cTokBits :=
  ctokOfP (ifProgram ((optionIsSome NB).comp o) ((natProgram 3).fanout (singleProgram ((optionGetD NB 0).comp o)))
    ((natProgram 2).fanout (constant _ LNB []))) (fun j => .gap (o.run j)) fun j => by
      simp only [ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, Program.fanout_run, natProgram_run,
        singleProgram_run, optionGetD_run, constant_run]
      rcases o.run j with _ | q <;> rfl

/-- **The contour of the chains with their gaps.** -/
def chainToksP (ch : Program J (List RTree) eJ (listBitEncoding rtreeBits))
    (gp : Program J (List (Option ℕ)) eJ (listBitEncoding optNB)) : Program J (List CTok) eJ (listBitEncoding cTokBits) :=
  let e : Program ((ℕ × RTree) × J) (ℕ × RTree) (prodBitEncoding (prodBitEncoding NB rtreeBits) eJ)
    (prodBitEncoding NB rtreeBits) := entProgram _
  let k := (projectFirst NB rtreeBits).comp e
  flatMapWithProgram (enumProgram ch) (appP (ctoksP.comp ((projectSecond NB rtreeBits).comp e))
    (ifProgram (cdAndP (ltP (addP k (natProgram 1)) (lengthProgram (inProgram ch))) (ltP k (lengthProgram (inProgram gp))))
      (singleProgram (gapTokP (getDP k (inProgram gp) none))) (constant _ _ [])))

theorem chainToksP_run (ch : Program J (List RTree) eJ (listBitEncoding rtreeBits))
    (gp : Program J (List (Option ℕ)) eJ (listBitEncoding optNB)) (j : J) :
    (chainToksP ch gp).run j = chainToks (ch.run j) (gp.run j) := by
  rw [chainToks_eq]
  simp only [chainToksP, flatMapWithProgram_run, enumProgram_run]
  rw [mapIdx_flatMap_range _ (.equality .nil)]
  congr 1; funext i
  simp only [appP_run, Program.comp_run, Function.comp_apply, projectSecond_run, entProgram_run, ctoksP_run, ifProgram_run,
    cdAndP_run, ltP_run, addP_run, projectFirst_run, natProgram_run, lengthProgram_run, inProgram_run, singleProgram_run, constant_run]
  by_cases h1 : i + 1 < (ch.run j).length <;> by_cases h2 : i < (gp.run j).length <;>
    simp [h1, h2, gapTokP, getDP_run]

/-- **The tokens other than corner leaves, each with its sector.** -/
def secTagsP (l : Program J (List CTok) eJ (listBitEncoding cTokBits)) :
    Program J (List (ℕ × CTok)) eJ (listBitEncoding (prodBitEncoding NB cTokBits)) :=
  let e : Program ((ℕ × CTok) × J) (ℕ × CTok) (prodBitEncoding (prodBitEncoding NB cTokBits) eJ)
    (prodBitEncoding NB cTokBits) := entProgram _
  let t := (projectSecond NB cTokBits).comp e
  let k := (projectFirst NB cTokBits).comp e
  flatMapWithProgram (enumProgram l) (ifProgram (isCornerP t) (constant _ _ [])
    (singleProgram ((lengthProgram (filterWithProgram (takeP k (inProgram l)) (isCornerP (entProgram cTokBits)))).fanout t)))

theorem secTagsP_run (l : Program J (List CTok) eJ (listBitEncoding cTokBits)) (j : J) :
    (secTagsP l).run j = secTags (l.run j) 0 := by
  rw [secTags_eq, cdFilterMap_eq_flatMap]
  simp only [secTagsP, flatMapWithProgram_run, enumProgram_run]
  congr 1; funext p
  simp only [ifProgram_run, isCornerP_run, Program.comp_run, Function.comp_apply, projectSecond_run, entProgram_run,
    constant_run, singleProgram_run, Program.fanout_run, lengthProgram_run, filterWithProgram_run, takeP_run, projectFirst_run,
    inProgram_run, Nat.add_zero]
  cases p.2.isCorner <;> rfl

/-- **The tokens of a sector.** -/
def secOfP (tags : Program J (List (ℕ × CTok)) eJ (listBitEncoding (prodBitEncoding NB cTokBits)))
    (k : Program J ℕ eJ NB) : Program J (List CTok) eJ (listBitEncoding cTokBits) :=
  mapWithProgram (filterWithProgram tags (eqP ((projectFirst NB cTokBits).comp (entProgram _)) (inProgram k)))
    ((projectSecond NB cTokBits).comp (entProgram _))

theorem secOfP_run (tags : Program J (List (ℕ × CTok)) eJ (listBitEncoding (prodBitEncoding NB cTokBits)))
    (k : Program J ℕ eJ NB) (j : J) : (secOfP tags k).run j = secOf (tags.run j) (k.run j) := by
  simp only [secOfP, secOf, mapWithProgram_run, filterWithProgram_run, eqP_run, Program.comp_run, Function.comp_apply,
    projectFirst_run, projectSecond_run, entProgram_run, inProgram_run]
  congr 1

/-- The side of an item from its number. -/
def sideDecP (n : Program J ℕ eJ NB) : Program J (Option Bool) eJ (optionBitEncoding BB) :=
  ifProgram (isNatProgram n 0) (constant _ _ none) (ifProgram (isNatProgram n 1) (constant _ _ (some false)) (constant _ _ (some true)))

theorem sideDecP_run (n : Program J ℕ eJ NB) (j : J) (s : Option Bool) (h : n.run j = ctokSide s) :
    (sideDecP n).run j = s := by
  rcases s with _ | _ | _ <;> simp [sideDecP, h, ctokSide]

/-- **The items of a sector.** -/
def secItemsP (s : Program J (List CTok) eJ (listBitEncoding cTokBits)) :
    Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  let t : Program (CTok × J) CTok (prodBitEncoding cTokBits eJ) cTokBits := entProgram _
  flatMapWithProgram s (ifProgram (isNatProgram (tokTagP t) 0)
    (singleProgram (ritemP (tokNumP t 0) (sideDecP (tokNumP t 1)) (tokNumP t 2))) (constant _ _ []))

theorem secItemsP_run (s : Program J (List CTok) eJ (listBitEncoding cTokBits)) (j : J) :
    (secItemsP s).run j = secItems (s.run j) := by
  rw [secItems, cdFilterMap_eq_flatMap]
  simp only [secItemsP, flatMapWithProgram_run]
  congr 1; funext x
  rcases x with ⟨k, sd, p⟩ | c | _ | q
  · simp only [ifProgram_run, isNatProgram_run, tokTagP_run, entProgram_run, singleProgram_run, ritemP_run, tokNumP_run]
    simp only [CTok.code, decide_true, if_true, List.getD_cons_zero, List.getD_cons_succ]
    rw [sideDecP_run _ _ sd (by simp [CTok.code])]
    rfl
  · simp [CTok.code]
  · simp [CTok.code]
  · simp [CTok.code]

end Lists

end SymPlGH.Paper.Section14Record
