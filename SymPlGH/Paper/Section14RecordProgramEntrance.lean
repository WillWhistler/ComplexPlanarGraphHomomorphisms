module

public import SymPlGH.Paper.Section14RecordProgramTables
public import SymPlGH.Paper.Section14RecordProgramEmit

/-!
# The record of the entrance in polynomial time (Lemma 14.21)

The machine of the entrance (`entranceProgram`) reads the tables of the input and writes the record `tEntrance`
of them, field by field: the dart code; the tree and the program nodes of every site; and, for every first dart of
an unshaded face, its face walk, its reading and the chain of its boxes. The face walk of a dart is the fold of the
face successor over the darts (`iteratesProgram`); the site of a dart is the first row that contains it. With the
tables of an instance this is the record `entrance` of Lemma 14.21 (`entranceProgram_run`).

The codes of the kit at the entrance and the weight of a site, a function of its shore and its marks, are read by
machines (`EntranceMachines`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run takeP
  takeP_run dropP dropP_run flattenProgram flattenProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run idxOfProgram idxOfProgram_run
  bandProgram bandProgram_run eqP eqP_run memP memP_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  consP consP_run notP notP_run addP addP_run subP subP_run ltP ltP_run leP leP_run)

/-! ## Lists read with the input -/

section General

variable {I A : Type} {eI : BitEncoding I} {eA : BitEncoding A}

theorem map_fst_filter_attach {A I : Type} (t : A × I → Bool) (i : I) : ∀ l : List A,
    ((l.map fun a => (a, i)).filter t).map Prod.fst = l.filter fun a => t (a, i)
  | [] => rfl
  | a :: l => by
      simp only [List.map_cons, List.filter_cons]
      by_cases h : t (a, i) <;> simp [h, map_fst_filter_attach t i l]

/-- The entries of a list that pass a test read with the input. -/
def filterWithProgram (l : Program I (List A) eI (listBitEncoding eA)) (test : Program (A × I) Bool (prodBitEncoding eA eI) BB) :
    Program I (List A) eI (listBitEncoding eA) :=
  (mapFramedList (projectFirst eA eI)).comp ((filterFramedList test).comp
    ((attachRetainedToFramedList eA eI).comp (l.fanout (Program.identity eI))))

@[simp] theorem filterWithProgram_run (l : Program I (List A) eI (listBitEncoding eA))
    (test : Program (A × I) Bool (prodBitEncoding eA eI) BB) (i : I) :
    (filterWithProgram l test).run i = (l.run i).filter fun a => test.run (a, i) := by
  simp only [filterWithProgram, Program.comp_run, Program.fanout_run, Program.identity_run, attachRetainedToFramedList_run,
    filterFramedList_run, mapFramedList_run]
  exact map_fst_filter_attach test.run i (l.run i)

/-- The sum of a list of numbers. -/
def sumP (l : Program I (List ℕ) eI LNB) : Program I ℕ eI NB := naturalListSum.comp l

@[simp] theorem sumP_run (l : Program I (List ℕ) eI LNB) (i : I) : (sumP l).run i = (l.run i).sum := by
  simp [sumP]

end General

/-! ## Darts with the tables -/

/-- A dart with the tables. -/
abbrev DartIn := ℕ × BoardIn

/-- The encoding of a dart with the tables. -/
abbrev dartInBits : BitEncoding DartIn := prodBitEncoding NB boardInBits

/-! ## The machines of the kit at the entrance -/

/-- **Machines for the codes of the kit at the entrance** and for the weight code of a site, from its shore, marks
and half-degree. -/
structure EntranceMachines (C : EntranceCodes) (w : Bool → List ℕ → ℕ → ℕ) where
  readout : Program ℕ ℕ NB NB
  readoutWire : Program ℕ ℕ NB NB
  classWire : Program (Bool × ℕ × ℕ) ℕ (prodBitEncoding BB (prodBitEncoding NB NB)) NB
  wbox : Program ℕ ℕ NB NB
  split : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB
  vscalar : Program ℕ ℕ NB NB
  weight : Program (Bool × List ℕ × ℕ) ℕ (prodBitEncoding BB (prodBitEncoding LNB NB)) NB
  readout_run : ∀ f, readout.run f = C.readout f
  readoutWire_run : ∀ f, readoutWire.run f = C.readoutWire f
  classWire_run : ∀ s m j, classWire.run (s, m, j) = C.classWire s m j
  wbox_run : ∀ f, wbox.run f = C.wbox f
  split_run : ∀ s j, split.run (s, j) = C.split s j
  vscalar_run : ∀ f, vscalar.run f = C.vscalar f
  weight_run : ∀ s mk m, weight.run (s, mk, m) = w s mk m

/-! ## Reading the tables -/

section Read

variable {J : Type} {eJ : BitEncoding J} (b : Program J BoardIn eJ boardInBits)

/-- The rows of the sites. -/
def rowsR : Program J (List (List ℕ)) eJ rowsBits := (projectFirst _ _).comp ((projectFirst _ _).comp b)
/-- The rotation table. -/
def rotR : Program J (List ℕ) eJ LNB := (projectFirst LNB LNB).comp ((projectFirst _ _).comp ((projectSecond _ _).comp b))
/-- The pairing table. -/
def pairR : Program J (List ℕ) eJ LNB := (projectSecond LNB LNB).comp ((projectFirst _ _).comp ((projectSecond _ _).comp b))
/-- The chessboard colours. -/
def bitsR : Program J (List Bool) eJ bitsBits := (projectSecond _ _).comp ((projectSecond _ _).comp b)
/-- The sites. -/
def sitesR : Program J (List (Bool × List ℕ × List ℕ)) eJ (listBitEncoding siteBits) := sitesProgram.comp b

@[simp] theorem rowsR_run (j : J) : (rowsR b).run j = tRows (b.run j) := rfl
@[simp] theorem rotR_run (j : J) : (rotR b).run j = tRot (b.run j) := rfl
@[simp] theorem pairR_run (j : J) : (pairR b).run j = tPair (b.run j) := rfl
@[simp] theorem bitsR_run (j : J) : (bitsR b).run j = tBits (b.run j) := rfl
@[simp] theorem sitesR_run (j : J) : (sitesR b).run j = tSites (b.run j) := by
  simp only [sitesR, Program.comp_run, Function.comp_apply]
  rcases b.run j with ⟨⟨rows, left, right⟩, ⟨rot, pair⟩, bits⟩
  exact sitesProgram_run rows left right rot pair bits

end Read

/-! ## Walks -/

theorem natSize_le_self (v : ℕ) : NB.size v ≤ v := by
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le.2 Nat.lt_two_pow_self

/-- The face successor on a number with the two tables. -/
def faceSuccP : Program (ℕ × (List ℕ × List ℕ)) ℕ walkInBits NB :=
  getDP (getDP (projectFirst NB tablesBits) ((projectSecond LNB LNB).comp (projectSecond NB tablesBits)) 0)
    ((projectFirst LNB LNB).comp (projectSecond NB tablesBits)) 0

theorem faceSuccP_run (e : ℕ) (t : List ℕ × List ℕ) : faceSuccP.run (e, t) = t.1.getD (t.2.getD e 0) 0 := by
  simp [faceSuccP]

theorem faceSuccP_size (e : ℕ) (t : List ℕ × List ℕ) :
    NB.size (faceSuccP.run (e, t)) ≤ max (NB.size e) (LNB.size t.1) := by
  rw [faceSuccP_run, List.getD_eq_getElem?_getD]
  rcases h : t.1[t.2.getD e 0]? with _ | f
  · have : NB.size 0 = 0 := by rw [natBitEncoding_size_eq_natSize]; rfl
    simp only [Option.getD_none, this]
    exact Nat.zero_le _
  · have := elementSize_le_listBitEncodingSize natBitEncoding (List.mem_of_getElem? h)
    simp only [Option.getD_some]
    change NB.size f ≤ LNB.size t.1 at this
    omega

/-- The inverse rotation on a number with the rotation table. -/
def rotBackP : Program (ℕ × (List ℕ × List ℕ)) ℕ walkInBits NB :=
  let e : Program _ ℕ walkInBits NB := projectFirst NB tablesBits
  let rot : Program _ (List ℕ) walkInBits LNB := (projectFirst LNB LNB).comp (projectSecond NB tablesBits)
  ifProgram (ltP e (lengthProgram rot)) (idxOfProgram e rot) e

theorem rotBackP_run (e : ℕ) (t : List ℕ × List ℕ) :
    rotBackP.run (e, t) = if e < t.1.length then t.1.idxOf e else e := by
  simp [rotBackP]

theorem rotBackP_size (e : ℕ) (t : List ℕ × List ℕ) :
    NB.size (rotBackP.run (e, t)) ≤ max (NB.size e) (LNB.size t.1) := by
  rw [rotBackP_run]
  split_ifs with h
  · have h1 := natSize_le_self (t.1.idxOf e)
    have h2 : t.1.idxOf e ≤ t.1.length := List.idxOf_le_length
    have h3 := length_le_listBitEncodingSize natBitEncoding t.1
    change t.1.length ≤ LNB.size t.1 at h3
    omega
  · omega

/-- Two steps of the inverse rotation. -/
def rotBack2P : Program (ℕ × (List ℕ × List ℕ)) ℕ walkInBits NB :=
  rotBackP.comp (rotBackP.fanout (projectSecond NB tablesBits))

theorem rotBack2P_run (e : ℕ) (t : List ℕ × List ℕ) : rotBack2P.run (e, t) = rotBackP.run (rotBackP.run (e, t), t) :=
  rfl

theorem rotBack2P_size (e : ℕ) (t : List ℕ × List ℕ) :
    NB.size (rotBack2P.run (e, t)) ≤ max (NB.size e) (LNB.size t.1) := by
  rw [rotBack2P_run]
  exact (rotBackP_size _ t).trans (max_le (rotBackP_size e t) (le_max_right _ _))

/-- The dart. -/
abbrev dD : Program DartIn ℕ dartInBits NB := projectFirst NB boardInBits
/-- The tables. -/
abbrev dB : Program DartIn BoardIn dartInBits boardInBits := projectSecond NB boardInBits

/-- **The first darts of the face walk of a dart**, as many as the darts. -/
def iteratesP : Program DartIn (List ℕ) dartInBits LNB :=
  (tableIteratesProgram faceSuccP).comp (dD.fanout ((rotR dB).fanout (pairR dB)))

theorem iteratesP_run (j : DartIn) : iteratesP.run j = tIterates j.2 j.1 := by
  simp only [iteratesP, Program.comp_run, Function.comp_apply, Program.fanout_run,
    tableIteratesProgram_run faceSuccP faceSuccP_size, rotR_run, pairR_run, projectFirst_run, projectSecond_run,
    faceSuccP_run, tIterates, tCount]
  rfl

/-! ## The darts -/

section Dart

theorem findIdx_eq_idxOf_map {α : Type} (p : α → Bool) : ∀ l : List α,
    l.findIdx p = (l.map fun a => if p a then 1 else 0).idxOf 1
  | [] => rfl
  | a :: l => by
      rw [List.findIdx_cons, List.map_cons]
      by_cases h : p a
      · simp [h]
      · simp only [h, Bool.false_eq_true, if_false, cond_false]
        rw [List.idxOf_cons_ne _ (by decide), findIdx_eq_idxOf_map p l]

/-- The site of a dart. -/
def siteIdxP : Program DartIn ℕ dartInBits NB :=
  idxOfProgram (natProgram 1) (mapWithProgram (rowsR dB) (ifProgram (memP (inProgram dD) (projectFirst rowBits dartInBits)) (natProgram 1) (natProgram 0)))

theorem siteIdxP_run (j : DartIn) : siteIdxP.run j = tSiteIdx j.2 j.1 := by
  simp only [siteIdxP, idxOfProgram_run, natProgram_run, mapWithProgram_run, rowsR_run, ifProgram_run, memP_run, inProgram_run, projectFirst_run,
    tSiteIdx, findIdx_eq_idxOf_map]
  rfl

/-- The data of the site of a dart. -/
def siteP : Program DartIn (Bool × List ℕ × List ℕ) dartInBits siteBits :=
  getDP siteIdxP (sitesR dB) (false, [], [])

theorem siteP_run (j : DartIn) : siteP.run j = tSite j.2 j.1 := by
  simp [siteP, siteIdxP_run, tSite]

/-- The shaded darts of a site. -/
def blacksOfP {J : Type} {eJ : BitEncoding J} (st : Program J (Bool × List ℕ × List ℕ) eJ siteBits) :
    Program J (List ℕ) eJ LNB := (projectSecond LNB LNB).comp ((projectSecond BB _).comp st)

@[simp] theorem blacksOfP_run {J : Type} {eJ : BitEncoding J} (st : Program J (Bool × List ℕ × List ℕ) eJ siteBits)
    (j : J) : (blacksOfP st).run j = (st.run j).2.2 := rfl

/-- The number of program nodes of a site of half-degree `m`. -/
def nodesPerSiteP {J : Type} {eJ : BitEncoding J} (m : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  addP (addP (addP (natMulProgram (natProgram 2) m) (natProgram 1)) (natMulProgram (natProgram 2) (subP m (natProgram 1))))
    (ifProgram (leP (natProgram 2) m) (natProgram 1) (natProgram 0))

@[simp] theorem nodesPerSiteP_run {J : Type} {eJ : BitEncoding J} (m : Program J ℕ eJ NB) (j : J) :
    (nodesPerSiteP m).run j = nodesPerSite (m.run j) := by
  simp only [nodesPerSiteP, addP_run, natMulProgram_run, natProgram_run, subP_run, ifProgram_run, leP_run, nodesPerSite]
  split_ifs with h <;> simp at h <;> omega

/-- The first program node of the site `i`. -/
def offsetP {J : Type} {eJ : BitEncoding J} (i : Program J ℕ eJ NB) (b : Program J BoardIn eJ boardInBits) :
    Program J ℕ eJ NB :=
  let m : Program (Bool × List ℕ × List ℕ) ℕ siteBits NB :=
    (lengthFramedList NB).comp ((projectSecond LNB LNB).comp (projectSecond BB _))
  sumP (takeP i ((mapFramedList (nodesPerSiteP m)).comp (sitesR b)))

theorem offsetP_run {J : Type} {eJ : BitEncoding J} (i : Program J ℕ eJ NB) (b : Program J BoardIn eJ boardInBits)
    (j : J) : (offsetP i b).run j = tOffset (b.run j) (i.run j) := by
  simp only [offsetP, sumP_run, takeP_run, Program.comp_run, Function.comp_apply, mapFramedList_run, sitesR_run,
    tOffset, ← List.map_take]
  congr 1
  refine List.map_congr_left fun st _ => ?_
  rw [nodesPerSiteP_run]
  simp

/-- **The shaded darts of a site in the order of the inverse rotation.** -/
def siteDartsP {J : Type} {eJ : BitEncoding J} (st : Program J (Bool × List ℕ × List ℕ) eJ siteBits)
    (b : Program J BoardIn eJ boardInBits) : Program J (List ℕ) eJ LNB :=
  takeP (lengthProgram (blacksOfP st)) ((tableIteratesProgram rotBack2P).comp
    ((getDP (natProgram 0) (blacksOfP st) 0).fanout ((rotR b).fanout (rotR b))))

theorem siteDartsP_run {J : Type} {eJ : BitEncoding J} (st : Program J (Bool × List ℕ × List ℕ) eJ siteBits)
    (b : Program J BoardIn eJ boardInBits) (j : J) :
    (siteDartsP st b).run j = tSiteDarts (b.run j) (st.run j) := by
  simp only [siteDartsP, takeP_run, lengthProgram_run, blacksOfP_run, Program.comp_run, Function.comp_apply,
    Program.fanout_run, tableIteratesProgram_run rotBack2P rotBack2P_size, getDP_run, natProgram_run, rotR_run, tSiteDarts]
  have hh : (st.run j).2.2.getD 0 0 = (st.run j).2.2.headD 0 := by cases (st.run j).2.2 <;> rfl
  rw [hh]
  congr 2
  funext k
  congr 1
  funext e
  rw [rotBack2P_run, rotBackP_run, rotBackP_run]
  rfl

/-- The sector of a dart. -/
def sectorP : Program DartIn ℕ dartInBits NB := idxOfProgram (idxOfProgram dD (rotR dB)) (siteDartsP siteP dB)

theorem sectorP_run (j : DartIn) : sectorP.run j = tSector j.2 j.1 := by
  simp [sectorP, siteDartsP_run, siteP_run, tSector]

/-- An item. -/
def itemP {J : Type} {eJ : BitEncoding J} (k : Program J ℕ eJ NB) (side : Option Bool) :
    Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  singleProgram (ritemP k (constant eJ (optionBitEncoding BB) side) k)

/-- The items of the sector of a dart. -/
def itemsP : Program DartIn (List RItem) dartInBits (listBitEncoding ritemBits) :=
  let o := offsetP siteIdxP dB
  let m := lengthProgram (blacksOfP siteP)
  let i := sectorP
  let none_ : Program DartIn (List RItem) dartInBits (listBitEncoding ritemBits) := constant _ _ []
  appP (appP (ifProgram (leP (natProgram 1) i) (itemP (addP o i) (some true)) none_)
      (ifProgram (eqP (addP i (natProgram 1)) m) (itemP o none) none_))
    (ifProgram (ltP (addP i (natProgram 1)) m) (itemP (addP o (addP i (natProgram 1))) (some false)) none_)

theorem itemsP_run (j : DartIn) : itemsP.run j = tItems j.2 j.1 := by
  simp only [itemsP, appP_run, ifProgram_run, leP_run, ltP_run, eqP_run, natProgram_run, addP_run, offsetP_run, siteIdxP_run,
    lengthProgram_run, blacksOfP_run, siteP_run, sectorP_run, itemP, singleProgram_run, ritemP_run, constant_run, tItems,
    sectorItems]
  simp only [decide_eq_true_eq]
  rfl

/-- The face walk of a dart. -/
def walkP : Program DartIn (List ℕ) dartInBits LNB :=
  takeP (addP (natProgram 1) (idxOfProgram dD (dropP (natProgram 1) iteratesP))) iteratesP

theorem walkP_run (j : DartIn) : walkP.run j = tWalk j.2 j.1 := by
  simp [walkP, iteratesP_run, tWalk, List.drop_one]

/-- A dart starts the reading of its face. -/
def isStartP : Program DartIn Bool dartInBits BB :=
  let bad := filterWithProgram walkP (bandProgram (parity.comp (projectFirst NB dartInBits))
    (ltP (projectFirst NB dartInBits) (dD.comp (projectSecond NB dartInBits))))
  bandProgram (bandProgram (notP (getDP dD (bitsR dB) false)) (parity.comp dD)) (isNatProgram (lengthProgram bad) 0)

theorem isStartP_run (j : DartIn) : isStartP.run j = tIsStart j.2 j.1 := by
  rcases j with ⟨d, b⟩
  simp only [isStartP, bandProgram_run, notP_run, getDP_run, bitsR_run, Program.comp_run, Function.comp_apply, parity_run,
    isNatProgram_run, lengthProgram_run, filterWithProgram_run, walkP_run, projectFirst_run, projectSecond_run, ltP_run, tIsStart]
  have h1 : decide (d % 2 = 1) = (d % 2 == 1) := by
    cases h : d % 2 == 1 <;> simp_all
  have h2 : decide ((List.filter (fun a => decide (a % 2 = 1) && decide (a < d)) (tWalk b d)).length = 0) =
      (tWalk b d).all fun e => e % 2 == 0 || decide (d ≤ e) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.all_eq_true]
    refine forall_congr' fun e => imp_congr_right fun _ => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, not_and, not_lt]
    omega
  rw [h1]
  congr 1

end Dart

end SymPlGH.Paper.Section14Record
