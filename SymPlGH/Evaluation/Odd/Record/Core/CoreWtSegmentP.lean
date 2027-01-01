module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtSegment
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics
public import SymPlGH.Even.Direct.Seed.SeedProgramKit

/-!
# The program of the segment of the word tables of the word subdivisions

Lemma 14.36, Theorem 14.1 (the programs of the record), with the quotient lemma
of Lemma 12.4.

The segment of the word tables of the word subdivisions (`coreWtDefs`) is the flat map, over the keys with their
positions, of the definitions of a key at its start (`coreWtDefs_eq_flatMap`), and so a program of the keys, of the
start, of the numbers of the letters and of the word tables, of the fibres of the readings of the letters and of the
tables (`coreWtProgram`, `coreWtProgram_run`); its length is the number of the keys times the width of a key
(`length_coreWtP_run`). The ranges of the letters, the values and the tables are read off lists of the input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs foldDefsBits foldDefBits fibreRefBits frameDefBits
  framePieceBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.SeedKit (mapWith mapWith_run flatMapWith flatMapWith_run)
open EvenProg (addP addP_run ltP ltP_run appP appP_run singleProgram singleProgram_run consP consP_run)

section Flat

variable {r : ℕ} {κ : Type} (mW cnt nt : ℕ) (mOf : κ → ℕ) (bF bG : κ → ℕ → ℕ) (tab : κ → ℕ → ℕ)

/-- **The segment is the flat map of the definitions of the keys at their starts.** -/
theorem coreWtDefs_eq_flatMap : ∀ (keys : List κ) (s : ℕ),
    coreWtDefs (r := r) mW cnt nt mOf bF bG tab keys s =
      (keys.mapIdx fun k a => (k, a)).flatMap fun p =>
        coreWtItem (r := r) mW cnt nt mOf bF bG tab p.2 (s + p.1 * coreWtWidth mW nt)
  | [], _ => rfl
  | a :: as, s => by
      rw [coreWtDefs, coreWtDefs_eq_flatMap as, List.mapIdx_cons, List.flatMap_cons, Nat.zero_mul, Nat.add_zero]
      congr 1
      have e : (as.mapIdx fun k a => (k + 1, a)) = (as.mapIdx fun k a => (k, a)).map fun p => (p.1 + 1, p.2) := by
        exact List.ext_getElem (by simp) fun k _ _ => by simp
      rw [e, List.flatMap_map]
      refine List.flatMap_congr fun p _ => ?_
      congr 1
      rw [Nat.succ_mul]
      omega

end Flat

section Programs

variable {r : ℕ} {I κ : Type} {eI : BitEncoding I} {eK : BitEncoding κ}

/-- **A union of pieces naming earlier definitions as a program** of the lists of the definitions of its pieces. -/
def refsDefProgram : Program (List (List ℕ)) (FoldDef r) (listBitEncoding (listBitEncoding NB)) (foldDefBits r) :=
  (mapFramedList ((constant (listBitEncoding NB) (listBitEncoding NB) []).fanout
    (Program.identity (listBitEncoding NB)))).fanout
    (constant (listBitEncoding (listBitEncoding NB)) (optionBitEncoding (fibreRefBits r)) none)

/-- The references definition program returns the references definition. -/
@[simp] theorem refsDefProgram_run (pcs : List (List ℕ)) : (refsDefProgram (r := r)).run pcs = refsDef pcs := by
  simp only [refsDefProgram, Program.fanout_run, mapFramedList_run, constant_run, refsDef]
  rfl

/-- The encoding of a key with its position and the input. -/
abbrev wtKeyBits (eI : BitEncoding I) (eK : BitEncoding κ) : BitEncoding ((ℕ × κ) × I) :=
  prodBitEncoding (prodBitEncoding NB eK) eI

/-- The encoding of a number with a key and the input. -/
abbrev wtArgBits (eI : BitEncoding I) (eK : BitEncoding κ) : BitEncoding (ℕ × (κ × I)) :=
  prodBitEncoding NB (prodBitEncoding eK eI)

variable (bP mWP ntP : Program I ℕ eI NB) (rangeWP rangeTP rangeCP : Program I (List ℕ) eI (listBitEncoding NB))
  (mP : Program (κ × I) ℕ (prodBitEncoding eK eI) NB)
  (rangeMP : Program (κ × I) (List ℕ) (prodBitEncoding eK eI) (listBitEncoding NB))
  (bFP bGP tabP : Program (ℕ × (κ × I)) ℕ (wtArgBits eI eK) NB)

/-- The key and the input of a key with its position. -/
def wtKeyIn : Program ((ℕ × κ) × I) (κ × I) (wtKeyBits eI eK) (prodBitEncoding eK eI) :=
  ((projectSecond NB eK).comp (projectFirst _ eI)).fanout (projectSecond _ eI)

/-- **The start of a key**: the start of the segment and the position of the key times the width of a key. -/
def wtStartProgram : Program ((ℕ × κ) × I) ℕ (wtKeyBits eI eK) NB :=
  addP (bP.comp (projectSecond _ eI)) (multiplication.comp (((projectFirst NB eK).comp (projectFirst _ eI)).fanout
    ((addP (addP mWP (constant eI NB 1)) ntP).comp (projectSecond _ eI))))

/-- **The pieces of the agreement of the letter `k`** of a key: the pairs of the fibres of a value of its readings,
none past the letters of the key. -/
def wtEqPiecesProgram : Program (ℕ × ((ℕ × κ) × I)) (List (List ℕ)) (prodBitEncoding NB (wtKeyBits eI eK))
    (listBitEncoding (listBitEncoding NB)) :=
  let J := wtKeyBits eI eK
  let kL := projectFirst NB J
  let aL := (wtKeyIn (eI := eI) (eK := eK)).comp (projectSecond NB J)
  let M := prodBitEncoding NB (prodBitEncoding NB J)
  let jM := projectFirst NB (prodBitEncoding NB J)
  let kM := kL.comp (projectSecond NB (prodBitEncoding NB J))
  let aM := aL.comp (projectSecond NB (prodBitEncoding NB J))
  let pairM : Program (ℕ × (ℕ × ((ℕ × κ) × I))) (List ℕ) M (listBitEncoding NB) :=
    consP (addP (bFP.comp (kM.fanout aM)) jM) (singleProgram (addP (bGP.comp (kM.fanout aM)) jM))
  ifProgram (ltP kL (mP.comp aL))
    ((mapWith pairM).comp ((rangeCP.comp ((projectSecond _ eI).comp (projectSecond NB J))).fanout
      (Program.identity (prodBitEncoding NB J))))
    (constant (prodBitEncoding NB J) (listBitEncoding (listBitEncoding NB)) [])

/-- **The definitions of a key** at its start: the agreements of the letters, the diagonal and the tables. -/
def wtItemProgram : Program ((ℕ × κ) × I) (FoldDefs r) (wtKeyBits eI eK) (foldDefsBits r) :=
  let J := wtKeyBits eI eK
  let sJ := wtStartProgram bP mWP ntP (eK := eK)
  let inJ := projectSecond (prodBitEncoding NB eK) eI
  let eqs := (mapWith ((refsDefProgram (r := r)).comp (wtEqPiecesProgram rangeCP mP bFP bGP))).comp
    ((rangeWP.comp inJ).fanout (Program.identity J))
  let diag := (refsDefProgram (r := r)).comp (singleProgram ((mapWith (addP (sJ.comp (projectSecond NB J))
    (projectFirst NB J))).comp ((rangeMP.comp (wtKeyIn (eI := eI) (eK := eK))).fanout (Program.identity J))))
  let tabs := (mapWith ((refsDefProgram (r := r)).comp (singleProgram (consP
      (tabP.comp ((projectFirst NB J).fanout ((wtKeyIn (eI := eI) (eK := eK)).comp (projectSecond NB J))))
      (singleProgram (addP (sJ.comp (projectSecond NB J)) (mWP.comp (inJ.comp (projectSecond NB J))))))))).comp
    ((rangeTP.comp inJ).fanout (Program.identity J))
  appP eqs (consP diag tabs)

variable (keysProgram : Program I (List κ) eI (listBitEncoding eK))

/-- **The segment of the word tables of the word subdivisions as a program**: the definitions of the keys, in order,
each at its start. -/
def coreWtProgram : Program I (FoldDefs r) eI (foldDefsBits r) :=
  (flatMapWith (wtItemProgram (r := r) bP mWP ntP rangeWP rangeTP rangeCP mP rangeMP bFP bGP tabP)).comp
    (((enumerateFramedList eK).comp keysProgram).fanout (Program.identity eI))

/-- **The program runs the segment** at the keys, the start, the numbers of the letters and of the tables, the fibres
of the readings and the tables read by the programs, when the ranges are those of the numbers. -/
theorem coreWtProgram_run (i : I) {mW nt cnt : ℕ} (hmW : mWP.run i = mW) (hnt : ntP.run i = nt)
    (hW : rangeWP.run i = List.range mW) (hT : rangeTP.run i = List.range nt) (hC : rangeCP.run i = List.range cnt)
    (hM : ∀ a, rangeMP.run (a, i) = List.range (mP.run (a, i))) :
    (coreWtProgram (r := r) bP mWP ntP rangeWP rangeTP rangeCP mP rangeMP bFP bGP tabP keysProgram).run i =
      coreWtDefs mW cnt nt (fun a => mP.run (a, i)) (fun a k => bFP.run (k, (a, i))) (fun a k => bGP.run (k, (a, i)))
        (fun a t => tabP.run (t, (a, i))) (keysProgram.run i) (bP.run i) := by
  rw [coreWtDefs_eq_flatMap]
  simp only [coreWtProgram, Program.comp_run, Program.fanout_run, Program.identity_run, enumerateFramedList_run,
    flatMapWith_run]
  refine List.flatMap_congr fun p _ => ?_
  simp only [wtItemProgram, wtStartProgram, wtEqPiecesProgram, wtKeyIn, coreWtItem, coreWtWidth, appP_run, consP_run, singleProgram_run,
    mapWith_run, Program.comp_run, Program.fanout_run, Program.identity_run, refsDefProgram_run, addP_run, ltP_run,
    ifProgram_run, projectFirst_run, projectSecond_run, constant_run, multiplication_run, hmW, hnt, hW, hT, hC, hM]
  congr 1
  exact List.map_congr_left fun k _ => by by_cases hk : k < mP.run (p.2, i) <;> simp [hk]

end Programs

end SymPlGH.Evaluation.Odd.Record
