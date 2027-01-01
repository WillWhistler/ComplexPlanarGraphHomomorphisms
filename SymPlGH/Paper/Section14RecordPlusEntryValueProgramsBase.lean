module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsAsmP
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# The value programs of the base of the walk on `D⁺` (Section 14.10, proof of Lemma 14.23)

From a record and a text tuple the full context of the values of `D⁺` is a program (`fullCtxP`, `fullCtxP_run`): the
context of the search, the leaves with their regions on the tuple and on the tuple after the variables, the number
of composites, the contexts of the word program and of the step test, and the tables of the ribbons and of the
corrections. On it, the values of the decorations and the members of the word nodes are programs (`decoValsP`,
`memberValsP`), and so are the value programs of the base of the walk (`plusBaseP`):

* `plusVzP_run`: the values `vz` of the decorations, the permutation parts of `Record.decoVals`;
* `plusTvP_run`: the members `tv` of the word nodes, the permutation parts of `Record.memberVals`;
* `plusTwP_run`: the twists of the decorations, the lift parts of `Record.decoVals`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  subP subP_run permsBits)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens natProgram natProgram_run mapWithProgram mapWithProgram_run inProgram inProgram_run entProgram entProgram_run
  flatMapWithProgram flatMapWithProgram_run lengthProgram lengthProgram_run dropP dropP_run idxsProgram idxsProgram_run)

section Base

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) {RT : RecordDatum P.L} {G : Type}
  [Group G] [Fintype G] [DecidableEq G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)
  (tagCP withCP : Program Record (CExpr P.R.signature) recordData compressBits)
  (flLetterP : Program Letter Word PB (listBitEncoding PB))

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G
local notation "JB" => prodBitEncoding recordData (listBitEncoding (finBitEncoding d))
local notation "JIn" => Record × List (Fin d)

/-- The number of variables of a token, as a program. -/
def tokVarsPr {I : Type} {eI : BitEncoding I} (t : Program I CToken eI ctokenBits) : Program I ℕ eI NB :=
  let tag : Program I ℕ eI NB := (projectFirst _ _).comp t
  ifProgram (isNatProgram tag 0) (natProgram 1) (ifProgram (isNatProgram tag 1) (natProgram 1) (ifProgram (isNatProgram tag 7) (natProgram 1) (natProgram 0)))

theorem tokVarsPr_run {I : Type} {eI : BitEncoding I} (t : Program I CToken eI ctokenBits) (i : I) :
    (tokVarsPr t).run i = tokVars (t.run i) := by
  simp only [tokVarsPr, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, natProgram_run, tokVars]
  by_cases h0 : (t.run i).1 = 0
  · simp [h0]
  · by_cases h1 : (t.run i).1 = 1
    · simp [h1]
    · by_cases h7 : (t.run i).1 = 7 <;> simp [h0, h1, h7]

/-- The context of the search of the record of the input. -/
def srJP : Program JIn SrC JB SrCB := (srP Cat tagCP withCP flLetterP).comp (projectFirst _ _)

/-- The context of the chains of `D⁺`. -/
def cx1JP : Program JIn CCtx JB CCtxB := (projectFirst _ _).comp ((projectSecond _ _).comp (srJP Cat tagCP withCP flLetterP))
/-- The word program of the expansion. -/
def twsJP : Program JIn WordProgram JB (listBitEncoding wordNodeBits) :=
  (projectFirst _ _).comp (cx1JP Cat tagCP withCP flLetterP)
/-- The lengths of its words. -/
def lensJP : Program JIn (List ℕ) JB (listBitEncoding NB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (cx1JP Cat tagCP withCP flLetterP))
/-- The tokens of `D⁺`. -/
def toksJP : Program JIn (List CToken) JB TB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (cx1JP Cat tagCP withCP flLetterP)))
/-- The context of the chains of the expansion with markers. -/
def ccJP : Program JIn CCtx JB CCtxB := (projectSecond _ _).comp ((projectSecond _ _).comp (srJP Cat tagCP withCP flLetterP))
/-- The table of the permutations of the words. -/
def tabJP : Program JIn (List (G × G)) JB (liftTableBits G) :=
  (wordPermTableProgram TL P.X letterP letter_run).comp (twsJP Cat tagCP withCP flLetterP)
/-- The number of variables of `D⁺`. -/
def nVJP : Program JIn ℕ JB NB := naturalListSum.comp (mapWithProgram (toksJP Cat tagCP withCP flLetterP) (tokVarsPr (entProgram _)))
/-- The number of composites of `D⁺`. -/
def ncJP : Program JIn ℕ JB NB :=
  lengthProgram (flatMapWithProgram (toksJP Cat tagCP withCP flLetterP)
    (ifProgram (isNatProgram ((projectFirst _ _).comp (entProgram _)) 8) (singleProgram (entProgram _)) (constant _ _ [])))

/-- **The context of the values of `D⁺`**, as a program. -/
def svcJP : Program JIn (SVC G VG) JB (svcB G VG) :=
  let lv : Program JIn (List (LeafE G VG)) JB _ :=
    treeLeavesP TL hτ code (toksJP Cat tagCP withCP flLetterP) (projectSecond _ _) (tabJP Cat TL letterP letter_run tagCP withCP flLetterP)
  let lv₀ : Program JIn (List (LeafE G VG)) JB _ :=
    treeLeavesP TL hτ code (toksJP Cat tagCP withCP flLetterP) (dropP (nVJP Cat tagCP withCP flLetterP) (projectSecond _ _))
      (tabJP Cat TL letterP letter_run tagCP withCP flLetterP)
  ((lv.fanout lv₀).fanout ((ncJP Cat tagCP withCP flLetterP).fanout (lensJP Cat tagCP withCP flLetterP))).fanout
    (((twsJP Cat tagCP withCP flLetterP).fanout ((lensJP Cat tagCP withCP flLetterP).fanout
      (tabJP Cat TL letterP letter_run tagCP withCP flLetterP))).fanout ((sctxProgram P.R.signature).comp (ccJP Cat tagCP withCP flLetterP)))

/-- **The full context of the values of `D⁺`**, as a program on a record and a text tuple. -/
def fullCtxP : Program JIn (FC G VG) JB (fcB G VG) :=
  let rcx : Program JIn (SVC G VG × CCtx) JB (rcB G VG) :=
    (svcJP Cat TL hτ code letterP letter_run tagCP withCP flLetterP).fanout (ccJP Cat tagCP withCP flLetterP)
  let rv : Program JIn (List VG) JB _ := (ribTableP TL hτ letterP letter_run true).comp rcx
  ((srJP Cat tagCP withCP flLetterP).fanout rcx).fanout (((ribTableP TL hτ letterP letter_run false).comp rcx).fanout
    (rv.fanout ((refTableP TL hτ letterP letter_run).comp (rv.fanout rcx))))

section Run

variable (r : Record) (y : List (Fin d)) (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
  (hflat : Cat.flat r.program = flatD wl r.program)
  (htag : tagCP.run r = (Record.plusTagged Cat K r).2)
  (hwith : withCP.run r = (Record.plusWith Cat (Record.runStarts Cat K r) K r).2)
include hfl hflat htag hwith

theorem srJP_run : (srJP Cat tagCP withCP flLetterP).run (r, y) = Record.srCtx Cat K r := by
  rw [srJP, Program.comp_run, projectFirst_run]
  exact srP_run Cat wl K tagCP withCP flLetterP r hfl hflat htag hwith

theorem twsJP_run : (twsJP Cat tagCP withCP flLetterP).run (r, y) = Record.tws Cat K r := by
  simp [twsJP, cx1JP, srJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith, Record.srCtx, cctxOf]

theorem lensJP_run : (lensJP Cat tagCP withCP flLetterP).run (r, y) = wordLens (Record.tws Cat K r) := by
  simp [lensJP, cx1JP, srJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith, Record.srCtx, cctxOf]

theorem toksJP_run : (toksJP Cat tagCP withCP flLetterP).run (r, y) = (Record.plusD Cat K r).tokens := by
  simp [toksJP, cx1JP, srJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith, Record.srCtx, cctxOf]

theorem ccJP_run : (ccJP Cat tagCP withCP flLetterP).run (r, y) = Record.cctx Cat K r := by
  simp [ccJP, srJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith, Record.srCtx]

theorem tabJP_run : (tabJP Cat TL letterP letter_run tagCP withCP flLetterP).run (r, y) =
    wordPermTable TL P.X (Record.tws Cat K r) := by
  rw [tabJP, Program.comp_run, twsJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith,
    wordPermTableProgram_run TL P.X letterP letter_run]

theorem nVJP_run : (nVJP Cat tagCP withCP flLetterP).run (r, y) = nVars (Record.plusD Cat K r) := by
  rw [nVJP, Program.comp_run, naturalListSum_run, mapWithProgram_run, toksJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith,
    nVars_eq_tokVars]
  simp [tokVarsPr_run]

theorem ncJP_run : (ncJP Cat tagCP withCP flLetterP).run (r, y) = nComps (Record.plusD Cat K r) := by
  rw [ncJP, lengthProgram_run, flatMapWithProgram_run, toksJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith,
    nComps_eq_count]
  simp only [ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, entProgram_run, singleProgram_run, constant_run]
  rw [flatMap_single_eq_filter]
  rfl

theorem svcJP_run : (svcJP Cat TL hτ code letterP letter_run tagCP withCP flLetterP).run (r, y) =
    Record.valCtx Cat K TL hτ code r y := by
  have htok := toksJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith
  have htab := tabJP_run Cat wl K TL letterP letter_run tagCP withCP flLetterP r y hfl hflat htag hwith
  have hnV := nVJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith
  unfold svcJP Record.valCtx
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ncJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith, lensJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith,
    twsJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith, htab,
    ccJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith, sctxP_record]
  rw [treeLeavesP_run TL hτ P.X (Record.tws Cat K r) code _ _ _ (r, y) (Record.plusD Cat K r) y htok (by simp) htab,
    treeLeavesP_run TL hτ P.X (Record.tws Cat K r) code _ _ _ (r, y) (Record.plusD Cat K r)
      (y.drop (nVars (Record.plusD Cat K r))) htok (by simp [dropP_run, hnV]) htab]

/-- **The program computes the full context** at a record and a text tuple. -/
theorem fullCtxP_run : (fullCtxP Cat TL hτ code letterP letter_run tagCP withCP flLetterP).run (r, y) =
    Record.fullCtx Cat K TL hτ code r y := by
  have hsr := srJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith
  have hsvc := svcJP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP r y hfl hflat htag hwith
  have hcc := ccJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith
  unfold fullCtxP Record.fullCtx
  simp only [Program.comp_run, Program.fanout_run, hsr, hsvc, hcc, ribTableP_run Cat K TL hτ code letterP letter_run,
    Bool.false_eq_true, ite_false, ite_true, Nat.add_zero, refTableP_run Cat K TL hτ code letterP letter_run]

end Run

/-! ## The lists and the value programs -/

theorem flatMap_ifP_singleV {I A : Type} {eI : BitEncoding I} {eA : BitEncoding A}
    (w : Program (A × I) Bool (prodBitEncoding eA eI) BB) (le : Program (A × I) A (prodBitEncoding eA eI) eA)
    (hle : ∀ a i, le.run (a, i) = a) (l : List A) (i : I) :
    (l.flatMap fun a => (ifProgram w (singleProgram le) (constant _ (listBitEncoding eA) [])).run (a, i)) =
      l.filter fun a => w.run (a, i) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      simp only [ifProgram_run, singleProgram_run, constant_run, hle]
      cases w.run (a, i) <;> simp

/-- **The values of the decorations of `D⁺`**, as a program on a record and a text tuple. -/
def decoValsP : Program JIn (List VG) JB (listBitEncoding (valB VG)) :=
  mapWithProgram ((idxsProgram wordNodeBits).comp (twsJP Cat tagCP withCP flLetterP))
    (decoValP TL hτ letterP letter_run (entProgram NB) (inProgram (fullCtxP Cat TL hτ code letterP letter_run tagCP withCP flLetterP)))

/-- **The members of the word nodes of `D⁺`**, as a program on a record and a text tuple. -/
def memberValsP : Program JIn (List VG) JB (listBitEncoding (valB VG)) :=
  let fc := fullCtxP Cat TL hτ code letterP letter_run tagCP withCP flLetterP
  let lv : Program JIn (List (LeafE G VG)) JB _ :=
    (projectFirst _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp (fSvc fc)))
  let le : Program (LeafE G VG × JIn) (LeafE G VG) _ (leB G VG) := entProgram _
  let ts : Program (LeafE G VG × JIn) (List CToken) _ TB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp le)))
  let tag : Program (LeafE G VG × JIn) ℕ _ NB := (projectFirst _ _).comp (getDP (natProgram 0) ts noTokV)
  let w : Program (LeafE G VG × JIn) Bool _ BB :=
    orBoolV (orBoolV (orBoolV (isNatProgram tag 2) (isNatProgram tag 3)) (isNatProgram tag 4)) (isNatProgram tag 5)
  mapWithProgram (flatMapWithProgram lv (ifProgram w (singleProgram le) (constant _ _ [])))
    (memberValP TL hτ letterP letter_run ((projectFirst _ _).comp le) ts (inProgram fc))

/-- **The values `vz` of the decorations of the base**, as a program on a record and a text tuple. -/
def plusVzP : Program JIn (List RT.Perms) JB (listBitEncoding (permsBits (R := RT))) :=
  mapWithProgram (decoValsP Cat TL hτ code letterP letter_run tagCP withCP flLetterP)
    ((ofFiniteDomain (valB VG) (permsBits (R := RT)) fun v => v.left).comp (entProgram _))

/-- **The twists of the decorations**, as a program on a record and a text tuple. -/
def plusTwP : Program JIn (List G) JB (listBitEncoding (liftBits G)) :=
  mapWithProgram (decoValsP Cat TL hτ code letterP letter_run tagCP withCP flLetterP)
    ((ofFiniteDomain (valB VG) (liftBits G) fun v => v.right).comp (entProgram _))

/-- **The members `tv` of the word nodes of the base**, as a program on a record and a text tuple. -/
def plusTvP : Program JIn (List RT.Perms) JB (listBitEncoding (permsBits (R := RT))) :=
  mapWithProgram (memberValsP Cat TL hτ code letterP letter_run tagCP withCP flLetterP)
    ((ofFiniteDomain (valB VG) (permsBits (R := RT)) fun v => v.left).comp (entProgram _))

section Run2

variable (r : Record) (y : List (Fin d)) (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
  (hflat : Cat.flat r.program = flatD wl r.program)
  (htag : tagCP.run r = (Record.plusTagged Cat K r).2)
  (hwith : withCP.run r = (Record.plusWith Cat (Record.runStarts Cat K r) K r).2)
include hfl hflat htag hwith

theorem decoValsP_run : (decoValsP Cat TL hτ code letterP letter_run tagCP withCP flLetterP).run (r, y) =
    Record.decoVals Cat wl K r TL hτ code y (Record.startValOf Cat K TL hτ code r y) := by
  rw [decoVals_eq Cat wl K TL hτ code r y hflat]
  simp only [decoValsP, mapWithProgram_run, Program.comp_run, idxsProgram_run,
    twsJP_run Cat wl K tagCP withCP flLetterP r y hfl hflat htag hwith]
  have hfc := fullCtxP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP r y hfl hflat htag hwith
  apply List.map_congr_left
  intro h _
  exact decoValP_run Cat K TL hτ code letterP letter_run (entProgram NB) _ (h, (r, y)) r y (by simp only [inProgram_run]; exact hfc)

theorem memberValsP_run : (memberValsP Cat TL hτ code letterP letter_run tagCP withCP flLetterP).run (r, y) =
    Record.memberVals Cat K r TL hτ code y (Record.extraValOf Cat K TL hτ code r y) := by
  have hfc := fullCtxP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP r y hfl hflat htag hwith
  rw [memberVals_eq Cat K TL hτ code r y]
  unfold memberValsP
  simp only [mapWithProgram_run, flatMapWithProgram_run, Program.comp_run, projectFirst_run, projectSecond_run]
  rw [flatMap_ifP_singleV _ _ (fun a i => rfl)]
  simp only [hfc, Record.fullCtx, Record.valCtx]
  rw [List.filter_congr (q := fun le : LeafE G VG => isWordToks le.2.2.2.2) (fun le _ => by
    simp only [orBoolV_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, getDP_run, natProgram_run,
      entProgram_run, isWordToks, List.headD_eq_getD])]
  apply List.map_congr_left
  intro le _
  rw [memberValP_run Cat K TL hτ code letterP letter_run _ _ _ (le, (r, y)) r y (by simp only [inProgram_run]; exact hfc)]
  rfl

theorem plusVzP_run : (plusVzP Cat TL hτ code letterP letter_run tagCP withCP flLetterP).run (r, y) =
    (Record.decoVals Cat wl K r TL hτ code y (Record.startValOf Cat K TL hτ code r y)).map (·.left) := by
  simp only [plusVzP, mapWithProgram_run, Program.comp_run, entProgram_run, ofFiniteDomain_run,
    decoValsP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP r y hfl hflat htag hwith]

theorem plusTwP_run : (plusTwP Cat TL hτ code letterP letter_run tagCP withCP flLetterP).run (r, y) =
    (Record.decoVals Cat wl K r TL hτ code y (Record.startValOf Cat K TL hτ code r y)).map (·.right) := by
  simp only [plusTwP, mapWithProgram_run, Program.comp_run, entProgram_run, ofFiniteDomain_run,
    decoValsP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP r y hfl hflat htag hwith]

theorem plusTvP_run : (plusTvP Cat TL hτ code letterP letter_run tagCP withCP flLetterP).run (r, y) =
    (Record.memberVals Cat K r TL hτ code y (Record.extraValOf Cat K TL hτ code r y)).map (·.left) := by
  simp only [plusTvP, mapWithProgram_run, Program.comp_run, entProgram_run, ofFiniteDomain_run,
    memberValsP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP r y hfl hflat htag hwith]

end Run2

/-! ## The value programs on the inputs of an entry -/

section Wrap

variable {Ctx : Type} (cb : BitEncoding Ctx) (rP : Program Ctx Record cb recordData)

/-- The record and the text tuple of an input. -/
abbrev recTupleP : Program (Ctx × List (Fin d)) JIn (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) JB :=
  (rP.comp (projectFirst _ _)).fanout (projectSecond _ _)

/-- **The values `vz` of the decorations of the base, on the inputs of an entry.** -/
def plusVzCP : Program (Ctx × List (Fin d)) (List RT.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (permsBits (R := RT))) :=
  (plusVzP Cat TL hτ code letterP letter_run tagCP withCP flLetterP).comp (recTupleP cb rP)

/-- **The members `tv` of the word nodes of the base, on the inputs of an entry.** -/
def plusTvCP : Program (Ctx × List (Fin d)) (List RT.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (permsBits (R := RT))) :=
  (plusTvP Cat TL hτ code letterP letter_run tagCP withCP flLetterP).comp (recTupleP cb rP)

/-- **The twists of the decorations, on the inputs of an entry.** -/
def plusTwCP : Program (Ctx × List (Fin d)) (List G) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (liftBits G)) :=
  (plusTwP Cat TL hτ code letterP letter_run tagCP withCP flLetterP).comp (recTupleP cb rP)

variable (x : Ctx) (y : List (Fin d)) (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
  (hflat : Cat.flat (rP.run x).program = flatD wl (rP.run x).program)
  (htag : tagCP.run (rP.run x) = (Record.plusTagged Cat K (rP.run x)).2)
  (hwith : withCP.run (rP.run x) = (Record.plusWith Cat (Record.runStarts Cat K (rP.run x)) K (rP.run x)).2)
include hfl hflat htag hwith

theorem plusVzCP_run : (plusVzCP Cat TL hτ code letterP letter_run tagCP withCP flLetterP cb rP).run (x, y) =
    (Record.decoVals Cat wl K (rP.run x) TL hτ code y (Record.startValOf Cat K TL hτ code (rP.run x) y)).map (·.left) := by
  simp only [plusVzCP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  exact plusVzP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP (rP.run x) y hfl hflat htag hwith

theorem plusTvCP_run : (plusTvCP Cat TL hτ code letterP letter_run tagCP withCP flLetterP cb rP).run (x, y) =
    (Record.memberVals Cat K (rP.run x) TL hτ code y (Record.extraValOf Cat K TL hτ code (rP.run x) y)).map (·.left) := by
  simp only [plusTvCP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  exact plusTvP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP (rP.run x) y hfl hflat htag hwith

theorem plusTwCP_run : (plusTwCP Cat TL hτ code letterP letter_run tagCP withCP flLetterP cb rP).run (x, y) =
    (Record.decoVals Cat wl K (rP.run x) TL hτ code y (Record.startValOf Cat K TL hτ code (rP.run x) y)).map (·.right) := by
  simp only [plusTwCP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  exact plusTwP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP (rP.run x) y hfl hflat htag hwith

end Wrap

end Base

end SymPlGH.Paper.Section14Record
