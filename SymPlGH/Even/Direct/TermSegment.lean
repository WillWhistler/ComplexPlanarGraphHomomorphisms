module

public import SymPlGH.Even.Direct.TermAtomsP
public import SymPlGH.Evaluation.Odd.Record.Row.RowRootDefs

/-!
# The segment of the labels of the terms of the word nodes

Lemma 14.36 with the quotient lemma of Lemma 12.4, at the typed datum, read at the lifts, with the key check and
the order of the blocks (Lemmas 14.36 and 14.37).

Every atom of the terms of the word nodes (`allAtoms`, at a reference tuple) is read by one label: a letter by the
code of its slot, a reference by the code of its member. At a tuple the atoms are read off the terms of the walk at the
tuple (`toksLab`): a letter of an explicit word typed at its lift with its slot number (`retypeSlot`), a reference by
the label of its member at its typed port (`memLab`, a function of the context, the port, the orientation, the right
lift, the member and the lift of its copy). The segment (`termSegment`) has one reading per atom, the label numbered
from `0` with the codes of the slots of the letter or the codes of the members as values; its labels are read by a
query program (`termQueryProgram`) and are its runs. Placed after the word tables, the island cores and the legs, the reading
of the atom `j` is the reading `kTermProgram + j` of the three segments, and its label the label of the segment at `j`
(`labelsRds_term`, `labelsLab_term`, `termReading_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run map_mapIdx_pair)
open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run
  natProgram natProgram_run natMulProgram natMulProgram_run takeP takeP_run entProgram entProgram_run inProgram inProgram_run zipP zipP_run enumProgram enumProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run subP subP_run isNatProgram isNatProgram_run getDP getDP_run
  singleProgram singleProgram_run appP appP_run notP notP_run andBP andBP_run Tok tokBits slotBits)

/-! ## The labels of the atoms at a tuple -/

section Labels

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) {r : ℕ}
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (memLab : ((ℕ × Bool) × H) × (RT.Perms × H) → Fin r)

/-- **A selected letter typed at a lift**: its untyped letter typed at the lift, with its slot number. -/
def retypeSlot (x : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) × H) :
    Σ a : Fin RT.letters, Fin (RT.readerCount a) :=
  ⟨T.lo x.2 (un x.1.1), finCongr (hreaders x.2 (un x.1.1)).symm (finCongr (hun x.1.1) x.1.2)⟩

/-- **The labels of the atoms of an annotated token read from the lift `l` before it**: the codes of the slots of the
letters of an explicit word typed at their lifts; for a reference to a nonempty node, the label of its member at its
typed port, its right lift and the lift of its copy. -/
def tokLab (tab : List (H × H)) (lens : List ℕ) (x : (Tok RT × (H × H)) × H) : List (Fin r) :=
  if x.1.1.1 = 0 then
    (x.1.1.2.1.zip (runLifts x.2 (x.1.1.2.1.map fun y => T.σ (un y.1)))).map fun p =>
      slotVal (retypeSlot T readers hreaders un hun p)
  else if x.1.1.1 = 1 ∧ lens.getD x.1.1.2.2.1 0 ≠ 0 then
    [memLab (((portAddrOf tab x.1.1.2.2.1 x.1.1.2.2.2.2 x.2, x.1.1.2.2.2.2), x.1.2.1 * x.2),
      (x.1.1.2.2.2.1, addrLift H x.1.1.2.2.1))]
  else []

/-- **The labels of the atoms of annotated tokens at the right lift `ρ`**, every token read from the lift of the walk
before it, as `toksPre`. -/
def toksLab (tab : List (H × H)) (lens : List ℕ) (ρ : H) (xs : List (Tok RT × (H × H))) : List (Fin r) :=
  (xs.zip (runLifts ((listPerm (xs.map fun x => x.2.1))⁻¹ * ρ) (xs.map fun x => x.2.1))).flatMap
    (tokLab T readers hreaders un hun slotVal memLab tab lens)

/-- The labels of a token have one entry per pre-atom. -/
theorem length_tokLab (tab : List (H × H)) (lens : List ℕ) (x : (Tok RT × (H × H)) × H) :
    (tokLab T readers hreaders un hun slotVal memLab tab lens x).length = (tokPre T un tab lens x).length := by
  unfold tokLab tokPre litPre
  split_ifs <;> simp

/-- The labels of tokens have one entry per pre-atom. -/
theorem length_toksLab (tab : List (H × H)) (lens : List ℕ) (ρ : H) (xs : List (Tok RT × (H × H))) :
    (toksLab T readers hreaders un hun slotVal memLab tab lens ρ xs).length = (toksPre T un tab lens ρ xs).length := by
  unfold toksLab toksPre
  simp only [List.length_flatMap, length_tokLab]

end Labels

/-! ## The labels as programs -/

section LabelsP

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) {r : ℕ}
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r) {Context : Type} {bits : BitEncoding Context}

/-- The encoding of the data read by the label of a member. -/
abbrev memDataBits (RT : RecordDatum L) (H : Type) [Fintype H] :
    BitEncoding (((ℕ × Bool) × H) × (RT.Perms × H)) :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding NB BB) (liftBits H))
    (prodBitEncoding (EvenProg.permsBits (R := RT)) (liftBits H))

variable (memLabProgram : Program (Context × (((ℕ × Bool) × H) × (RT.Perms × H))) (Fin r)
  (prodBitEncoding bits (memDataBits RT H)) (finBitEncoding r))

/-- **The labels of the letters of an explicit word at a lift**, as a program. -/
def litLabProgram : Program (H × SelWord RT) (List (Fin r))
    (prodBitEncoding (liftBits H) (listBitEncoding (slotBits (R := RT)))) (listBitEncoding (finBitEncoding r)) :=
  let I := prodBitEncoding (liftBits H) (listBitEncoding (slotBits (R := RT)))
  let l : Program _ H I (liftBits H) := projectFirst _ _
  let s : Program _ (SelWord RT) I (listBitEncoding (slotBits (R := RT))) := projectSecond _ _
  let πs : Program _ (List H) I (listBitEncoding (liftBits H)) :=
    mapWithProgram s ((ofFiniteDomain (slotBits (R := RT)) (liftBits H) fun y => T.σ (un y.1)).comp (projectFirst _ _))
  let lifts : Program _ (List H) I (listBitEncoding (liftBits H)) := (runLiftsProgram (H := H)).comp (l.fanout πs)
  mapWithProgram (zipP 1 s lifts) ((ofFiniteDomain (prodBitEncoding (slotBits (R := RT)) (liftBits H)) (finBitEncoding r)
    fun p => slotVal (retypeSlot T readers hreaders un hun p)).comp (entProgram _))

/-- Running the literal label program labels each letter at its running lift. -/
theorem litLabProgram_run (l : H) (s : SelWord RT) :
    (litLabProgram T readers hreaders un hun slotVal).run (l, s) =
      (s.zip (runLifts l (s.map fun y => T.σ (un y.1)))).map fun p =>
        slotVal (retypeSlot T readers hreaders un hun p) := by
  simp only [litLabProgram, mapWithProgram_run, zipP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, runLiftsProgram_run, ofFiniteDomain_run, entProgram_run]

/-- The encoding of an annotated token read from a lift, with the table, the lengths and the context. -/
local notation "TLI" => prodBitEncoding (prodBitEncoding (aTokBits RT H) (liftBits H))
  (prodBitEncoding (prodBitEncoding (liftTableBits H) (listBitEncoding NB)) bits)

/-- **The labels of the atoms of an annotated token read from a lift**, as a program. -/
def tokLabProgram : Program (((Tok RT × (H × H)) × H) × ((List (H × H) × List ℕ) × Context)) (List (Fin r)) TLI
    (listBitEncoding (finBitEncoding r)) :=
  let tok : Program _ (Tok RT) TLI (tokBits RT) := (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let π : Program _ H TLI (liftBits H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _)))
  let l : Program _ H TLI (liftBits H) := (projectSecond _ _).comp (projectFirst _ _)
  let tab : Program _ (List (H × H)) TLI (liftTableBits H) :=
    (projectFirst _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
  let lens : Program _ (List ℕ) TLI (listBitEncoding NB) :=
    (projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
  let x : Program _ Context TLI bits := (projectSecond _ _).comp (projectSecond _ _)
  let kind : Program _ ℕ TLI NB := (projectFirst _ _).comp tok
  let word : Program _ (SelWord RT) TLI (listBitEncoding (slotBits (R := RT))) :=
    (swToListProgram (RT := RT)).comp ((projectFirst _ _).comp ((projectSecond _ _).comp tok))
  let addr : Program _ ℕ TLI NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp tok))
  let mem : Program _ RT.Perms TLI (EvenProg.permsBits (R := RT)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp tok)))
  let ori : Program _ Bool TLI BB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp tok)))
  let port : Program _ ℕ TLI NB := (typedPortAddrProgram (H := H)).comp ((tab.fanout addr).fanout (ori.fanout l))
  let copy : Program _ H TLI (liftBits H) :=
    getDP (natModProgram (subP addr (natProgram 1)) (Fintype.card H)) (constant _ (listBitEncoding (liftBits H)) (liftsList H)) 1
  let ref : Program _ (Fin r) TLI (finBitEncoding r) :=
    memLabProgram.comp (x.fanout (((port.fanout ori).fanout ((mulHProgram (H := H)).comp (π.fanout l))).fanout
      (mem.fanout copy)))
  ifProgram (isNatProgram kind 0) ((litLabProgram T readers hreaders un hun slotVal).comp (l.fanout word))
    (ifProgram (andBP (isNatProgram kind 1) (notP (isNatProgram (getDP addr lens 0) 0))) (singleProgram ref)
      (constant _ (listBitEncoding (finBitEncoding r)) []))

/-- Running the program `tokLabProgram T readers hreaders un hun slotVal memLabProgram` on `(x, ((tab, lens),
c))` returns the value of `tokLab` given in the statement. -/
theorem tokLabProgram_run (x : (Tok RT × (H × H)) × H) (tab : List (H × H)) (lens : List ℕ) (c : Context) :
    (tokLabProgram T readers hreaders un hun slotVal memLabProgram).run (x, ((tab, lens), c)) =
      tokLab T readers hreaders un hun slotVal (fun d => memLabProgram.run (c, d)) tab lens x := by
  obtain ⟨⟨⟨tag, s, a, m, b⟩, π, ν⟩, l⟩ := x
  unfold tokLabProgram aTokBits tokBits EvenProg.decoTokBits
  simp only [ifProgram_run, isNatProgram_run, andBP_run, notP_run, getDP_run, singleProgram_run, constant_run, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, swToListProgram_run, litLabProgram_run, typedPortAddrProgram_run,
    mulHProgram, ofFiniteDomain_run, natModProgram_run, subP_run, natProgram_run]
  unfold tokLab
  by_cases h₀ : tag = 0
  · subst h₀
    simp
  · by_cases h₁ : tag = 1
    · subst h₁
      simp [addrLift_eq_getD]
    · simp [h₀, h₁]

/-- The encoding of annotated tokens at a right lift, with the table, the lengths and the context. -/
local notation "TSL" => prodBitEncoding (prodBitEncoding (prodBitEncoding (liftTableBits H) (listBitEncoding NB)) bits)
  (prodBitEncoding (liftBits H) (aToksBits RT H))

/-- **The labels of the atoms of annotated tokens at a right lift**, as a program. -/
def toksLabProgram : Program (((List (H × H) × List ℕ) × Context) × (H × List (Tok RT × (H × H)))) (List (Fin r)) TSL
    (listBitEncoding (finBitEncoding r)) :=
  let ctx : Program _ ((List (H × H) × List ℕ) × Context) TSL
      (prodBitEncoding (prodBitEncoding (liftTableBits H) (listBitEncoding NB)) bits) := projectFirst _ _
  let ρ : Program _ H TSL (liftBits H) := (projectFirst _ _).comp (projectSecond _ _)
  let xs : Program _ (List (Tok RT × (H × H))) TSL (aToksBits RT H) := (projectSecond _ _).comp (projectSecond _ _)
  let πs : Program _ (List H) TSL (listBitEncoding (liftBits H)) :=
    mapWithProgram xs ((projectFirst _ _).comp ((projectSecond _ _).comp (entProgram _)))
  let l₀ : Program _ H TSL (liftBits H) := (mulHProgram (H := H)).comp
    (((invHProgram (H := H)).comp ((permFoldProgram (H := H)).comp ((constant _ (liftBits H) 1).fanout πs))).fanout ρ)
  let lifts : Program _ (List H) TSL (listBitEncoding (liftBits H)) := (runLiftsProgram (H := H)).comp (l₀.fanout πs)
  flatMapWithProgram (zipP 1 xs lifts) ((tokLabProgram T readers hreaders un hun slotVal memLabProgram).comp ((entProgram _).fanout (inProgram ctx)))

/-- Running the program `toksLabProgram T readers hreaders un hun slotVal memLabProgram` on `(((tab, lens), c),
(ρ, xs))` returns the value of `toksLab` given in the statement. -/
theorem toksLabProgram_run (tab : List (H × H)) (lens : List ℕ) (c : Context) (ρ : H) (xs : List (Tok RT × (H × H))) :
    (toksLabProgram T readers hreaders un hun slotVal memLabProgram).run (((tab, lens), c), (ρ, xs)) =
      toksLab T readers hreaders un hun slotVal (fun d => memLabProgram.run (c, d)) tab lens ρ xs := by
  simp only [toksLabProgram, flatMapWithProgram_run, zipP_run, mapWithProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, runLiftsProgram_run, permFoldProgram_run, constant_run, entProgram_run, inProgram_run,
    mulHProgram, invHProgram, ofFiniteDomain_run, mul_one, tokLabProgram_run, toksLab]

end LabelsP

/-! ## The segment -/

section Segment

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) {r : ℕ}
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r) {Context : Type} {bits : BitEncoding Context}
  {q : ℕ} (arity : Context → ℕ)
  (rangeTP : Program Context (List ℕ) bits (listBitEncoding NB))
  (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
  (visP : Program ((Context × List (Fin q)) × ℕ) (H × List (Tok RT × (H × H)) × List (Tok RT × (H × H)))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding (liftBits H) (prodBitEncoding (aToksBits RT H) (aToksBits RT H))))
  (z0P : Program Context (List (Fin q)) bits (listBitEncoding (finBitEncoding q)))
  (tabP : Program Context (List (H × H)) bits (liftTableBits H))
  (lensP : Program Context (List ℕ) bits (listBitEncoding NB))
  (memLabProgram : Program (Context × (((ℕ × Bool) × H) × (RT.Perms × H))) (Fin r)
    (prodBitEncoding bits (memDataBits RT H)) (finBitEncoding r))
  (refVals : List (Fin r)) (dflt : Fin r)

/-- The encoding of a context with a tuple and a token. -/
local notation "VI" => prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB

/-- The encoding of the atoms of a token. -/
local notation "PBB" => prodBitEncoding (liftBits H)
  (prodBitEncoding (listBitEncoding (preAtomBits RT H)) (listBitEncoding (preAtomBits RT H)))

/-- **The atoms of the input and the output terms at a token and a tuple** (Lemma 14.36): the right lift of the node and
the atoms of the two terms of the walk there. -/
def termPbAt (x : Context) (zl : List (Fin q)) (p : ℕ) : H × List (PreAtom RT H) × List (PreAtom RT H) :=
  ((visP.run ((x, zl), p)).1, toksPre T un (tabP.run x) (lensP.run x) (visP.run ((x, zl), p)).1
    (visP.run ((x, zl), p)).2.1,
    toksPre T un (tabP.run x) (lensP.run x) (visP.run ((x, zl), p)).1 (visP.run ((x, zl), p)).2.2)

/-- **The labels of the atoms of the input and the output terms at a token and a tuple.** -/
def termLabAt (x : Context) (zl : List (Fin q)) (p : ℕ) : List (Fin r) :=
  toksLab T readers hreaders un hun slotVal (fun d => memLabProgram.run (x, d)) (tabP.run x) (lensP.run x)
      (visP.run ((x, zl), p)).1 (visP.run ((x, zl), p)).2.1 ++
    toksLab T readers hreaders un hun slotVal (fun d => memLabProgram.run (x, d)) (tabP.run x) (lensP.run x)
      (visP.run ((x, zl), p)).1 (visP.run ((x, zl), p)).2.2

/-- The term labels at a position have one entry per pre-atom. -/
theorem length_termLabAt (x : Context) (zl : List (Fin q)) (p : ℕ) :
    (termLabAt T readers hreaders un hun slotVal visP tabP lensP memLabProgram x zl p).length =
      (termPbAt T un visP tabP lensP x zl p).2.1.length + (termPbAt T un visP tabP lensP x zl p).2.2.length := by
  simp only [termLabAt, termPbAt, List.length_append, length_toksLab]

/-- **The labels of all the atoms at a tuple**, in the order of their readings. -/
def termLabels (x : Context) (zl : List (Fin q)) : List (Fin r) :=
  (rangeTP.run x).flatMap fun p =>
    if wordP.run (x, p) then termLabAt T readers hreaders un hun slotVal visP tabP lensP memLabProgram x zl p else []

/-- **The values of the reading of an atom**: the codes of the slots of a letter, the codes of the members of a
reference. -/
def atomValues (a : Option (Fin RT.letters)) : List (Fin r) :=
  match a with
  | some a => (List.finRange (RT.readerCount a)).map fun s => slotVal ⟨a, s⟩
  | none => refVals

/-- **The atoms of a token and a tuple**, as a program. -/
def termPbAtProgram : Program ((Context × List (Fin q)) × ℕ) (H × List (PreAtom RT H) × List (PreAtom RT H)) VI PBB :=
  let x : Program _ Context VI bits := (projectFirst _ _).comp (projectFirst _ _)
  let ctx : Program _ (List (H × H) × List ℕ) VI (prodBitEncoding (liftTableBits H) (listBitEncoding NB)) :=
    (tabP.comp x).fanout (lensP.comp x)
  let ρ : Program _ H VI (liftBits H) := (projectFirst _ _).comp visP
  let ins : Program _ (List (Tok RT × (H × H))) VI (aToksBits RT H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp visP)
  let outs : Program _ (List (Tok RT × (H × H))) VI (aToksBits RT H) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp visP)
  ρ.fanout (((toksPreProgram T un).comp (ctx.fanout (ρ.fanout ins))).fanout
    ((toksPreProgram T un).comp (ctx.fanout (ρ.fanout outs))))

/-- Running the program `termPbAtProgram T un visP tabP lensP` on `((x, zl), p)` returns `termPbAt T un
visP tabP lensP x zl p`. -/
theorem termPbAtProgram_run (x : Context) (zl : List (Fin q)) (p : ℕ) :
    (termPbAtProgram T un visP tabP lensP).run ((x, zl), p) = termPbAt T un visP tabP lensP x zl p := by
  simp only [termPbAtProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, toksPreProgram_run,
    termPbAt]

/-- **The atoms of a token at the reference tuple**, as a program. -/
def termPbProgram : Program (Context × ℕ) (H × List (PreAtom RT H) × List (PreAtom RT H)) (prodBitEncoding bits NB) PBB :=
  (termPbAtProgram T un visP tabP lensP).comp (((projectFirst _ _).fanout (z0P.comp (projectFirst _ _))).fanout
    (projectSecond _ _))

/-- Running the program `termPbProgram T un visP z0P tabP lensP` on `(x, p)` returns `termPbAt T un visP
tabP lensP x (z0P.run x) p`. -/
theorem termPbProgram_run (x : Context) (p : ℕ) :
    (termPbProgram T un visP z0P tabP lensP).run (x, p) = termPbAt T un visP tabP lensP x (z0P.run x) p := by
  simp only [termPbProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, termPbAtProgram_run]

/-- **The labels of the atoms of a token at a tuple**, as a program. -/
def termLabAtProgram : Program ((Context × List (Fin q)) × ℕ) (List (Fin r)) VI (listBitEncoding (finBitEncoding r)) :=
  let x : Program _ Context VI bits := (projectFirst _ _).comp (projectFirst _ _)
  let ctx : Program _ ((List (H × H) × List ℕ) × Context) VI
      (prodBitEncoding (prodBitEncoding (liftTableBits H) (listBitEncoding NB)) bits) :=
    ((tabP.comp x).fanout (lensP.comp x)).fanout x
  let ρ : Program _ H VI (liftBits H) := (projectFirst _ _).comp visP
  let ins : Program _ (List (Tok RT × (H × H))) VI (aToksBits RT H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp visP)
  let outs : Program _ (List (Tok RT × (H × H))) VI (aToksBits RT H) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp visP)
  appP ((toksLabProgram T readers hreaders un hun slotVal memLabProgram).comp (ctx.fanout (ρ.fanout ins)))
    ((toksLabProgram T readers hreaders un hun slotVal memLabProgram).comp (ctx.fanout (ρ.fanout outs)))

/-- Running the term label program returns the term labels at the position. -/
theorem termLabAtProgram_run (x : Context) (zl : List (Fin q)) (p : ℕ) :
    (termLabAtProgram T readers hreaders un hun slotVal visP tabP lensP memLabProgram).run ((x, zl), p) =
      termLabAt T readers hreaders un hun slotVal visP tabP lensP memLabProgram x zl p := by
  simp only [termLabAtProgram, appP_run, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    toksLabProgram_run, termLabAt]

/-- **All the atoms at the reference tuple**, in the order of their readings, as a program. -/
def allAtomsProgram : Program Context (List (PreAtom RT H)) bits (listBitEncoding (preAtomBits RT H)) :=
  let sw : Program (ℕ × Context) (Context × ℕ) (prodBitEncoding NB bits) (prodBitEncoding bits NB) :=
    (projectSecond _ _).fanout (projectFirst _ _)
  let v := (termPbProgram T un visP z0P tabP lensP).comp sw
  flatMapWithProgram rangeTP (ifProgram (wordP.comp sw) (appP ((projectFirst _ _).comp ((projectSecond _ _).comp v))
    ((projectSecond _ _).comp ((projectSecond _ _).comp v))) (constant _ (listBitEncoding (preAtomBits RT H)) []))

set_option quotPrecheck false in
/-- The atoms of the tokens at the reference tuple. -/
local notation "PB" => fun x p => termPbAt T un visP tabP lensP x (z0P.run x) p

set_option quotPrecheck false in
/-- The token positions. -/
local notation "NT" => fun x => (rangeTP.run x).length

set_option quotPrecheck false in
/-- The word nodes. -/
local notation "WD" => fun x p => wordP.run (x, p)

/-- Under `hr`, running the program `allAtomsProgram T un rangeTP wordP visP z0P tabP lensP` on `x`
returns `allAtoms NT WD PB x`. -/
theorem allAtomsProgram_run (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length) (x : Context) :
    (allAtomsProgram T un rangeTP wordP visP z0P tabP lensP).run x = allAtoms NT WD PB x := by
  simp only [allAtomsProgram, flatMapWithProgram_run, ifProgram_run, appP_run, constant_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, termPbProgram_run, allAtoms]
  conv_lhs => rw [hr x]

/-- **All the labels at a tuple**, in the order of the readings, as a program. -/
def termLabelsProgram : Program (Context × List (Fin q)) (List (Fin r))
    (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) (listBitEncoding (finBitEncoding r)) :=
  let XZ := prodBitEncoding bits (listBitEncoding (finBitEncoding q))
  let xzp : Program (ℕ × (Context × List (Fin q))) ((Context × List (Fin q)) × ℕ) (prodBitEncoding NB XZ) VI :=
    (projectSecond _ _).fanout (projectFirst _ _)
  let xp : Program (ℕ × (Context × List (Fin q))) (Context × ℕ) (prodBitEncoding NB XZ) (prodBitEncoding bits NB) :=
    ((projectFirst _ _).comp (projectSecond _ _)).fanout (projectFirst _ _)
  flatMapWithProgram (rangeTP.comp (projectFirst _ _)) (ifProgram (wordP.comp xp)
    ((termLabAtProgram T readers hreaders un hun slotVal visP tabP lensP memLabProgram).comp xzp)
    (constant _ (listBitEncoding (finBitEncoding r)) []))

/-- Running the term labels program returns the term labels. -/
theorem termLabelsProgram_run (x : Context) (zl : List (Fin q)) :
    (termLabelsProgram T readers hreaders un hun slotVal rangeTP wordP visP tabP lensP memLabProgram).run (x, zl) =
      termLabels T readers hreaders un hun slotVal rangeTP wordP visP tabP lensP memLabProgram x zl := by
  simp only [termLabelsProgram, flatMapWithProgram_run, ifProgram_run, constant_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, termLabAtProgram_run, termLabels]

/-- **The query program of the labels of the atoms**: the label `j` of all the labels at the tuple. -/
def termQueryProgram : Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r) :=
  getDP ((projectSecond _ _).comp (projectFirst _ _))
    ((termLabelsProgram T readers hreaders un hun slotVal rangeTP wordP visP tabP lensP memLabProgram).comp
      (((projectFirst _ _).comp (projectFirst _ _)).fanout (projectSecond _ _))) dflt

/-- Running the term query program returns the label at an index. -/
theorem termQueryProgram_run (x : Context) (j : ℕ) (zl : List (Fin q)) :
    (termQueryProgram T readers hreaders un hun slotVal rangeTP wordP visP tabP lensP memLabProgram dflt).run ((x, j), zl) =
      (termLabels T readers hreaders un hun slotVal rangeTP wordP visP tabP lensP memLabProgram x zl).getD j dflt := by
  simp only [termQueryProgram, getDP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    termLabelsProgram_run]

/-- **The readings of the atoms**, as a program: the atom `j` with the values of its reading. -/
def termRdsProgram : Program Context (List (ℕ × List (Fin r))) bits (readingsBits r) :=
  mapWithProgram (enumProgram (allAtomsProgram T un rangeTP wordP visP z0P tabP lensP))
    (((projectFirst _ _).comp (entProgram _)).fanout ((ofFiniteDomain (optionBitEncoding (finBitEncoding RT.letters))
      (listBitEncoding (finBitEncoding r)) (atomValues slotVal refVals)).comp ((projectFirst _ _).comp
        ((projectFirst _ _).comp ((projectSecond _ _).comp (entProgram _))))))

/-- Running the term reads program returns the term reads. -/
theorem termRdsProgram_run (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length) (x : Context) :
    (termRdsProgram T un slotVal rangeTP wordP visP z0P tabP lensP refVals).run x =
      (allAtoms NT WD PB x).mapIdx fun j a => (j, atomValues slotVal refVals a.1.1) := by
  simp only [termRdsProgram, mapWithProgram_run, enumProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, entProgram_run, ofFiniteDomain_run, allAtomsProgram_run T un rangeTP wordP visP z0P tabP lensP hr x,
    map_mapIdx_pair]

/-- **The segment of the labels of the terms of the word nodes** (for Lemma 12.4): one reading per atom
at the reference tuple, labelled from `0` with the values of the atom, its labels at the tuples read by `termQueryProgram`. -/
def termSegment : LabelSegment bits q r arity where
  lenP := lengthProgram (allAtomsProgram T un rangeTP wordP visP z0P tabP lensP)
  rdsProgram := termRdsProgram T un slotVal rangeTP wordP visP z0P tabP lensP refVals
  lab x j a := (termQueryProgram T readers hreaders un hun slotVal rangeTP wordP visP tabP lensP memLabProgram dflt).run
    ((x, j), List.ofFn a)
  queryP := termQueryProgram T readers hreaders un hun slotVal rangeTP wordP visP tabP lensP memLabProgram dflt
  read _ _ _ := rfl
  rds_lt x lv hlv := by
    simp only [termRdsProgram, mapWithProgram_run, enumProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, entProgram_run, map_mapIdx_pair, List.mem_mapIdx] at hlv
    obtain ⟨j, hj, rfl⟩ := hlv
    rw [lengthProgram_run]
    exact hj

/-- Running the length program of the term segment returns its lengths. -/
theorem termSegment_lenP_run (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length) (x : Context) :
    (termSegment T readers hreaders un hun slotVal arity rangeTP wordP visP z0P tabP lensP memLabProgram refVals
      dflt).lenP.run x = (allAtoms NT WD PB x).length := by
  show (lengthProgram _).run x = _
  rw [lengthProgram_run, allAtomsProgram_run T un rangeTP wordP visP z0P tabP lensP hr x]

/-- Running the reads program of the term segment returns its reads. -/
theorem termSegment_rdsP_run (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length) (x : Context) :
    (termSegment T readers hreaders un hun slotVal arity rangeTP wordP visP z0P tabP lensP memLabProgram refVals
      dflt).rdsProgram.run x = (allAtoms NT WD PB x).mapIdx fun j a => (j, atomValues slotVal refVals a.1.1) :=
  termRdsProgram_run T un slotVal rangeTP wordP visP z0P tabP lensP refVals hr x

/-- **The label `j` of the segment at a tuple is the label `j` of all the labels at the tuple.** -/
theorem termSegment_lab (x : Context) (j : ℕ) (a : Fin (arity x) → Fin q) :
    (termSegment T readers hreaders un hun slotVal arity rangeTP wordP visP z0P tabP lensP memLabProgram refVals
      dflt).lab x j a =
      (termLabels T readers hreaders un hun slotVal rangeTP wordP visP tabP lensP memLabProgram x (List.ofFn a)).getD j
        dflt :=
  termQueryProgram_run T readers hreaders un hun slotVal rangeTP wordP visP tabP lensP memLabProgram dflt x j _

/-! ### The segment after the word tables, the island cores and the legs -/

variable {W K FL RS : LabelSegment bits q r arity}

/-- **The first reading of the atoms** among the readings of the three segments: after the readings of the word tables,
of the island cores and of the legs. -/
def kTermProgram (W K FL : LabelSegment bits q r arity) : Program Context ℕ bits NB :=
  addP (addP (lengthProgram W.rdsProgram) (lengthProgram K.rdsProgram)) (lengthProgram FL.rdsProgram)

set_option quotPrecheck false in
/-- The segment of the terms. -/
local notation "TS" => termSegment T readers hreaders un hun slotVal arity rangeTP wordP visP z0P tabP lensP memLabProgram
  refVals dflt

/-- **The reading of the atom `j`** among the readings of the three segments, the term segment after the legs and
before the root: its label after the labels of the word tables, the island cores and the legs, the values of the atom.
-/
theorem labelsRds_term (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length) (x : Context) {j : ℕ}
    (hj : j < (allAtoms NT WD PB x).length) :
    (labelsRds W K (FL.append ((TS).append RS)) x).getD ((kTermProgram arity W K FL).run x + j) (0, []) =
      (W.lenP.run x + K.lenP.run x + FL.lenP.run x + j,
        atomValues slotVal refVals ((allAtoms NT WD PB x).getD j ((none, 0, false), 1, 1)).1.1) := by
  have hts : (TS).rdsProgram.run x = (allAtoms NT WD PB x).mapIdx fun j a => (j, atomValues slotVal refVals a.1.1) :=
    termSegment_rdsP_run T readers hreaders un hun slotVal arity rangeTP wordP visP z0P tabP lensP memLabProgram refVals
      dflt hr x
  have hl : ((TS).rdsProgram.run x).length = (allAtoms NT WD PB x).length := by rw [hts, List.length_mapIdx]
  have e₁ : (kTermProgram arity W K FL).run x + j =
      (W.rdsProgram.run x ++ shiftReadings (W.lenP.run x) (K.rdsProgram.run x)).length + ((FL.rdsProgram.run x).length + j) := by
    simp only [kTermProgram, addP_run, lengthProgram_run, List.length_append, shiftReadings, List.length_map]
    omega
  rw [e₁, labelsRds, LabelSegment.append_rdsP_run, LabelSegment.append_rdsP_run,
    List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  simp only [shiftReadings, List.map_append]
  rw [List.getD_append_right _ _ _ _ (by simp only [List.length_map]; omega)]
  simp only [List.length_map, Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ (by simp only [List.length_map]; omega),
    List.getD_eq_getElem _ _ (by simp only [List.length_map]; omega)]
  simp only [List.getElem_map, hts, List.getElem_mapIdx]
  rw [List.getD_eq_getElem _ _ hj]
  refine Prod.ext ?_ rfl
  show j + FL.lenP.run x + (W.lenP.run x + K.lenP.run x) = W.lenP.run x + K.lenP.run x + FL.lenP.run x + j
  omega

/-- **The label of the reading of the atom `j`** among the three segments is the label `j` of the term segment. -/
theorem labelsLab_term (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length) (x : Context) {j : ℕ}
    (hj : j < (allAtoms NT WD PB x).length) (a : Fin (arity x) → Fin q) :
    labelsLab W K (FL.append ((TS).append RS)) x (W.lenP.run x + K.lenP.run x + FL.lenP.run x + j) a =
      (TS).lab x j a := by
  have hlen : j < (TS).lenP.run x := by
    rw [termSegment_lenP_run T readers hreaders un hun slotVal arity rangeTP wordP visP z0P tabP lensP memLabProgram refVals
      dflt hr x]
    exact hj
  rw [show W.lenP.run x + K.lenP.run x + FL.lenP.run x + j = W.lenP.run x + K.lenP.run x + (FL.lenP.run x + j) by
    omega, labelsLab_third, LabelSegment.append_lab_second, LabelSegment.append_lab_first _ _ _ hlen]

/-- **The readings of the atoms are readings of the three segments.** -/
theorem termReading_lt (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length) (x : Context) {j : ℕ}
    (hj : j < (allAtoms NT WD PB x).length) :
    (kTermProgram arity W K FL).run x + j < (labelsRds W K (FL.append ((TS).append RS)) x).length := by
  have hts := termSegment_rdsP_run T readers hreaders un hun slotVal arity rangeTP wordP visP z0P tabP lensP memLabProgram
    refVals dflt hr x
  simp only [kTermProgram, addP_run, lengthProgram_run, labelsRds, LabelSegment.append_rdsP_run, shiftReadings,
    List.length_append, List.length_map, hts, List.length_mapIdx]
  omega

end Segment

end SymPlGH.Record.Direct
