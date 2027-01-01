module

public import SymPlGH.Even.Direct.TermTablesP
public import SymPlGH.Even.Direct.LiftSelTypedProg
public import SymPlGH.Even.Direct.TD.TDOracleMixLeafP
public import SymPlGH.Evaluation.Odd.Record.TermEntriesOf
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkParams
public import SymPlGH.Evaluation.Odd.Record.TokenWalkP

/-!
# The atoms of the terms of the word nodes as a program

Lemmas 14.36 and 14.37, at the typed datum, read at the lifts (Lemma 13.25).

A term kept by the walk at the lifts is a list of annotated tokens (`encTyped`): explicit words, references to the
typed copies of the nodes of the program and concatenations, every token with the permutation of its untyped letters
and the start lift of its address. Read at the right lift of the term, from its left lift, every token sits at the lift
of the walk before it (`toksPre`); its atoms are the letters of an explicit word, each typed at its own lift
(`letterPre`), and a reference to a nonempty node, read at the typed port of its node at the lift before it
(`portAddrOf`, Lemma 14.37: the key is checked at the reading lift). An atom (`PreAtom`) records its letter or
the address and orientation of its port, and its right and left lifts; read by a reading it is an entry of a term
(`preEntry`, `preEntries`). The atoms of the input and the output terms of the word nodes at the tokens, numbered by
the readings one after the other from a first reading, give the blocks of the tokens (`wordTermBlocks`) and the entries
of the term tables (`termEntries`, the right combs of `blocksEntries`). All of these are programs (`toksPreProgram`,
`preEntriesProgram`, `termCombProgram`, `termEntriesProgram`, `termBaseProgram`, `termInProgram`, `termOutProgram`, `termAtomProgram`), from programs of the
token positions, of the word nodes, of the data of the token at a tuple and of a reference tuple.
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
  singleProgram singleProgram_run appP appP_run notP notP_run andBP andBP_run Tok tokBits slotBits rangeOfProgram rangeOfProgram_run)

/-! ## The atoms of annotated tokens -/

section Pre

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (un : Fin RT.letters → Fin n)

variable (RT H) in
/-- **An atom of a term before its reading**: its letter (none at a reference), the address and the orientation of
the port of a reference, its right lift and its left lift. -/
abbrev PreAtom := (Option (Fin RT.letters) × ℕ × Bool) × H × H

variable (RT H) in
/-- The encoding of an atom. -/
abbrev preAtomBits : BitEncoding (PreAtom RT H) :=
  prodBitEncoding (prodBitEncoding (optionBitEncoding (finBitEncoding RT.letters)) (prodBitEncoding NB BB))
    (liftPairBits H)

/-- **The atom of a selected letter at the lift before it**: the letter typed at that lift, from that lift to the lift
after its letter. -/
def letterPre (x : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) × H) : PreAtom RT H :=
  ((some (T.lo x.2 (un x.1.1)), 0, false), T.σ (un x.1.1) * x.2, x.2)

/-- **The atoms of an explicit word read from the lift `l` before it**: its letters at their running lifts. -/
def litPre (s : SelWord RT) (l : H) : List (PreAtom RT H) :=
  (s.zip (runLifts l (s.map fun y => T.σ (un y.1)))).map (letterPre T un)

/-- **The typed port of a reference** to the address `a` in the orientation `b`, read from the lift `l` before it: the
typed copy of the node of the address at the lift of the port, `l` forward and the lift before the word of the node
for the dual, the permutations of the words of the nodes read off `tab`. -/
def portAddrOf (tab : List (H × H)) (a : ℕ) (b : Bool) (l : H) : ℕ :=
  typedAddr (addrNode H a) (if b then l else ((tab.getD (addrNode H a) (1, 1)).1)⁻¹ * l)

/-- **The atoms of an annotated token read from the lift `l` before it**: the letters of an explicit word, a reference
to a nonempty typed node (its length in `lens`) read at its typed port at `l`, nothing otherwise. -/
def tokPre (tab : List (H × H)) (lens : List ℕ) (x : (Tok RT × (H × H)) × H) : List (PreAtom RT H) :=
  if x.1.1.1 = 0 then litPre T un x.1.1.2.1 x.2
  else if x.1.1.1 = 1 ∧ lens.getD x.1.1.2.2.1 0 ≠ 0 then
    [((none, portAddrOf tab x.1.1.2.2.1 x.1.1.2.2.2.2 x.2, x.1.1.2.2.2.2), x.1.2.1 * x.2, x.2)]
  else []

/-- **The atoms of annotated tokens at the right lift `ρ`**: every token read from the lift of the walk before it,
starting at the left lift of the tokens. -/
def toksPre (tab : List (H × H)) (lens : List ℕ) (ρ : H) (xs : List (Tok RT × (H × H))) : List (PreAtom RT H) :=
  (xs.zip (runLifts ((listPerm (xs.map fun x => x.2.1))⁻¹ * ρ) (xs.map fun x => x.2.1))).flatMap
    (tokPre T un tab lens)

/-- **The entry of an atom read by the reading `k`**: a letter or a reference with its two lifts. -/
def preEntry (x : PreAtom RT H × ℕ) : TermEntry RT H :=
  ((match x.1.1.1 with
    | some a => .letter a x.2
    | none => .ref x.1.1.2.1 x.2 x.1.1.2.2), x.1.2)

/-- **The entries of atoms read by the readings from `k`**, one after the other. -/
def preEntries (k : ℕ) (as : List (PreAtom RT H)) : List (TermEntry RT H) :=
  as.mapIdx fun j a => preEntry (a, k + j)

omit [Group H] [Fintype H] in
/-- There is one pre-entry per atom. -/
theorem length_preEntries (k : ℕ) (as : List (PreAtom RT H)) : (preEntries k as).length = as.length :=
  List.length_mapIdx

end Pre

/-! ## The atoms as programs -/

section PreP

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (un : Fin RT.letters → Fin n)

/-- The atom of a selected letter at a lift, as a program. -/
def letterPreProgram : Program ((Σ a : Fin RT.letters, Fin (RT.readerCount a)) × H) (PreAtom RT H)
    (prodBitEncoding (slotBits (R := RT)) (liftBits H)) (preAtomBits RT H) :=
  ofFiniteDomain _ _ (letterPre T un)

/-- **The atoms of an explicit word at a lift**, as a program. -/
def litPreProgram : Program (H × SelWord RT) (List (PreAtom RT H))
    (prodBitEncoding (liftBits H) (listBitEncoding (slotBits (R := RT)))) (listBitEncoding (preAtomBits RT H)) :=
  let I := prodBitEncoding (liftBits H) (listBitEncoding (slotBits (R := RT)))
  let l : Program _ H I (liftBits H) := projectFirst _ _
  let s : Program _ (SelWord RT) I (listBitEncoding (slotBits (R := RT))) := projectSecond _ _
  let πs : Program _ (List H) I (listBitEncoding (liftBits H)) :=
    mapWithProgram s ((ofFiniteDomain (slotBits (R := RT)) (liftBits H) fun y => T.σ (un y.1)).comp (projectFirst _ _))
  let lifts : Program _ (List H) I (listBitEncoding (liftBits H)) := (runLiftsProgram (H := H)).comp (l.fanout πs)
  mapWithProgram (zipP 1 s lifts) ((letterPreProgram T un).comp (entProgram _))

/-- Running the program `litPreProgram T un` on `(l, s)` returns `litPre T un s l`. -/
theorem litPreProgram_run (l : H) (s : SelWord RT) : (litPreProgram T un).run (l, s) = litPre T un s l := by
  simp only [litPreProgram, mapWithProgram_run, zipP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, runLiftsProgram_run, ofFiniteDomain_run, entProgram_run, letterPreProgram, litPre]

/-- **The typed port of a reference at a lift**, as a program on the table of the permutations of the words of the
nodes, the address, the orientation and the lift. -/
def typedPortAddrProgram : Program ((List (H × H) × ℕ) × (Bool × H)) ℕ
    (prodBitEncoding (prodBitEncoding (liftTableBits H) NB) (prodBitEncoding BB (liftBits H))) NB :=
  let I := prodBitEncoding (prodBitEncoding (liftTableBits H) NB) (prodBitEncoding BB (liftBits H))
  let tab : Program _ (List (H × H)) I (liftTableBits H) := (projectFirst _ _).comp (projectFirst _ _)
  let a : Program _ ℕ I NB := (projectSecond _ _).comp (projectFirst _ _)
  let b : Program _ Bool I BB := (projectFirst _ _).comp (projectSecond _ _)
  let l : Program _ H I (liftBits H) := (projectSecond _ _).comp (projectSecond _ _)
  let node : Program _ ℕ I NB := natDivProgram (subP a (natProgram 1)) (Fintype.card H)
  let π : Program _ H I (liftBits H) := (projectFirst _ _).comp (getDP node tab (1, 1))
  let pl : Program _ H I (liftBits H) :=
    ifProgram b l ((ofFiniteDomain (liftPairBits H) (liftBits H) fun p => p.1⁻¹ * p.2).comp (π.fanout l))
  addP (natProgram 1) (addP (natMulProgram node (natProgram (Fintype.card H)))
    ((ofFiniteDomain (liftBits H) NB fun v => ((Fintype.equivFin H v : Fin _) : ℕ)).comp pl))

/-- Running the program `typedPortAddrProgram (H := H)` on `((tab, a), (b, l))` returns `portAddrOf tab a
b l`. -/
theorem typedPortAddrProgram_run (tab : List (H × H)) (a : ℕ) (b : Bool) (l : H) :
    (typedPortAddrProgram (H := H)).run ((tab, a), (b, l)) = portAddrOf tab a b l := by
  simp only [typedPortAddrProgram, addP_run, natProgram_run, natMulProgram_run, natDivProgram_run, subP_run, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, ofFiniteDomain_run, ifProgram_run, getDP_run, portAddrOf,
    typedAddr, addrNode]

/-- The encoding of an annotated token read from a lift, with the table of the permutations and the lengths. -/
local notation "TPI" => prodBitEncoding (prodBitEncoding (aTokBits RT H) (liftBits H))
  (prodBitEncoding (liftTableBits H) (listBitEncoding NB))

/-- **The atoms of an annotated token read from a lift**, as a program. -/
def tokPreProgram : Program (((Tok RT × (H × H)) × H) × (List (H × H) × List ℕ)) (List (PreAtom RT H)) TPI
    (listBitEncoding (preAtomBits RT H)) :=
  let tok : Program _ (Tok RT) TPI (tokBits RT) := (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let π : Program _ H TPI (liftBits H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _)))
  let l : Program _ H TPI (liftBits H) := (projectSecond _ _).comp (projectFirst _ _)
  let tab : Program _ (List (H × H)) TPI (liftTableBits H) := (projectFirst _ _).comp (projectSecond _ _)
  let lens : Program _ (List ℕ) TPI (listBitEncoding NB) := (projectSecond _ _).comp (projectSecond _ _)
  let kind : Program _ ℕ TPI NB := (projectFirst _ _).comp tok
  let word : Program _ (SelWord RT) TPI (listBitEncoding (slotBits (R := RT))) :=
    (swToListProgram (RT := RT)).comp ((projectFirst _ _).comp ((projectSecond _ _).comp tok))
  let addr : Program _ ℕ TPI NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp tok))
  let ori : Program _ Bool TPI BB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp tok)))
  let port : Program _ ℕ TPI NB := (typedPortAddrProgram (H := H)).comp ((tab.fanout addr).fanout (ori.fanout l))
  let ref : Program _ (PreAtom RT H) TPI (preAtomBits RT H) :=
    ((constant _ (optionBitEncoding (finBitEncoding RT.letters)) none).fanout (port.fanout ori)).fanout
      (((mulHProgram (H := H)).comp (π.fanout l)).fanout l)
  ifProgram (isNatProgram kind 0) ((litPreProgram T un).comp (l.fanout word))
    (ifProgram (andBP (isNatProgram kind 1) (notP (isNatProgram (getDP addr lens 0) 0))) (singleProgram ref)
      (constant _ (listBitEncoding (preAtomBits RT H)) []))

/-- Running the program `tokPreProgram T un` on `(x, (tab, lens))` returns `tokPre T un tab lens x`. -/
theorem tokPreProgram_run (x : (Tok RT × (H × H)) × H) (tab : List (H × H)) (lens : List ℕ) :
    (tokPreProgram T un).run (x, (tab, lens)) = tokPre T un tab lens x := by
  obtain ⟨⟨⟨tag, s, a, m, b⟩, π, ν⟩, l⟩ := x
  unfold tokPreProgram aTokBits tokBits EvenProg.decoTokBits
  simp only [ifProgram_run, isNatProgram_run, andBP_run, notP_run, getDP_run, singleProgram_run, constant_run, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, swToListProgram_run, litPreProgram_run, typedPortAddrProgram_run,
    mulHProgram, ofFiniteDomain_run]
  unfold tokPre
  by_cases h₀ : tag = 0
  · subst h₀
    simp
  · by_cases h₁ : tag = 1
    · subst h₁
      simp
    · simp [h₀, h₁]

/-- The encoding of annotated tokens at a right lift, with the table of the permutations and the lengths. -/
local notation "TSI" => prodBitEncoding (prodBitEncoding (liftTableBits H) (listBitEncoding NB))
  (prodBitEncoding (liftBits H) (aToksBits RT H))

/-- **The atoms of annotated tokens at a right lift**, as a program. -/
def toksPreProgram : Program ((List (H × H) × List ℕ) × (H × List (Tok RT × (H × H)))) (List (PreAtom RT H)) TSI
    (listBitEncoding (preAtomBits RT H)) :=
  let ctx : Program _ (List (H × H) × List ℕ) TSI (prodBitEncoding (liftTableBits H) (listBitEncoding NB)) :=
    projectFirst _ _
  let ρ : Program _ H TSI (liftBits H) := (projectFirst _ _).comp (projectSecond _ _)
  let xs : Program _ (List (Tok RT × (H × H))) TSI (aToksBits RT H) := (projectSecond _ _).comp (projectSecond _ _)
  let πs : Program _ (List H) TSI (listBitEncoding (liftBits H)) :=
    mapWithProgram xs ((projectFirst _ _).comp ((projectSecond _ _).comp (entProgram _)))
  let l₀ : Program _ H TSI (liftBits H) := (mulHProgram (H := H)).comp
    (((invHProgram (H := H)).comp ((permFoldProgram (H := H)).comp ((constant _ (liftBits H) 1).fanout πs))).fanout ρ)
  let lifts : Program _ (List H) TSI (listBitEncoding (liftBits H)) := (runLiftsProgram (H := H)).comp (l₀.fanout πs)
  flatMapWithProgram (zipP 1 xs lifts) ((tokPreProgram T un).comp ((entProgram _).fanout (inProgram ctx)))

/-- Running the program `toksPreProgram T un` on `((tab, lens), (ρ, xs))` returns `toksPre T un tab lens ρ
xs`. -/
theorem toksPreProgram_run (tab : List (H × H)) (lens : List ℕ) (ρ : H) (xs : List (Tok RT × (H × H))) :
    (toksPreProgram T un).run ((tab, lens), (ρ, xs)) = toksPre T un tab lens ρ xs := by
  simp only [toksPreProgram, flatMapWithProgram_run, zipP_run, mapWithProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, runLiftsProgram_run, permFoldProgram_run, constant_run, entProgram_run, inProgram_run,
    mulHProgram, invHProgram, ofFiniteDomain_run, mul_one, tokPreProgram_run, toksPre]

/-! ### Entries -/

/-- **The code of the node of an atom read by a reading.** -/
def preCode (x : PreAtom RT H × ℕ) : ℕ × ℕ × ℕ × Bool :=
  match x.1.1.1 with
  | some a => (1, a, x.2, false)
  | none => (2, x.1.1.2.1, x.2, x.1.1.2.2)

omit [Group H] [Fintype H] in
/-- The pre-code of an atom is the code of its pre-entry. -/
theorem preCode_eq (x : PreAtom RT H × ℕ) : preCode x = termNodeCode (preEntry x).1 := by
  unfold preCode preEntry
  cases x.1.1.1 <;> rfl

/-- The code of the node of an atom read by a reading, as a program. -/
def preCodeProgram : Program (PreAtom RT H × ℕ) (ℕ × ℕ × ℕ × Bool) (prodBitEncoding (preAtomBits RT H) NB)
    termCodeBits :=
  let I := prodBitEncoding (preAtomBits RT H) NB
  let o : Program _ (Option (Fin RT.letters)) I (optionBitEncoding (finBitEncoding RT.letters)) :=
    (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let addr : Program _ ℕ I NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp
    (projectFirst _ _)))
  let ori : Program _ Bool I BB := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp
    (projectFirst _ _)))
  let k : Program _ ℕ I NB := projectSecond _ _
  let isL : Program _ Bool I BB := (ofFiniteDomain (optionBitEncoding (finBitEncoding RT.letters)) BB
    fun o => o.isSome).comp o
  let av : Program _ ℕ I NB := (ofFiniteDomain (optionBitEncoding (finBitEncoding RT.letters)) NB
    fun o => match o with | some a => (a : ℕ) | none => 0).comp o
  (ifProgram isL (natProgram 1) (natProgram 2)).fanout ((ifProgram isL av addr).fanout (k.fanout (ifProgram isL (constant _ BB false) ori)))

omit [Group H] in
/-- Running the program `preCodeProgram (RT := RT) (H := H)` on `x` returns `preCode x`. -/
theorem preCodeProgram_run (x : PreAtom RT H × ℕ) : (preCodeProgram (RT := RT) (H := H)).run x = preCode x := by
  rcases x with ⟨⟨⟨o, a, b⟩, l₁, l₂⟩, k⟩
  cases o <;> simp [preCodeProgram, preCode]

/-- **The entry of an atom read by a reading**, as a program. -/
def preEntryP : Program (PreAtom RT H × ℕ) (TermEntry RT H) (prodBitEncoding (preAtomBits RT H) NB)
    (termEntryBits RT H) :=
  let node : Program _ (TermNode RT.letters) (prodBitEncoding (preAtomBits RT H) NB) (termNodeBits RT.letters) :=
    Program.ofEncodedWord (termNodeBits RT.letters) ((encodeAsBits termCodeBits).comp (preCodeProgram (RT := RT) (H := H)))
      (fun x => (preEntry x).1) fun x => by
        rw [Program.comp_run, encodeAsBits_run, preCodeProgram_run, preCode_eq]
        rfl
  node.fanout ((projectSecond _ _).comp (projectFirst _ _))

/-- Running the program `preEntryP (RT := RT) (H := H)` on `x` returns `preEntry x`. -/
theorem preEntryP_run (x : PreAtom RT H × ℕ) : (preEntryP (RT := RT) (H := H)).run x = preEntry x := by
  simp only [preEntryP, Program.fanout_run, Program.comp_run, Program.ofEncodedWord_run, projectFirst_run,
    projectSecond_run]
  rfl

/-- **The entries of atoms read by the readings from a first reading**, as a program. -/
def preEntriesProgram : Program (ℕ × List (PreAtom RT H)) (List (TermEntry RT H))
    (prodBitEncoding NB (listBitEncoding (preAtomBits RT H))) (listBitEncoding (termEntryBits RT H)) :=
  let I := prodBitEncoding NB (listBitEncoding (preAtomBits RT H))
  let k : Program _ ℕ I NB := projectFirst _ _
  let as : Program _ (List (PreAtom RT H)) I (listBitEncoding (preAtomBits RT H)) := projectSecond _ _
  mapWithProgram (enumProgram as) ((preEntryP (RT := RT) (H := H)).comp (((projectSecond _ _).comp (entProgram _)).fanout
    (addP (inProgram k) ((projectFirst _ _).comp (entProgram _)))))

/-- Running the program `preEntriesProgram (RT := RT) (H := H)` on `(k, as)` returns `preEntries k as`. -/
theorem preEntriesProgram_run (k : ℕ) (as : List (PreAtom RT H)) :
    (preEntriesProgram (RT := RT) (H := H)).run (k, as) = preEntries k as := by
  simp only [preEntriesProgram, mapWithProgram_run, enumProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, entProgram_run, inProgram_run, addP_run, preEntryP_run, preEntries, map_mapIdx_pair]

/-! ### Combs -/

/-- **The node of a concatenation**, as a program. -/
def termCatNodeProgram : Program (ℕ × ℕ) (TermNode RT.letters) (prodBitEncoding NB NB) (termNodeBits RT.letters) :=
  Program.ofEncodedWord (termNodeBits RT.letters) ((encodeAsBits termCodeBits).comp
    ((natProgram 3).fanout ((projectFirst _ _).fanout ((projectSecond _ _).fanout (constant _ BB false)))))
    (fun x => .cat x.1 x.2) fun x => by
      simp only [Program.comp_run, encodeAsBits_run, Program.fanout_run, natProgram_run, projectFirst_run,
        projectSecond_run, constant_run]
      rfl

/-- Running the program `termCatNodeProgram` on `x` returns `.cat x.1 x.2`. -/
@[simp] theorem termCatNodeProgram_run (x : ℕ × ℕ) : (termCatNodeProgram (RT := RT)).run x = .cat x.1 x.2 := rfl

/-- The encoding of a comb: its right lift, its first index and its atoms. -/
local notation "CBI" => prodBitEncoding (prodBitEncoding (liftBits H) NB) (listBitEncoding (termEntryBits RT H))

/-- **The concatenation `t` of a comb**, as a program. -/
def combCatProgram : Program (ℕ × ((H × ℕ) × List (TermEntry RT H))) (TermEntry RT H) (prodBitEncoding NB CBI)
    (termEntryBits RT H) :=
  let I := prodBitEncoding NB CBI
  let t : Program _ ℕ I NB := projectFirst _ _
  let ρ : Program _ H I (liftBits H) := (projectFirst _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
  let b : Program _ ℕ I NB := (projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
  let as : Program _ (List (TermEntry RT H)) I (listBitEncoding (termEntryBits RT H)) :=
    (projectSecond _ _).comp (projectSecond _ _)
  let m : Program _ ℕ I NB := lengthProgram as
  let j : Program _ ℕ I NB := subP (subP m (natProgram 2)) t
  (termCatNodeProgram.comp ((addP b j).fanout (subP (addP (addP b m) t) (natProgram 1)))).fanout
    (ρ.fanout ((projectSecond _ _).comp ((projectSecond _ _).comp (getDP j as (.nil, 1, 1)))))

/-- Running the program `combCatProgram (RT := RT) (H := H)` on `(t, ((ρ, b), as))` returns `combCat ρ b
as t`. -/
theorem combCatProgram_run (t : ℕ) (ρ : H) (b : ℕ) (as : List (TermEntry RT H)) :
    (combCatProgram (RT := RT) (H := H)).run (t, ((ρ, b), as)) = combCat ρ b as t := by
  simp only [combCatProgram, Program.fanout_run, Program.comp_run, termCatNodeProgram_run, addP_run, subP_run, natProgram_run,
    lengthProgram_run, projectFirst_run, projectSecond_run, getDP_run, combCat, termEntry]

/-- **The entries of a right comb of atoms**, as a program. -/
def termCombProgram : Program ((H × ℕ) × List (TermEntry RT H)) (List (TermEntry RT H)) CBI
    (listBitEncoding (termEntryBits RT H)) :=
  let ρ : Program _ H CBI (liftBits H) := (projectFirst _ _).comp (projectFirst _ _)
  let as : Program _ (List (TermEntry RT H)) CBI (listBitEncoding (termEntryBits RT H)) := projectSecond _ _
  let nil : Program _ (TermEntry RT H) CBI (termEntryBits RT H) :=
    (constant _ (termNodeBits RT.letters) .nil).fanout (ρ.fanout ρ)
  let ts : Program _ (List ℕ) CBI (listBitEncoding NB) :=
    (rangeOfProgram (termEntryBits RT H)).comp (takeP (subP (lengthProgram as) (natProgram 1)) as)
  ifProgram (isNatProgram (lengthProgram as) 0) (singleProgram nil) (appP as (mapWithProgram ts (combCatProgram (RT := RT) (H := H))))

/-- Running the program `termCombProgram (RT := RT) (H := H)` on `((ρ, b), as)` returns `termComb ρ b as`. -/
theorem termCombProgram_run (ρ : H) (b : ℕ) (as : List (TermEntry RT H)) :
    (termCombProgram (RT := RT) (H := H)).run ((ρ, b), as) = termComb ρ b as := by
  simp only [termCombProgram, ifProgram_run, isNatProgram_run, lengthProgram_run, singleProgram_run, appP_run, mapWithProgram_run, Program.comp_run,
    Program.fanout_run, constant_run, projectFirst_run, projectSecond_run, rangeOfProgram_run, takeP_run, subP_run,
    natProgram_run, combCatProgram_run, termComb, List.length_eq_zero_iff]
  by_cases h : as = []
  · simp [h]
  · simp [h, List.length_take]

/-- The number of the entries of a comb, as a program. -/
def combLenProgram {I : Type} {eI : BitEncoding I} (k : Program I ℕ eI NB) : Program I ℕ eI NB :=
  ifProgram (isNatProgram k 0) (natProgram 1) (subP (natMulProgram (natProgram 2) k) (natProgram 1))

/-- Running the program `combLenProgram k` on `i` returns `combLen (k.run i)`. -/
@[simp] theorem combLenProgram_run {I : Type} {eI : BitEncoding I} (k : Program I ℕ eI NB) (i : I) :
    (combLenProgram k).run i = combLen (k.run i) := by
  simp only [combLenProgram, ifProgram_run, isNatProgram_run, natProgram_run, subP_run, natMulProgram_run, combLen]
  by_cases h : k.run i = 0 <;> simp [h]

end PreP

/-! ## The blocks of the tokens -/

section Blocks

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Group H] [Fintype H] {Context : Type}
  (N : Context → ℕ) (wd : Context → ℕ → Bool)
  (pb : Context → ℕ → H × List (PreAtom RT H) × List (PreAtom RT H)) (kk : Context → ℕ)

/-- **The number of the atoms of the token `i`**: those of its input and output terms at a word node, none
otherwise. -/
def atomCount (x : Context) (i : ℕ) : ℕ := if wd x i then (pb x i).2.1.length + (pb x i).2.2.length else 0

/-- **The first reading of the token `p`**, after the atoms of the tokens before it. -/
def atomBase (x : Context) (p : ℕ) : ℕ := ((List.range p).map (atomCount wd pb x)).sum

/-- **The block of a word node at a token** (Lemma 14.36): its right lift, the entries of the atoms of its input read by
the readings from the first reading of the token after `kk`, and those of its output after them. -/
def wordTokenBlock (x : Context) (p : ℕ) : TermBlock RT H :=
  ((pb x p).1, preEntries (kk x + atomBase wd pb x p) (pb x p).2.1,
    preEntries (kk x + atomBase wd pb x p + (pb x p).2.1.length) (pb x p).2.2)

/-- **The blocks of the tokens**: the block of every word node, none at the other tokens. -/
def wordTermBlocks (x : Context) : List (Option (TermBlock RT H)) :=
  (List.range (N x)).map fun p => if wd x p then some (wordTokenBlock wd pb kk x p) else none

/-- **The entries of the terms of the word nodes** (Lemma 14.36): the right combs of the blocks of the tokens. -/
def termEntries (x : Context) : List (TermEntry RT H) := blocksEntries (wordTermBlocks N wd pb kk x)

/-- **All the atoms in the order of their readings**: the atoms of the input and the output terms of every word node, in
the order of the tokens. -/
def allAtoms (x : Context) : List (PreAtom RT H) :=
  (List.range (N x)).flatMap fun p => if wd x p then (pb x p).2.1 ++ (pb x p).2.2 else []

omit [Group H] [Fintype H] in
/-- Below `N x`, the word term block at `p` is the word token block when `p` is a word position and
    nothing otherwise. -/
theorem getD_wordTermBlocks (x : Context) {p : ℕ} (hp : p < N x) :
    (wordTermBlocks N wd pb kk x).getD p none = if wd x p then some (wordTokenBlock wd pb kk x p) else none := by
  rw [wordTermBlocks, List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map, List.getElem_range]

end Blocks

/-! ## The blocks as programs -/

section BlocksP

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Group H] [Fintype H] {Context : Type}
  {bits : BitEncoding Context} (rangeTP : Program Context (List ℕ) bits (listBitEncoding NB))
  (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
  (termPbProgram : Program (Context × ℕ) (H × List (PreAtom RT H) × List (PreAtom RT H)) (prodBitEncoding bits NB)
    (prodBitEncoding (liftBits H) (prodBitEncoding (listBitEncoding (preAtomBits RT H))
      (listBitEncoding (preAtomBits RT H)))))
  (kP : Program Context ℕ bits NB)

/-- The context of a token position. -/
local notation "XP" => prodBitEncoding bits NB

/-- **The number of the atoms of a token**, as a program on a position and a context. -/
def atomCountProgram : Program (ℕ × Context) ℕ (prodBitEncoding NB bits) NB :=
  let x : Program _ (Context × ℕ) (prodBitEncoding NB bits) XP := (projectSecond _ _).fanout (projectFirst _ _)
  let v := termPbProgram.comp x
  ifProgram (wordP.comp x) (addP (lengthProgram ((projectFirst _ _).comp ((projectSecond _ _).comp v)))
    (lengthProgram ((projectSecond _ _).comp ((projectSecond _ _).comp v)))) (natProgram 0)

omit [Group H] in
/-- Running the program `atomCountProgram wordP termPbProgram` on `(i, x)` returns `atomCount (fun x p =>
wordP.run (x, p)) (fun x p => termPbProgram.run (x, p)) x i`. -/
theorem atomCountProgram_run (i : ℕ) (x : Context) :
    (atomCountProgram wordP termPbProgram).run (i, x) =
      atomCount (fun x p => wordP.run (x, p)) (fun x p => termPbProgram.run (x, p)) x i := by
  simp only [atomCountProgram, ifProgram_run, addP_run, lengthProgram_run, natProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, atomCount]

/-- **The first reading of a token**, as a program. -/
def atomBaseProgram : Program (Context × ℕ) ℕ XP NB :=
  naturalListSum.comp (mapWithProgram (takeP (projectSecond _ _) (rangeTP.comp (projectFirst _ _)))
    ((atomCountProgram wordP termPbProgram).comp ((entProgram _).fanout ((projectFirst _ _).comp (projectSecond _ _)))))

omit [Group H] in
/-- Running the atom base program returns the base of the atoms at `p`. -/
theorem atomBaseProgram_run (x : Context) (p : ℕ) (hr : rangeTP.run x = List.range ((rangeTP.run x).length))
    (hp : p ≤ (rangeTP.run x).length) :
    (atomBaseProgram rangeTP wordP termPbProgram).run (x, p) =
      atomBase (fun x p => wordP.run (x, p)) (fun x p => termPbProgram.run (x, p)) x p := by
  simp only [atomBaseProgram, Program.comp_run, naturalListSum_run, mapWithProgram_run, takeP_run, projectFirst_run,
    projectSecond_run, Program.fanout_run, entProgram_run, atomCountProgram_run, atomBase]
  rw [hr, List.take_range, Nat.min_eq_left hp]

/-- The number of the entries of the block of a token, as a program on a position and a context. -/
def blockLenProgram : Program (ℕ × Context) ℕ (prodBitEncoding NB bits) NB :=
  let x : Program _ (Context × ℕ) (prodBitEncoding NB bits) XP := (projectSecond _ _).fanout (projectFirst _ _)
  let v := termPbProgram.comp x
  ifProgram (wordP.comp x) (addP (combLenProgram (lengthProgram ((projectFirst _ _).comp ((projectSecond _ _).comp v))))
    (combLenProgram (lengthProgram ((projectSecond _ _).comp ((projectSecond _ _).comp v))))) (natProgram 0)

/-- **The first entry of the block of a token**, as a program. -/
def termBaseProgram : Program (Context × ℕ) ℕ XP NB :=
  naturalListSum.comp (mapWithProgram (takeP (projectSecond _ _) (rangeTP.comp (projectFirst _ _)))
    ((blockLenProgram wordP termPbProgram).comp ((entProgram _).fanout ((projectFirst _ _).comp (projectSecond _ _)))))

/-- **The entries of the block of a token**, as a program: the comb of its input from its first entry and the comb of
its output after it, none at a token without word node. -/
def blockEntriesProgram : Program (Context × ℕ) (List (TermEntry RT H)) XP (listBitEncoding (termEntryBits RT H)) :=
  let x : Program _ Context XP bits := projectFirst _ _
  let ρ : Program _ H XP (liftBits H) := (projectFirst _ _).comp termPbProgram
  let ins : Program _ (List (PreAtom RT H)) XP (listBitEncoding (preAtomBits RT H)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp termPbProgram)
  let outs : Program _ (List (PreAtom RT H)) XP (listBitEncoding (preAtomBits RT H)) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp termPbProgram)
  let k₀ : Program _ ℕ XP NB := addP (kP.comp x) (atomBaseProgram rangeTP wordP termPbProgram)
  let b₀ : Program _ ℕ XP NB := termBaseProgram rangeTP wordP termPbProgram
  let eIn := (preEntriesProgram (RT := RT) (H := H)).comp (k₀.fanout ins)
  let eOut := (preEntriesProgram (RT := RT) (H := H)).comp ((addP k₀ (lengthProgram ins)).fanout outs)
  ifProgram wordP (appP ((termCombProgram (RT := RT) (H := H)).comp ((ρ.fanout b₀).fanout eIn))
    ((termCombProgram (RT := RT) (H := H)).comp ((ρ.fanout (addP b₀ (combLenProgram (lengthProgram ins)))).fanout eOut)))
    (constant _ (listBitEncoding (termEntryBits RT H)) [])

/-- **The entries of the terms of the word nodes**, as a program: the entries of the blocks of the tokens in the
order of the tokens. -/
def termEntriesProgram : Program Context (List (TermEntry RT H)) bits (listBitEncoding (termEntryBits RT H)) :=
  flatMapWithProgram rangeTP ((blockEntriesProgram rangeTP wordP termPbProgram kP).comp ((projectSecond _ _).fanout (projectFirst _ _)))

/-- **The root of the input comb of a token**, as a program. -/
def termInProgram : Program (Context × ℕ) ℕ XP NB :=
  subP (addP (termBaseProgram rangeTP wordP termPbProgram) (combLenProgram (lengthProgram ((projectFirst _ _).comp ((projectSecond _ _).comp
    termPbProgram))))) (natProgram 1)

/-- **The root of the output comb of a token**, as a program. -/
def termOutProgram : Program (Context × ℕ) ℕ XP NB :=
  subP (addP (addP (termBaseProgram rangeTP wordP termPbProgram)
    (combLenProgram (lengthProgram ((projectFirst _ _).comp ((projectSecond _ _).comp termPbProgram)))))
    (combLenProgram (lengthProgram ((projectSecond _ _).comp ((projectSecond _ _).comp termPbProgram))))) (natProgram 1)

/-- **The entry and the reading of the atom `j` of the output of a token**, as a program: the atoms of the output comb
come first, after the input comb, and are read after the atoms of the input. -/
def termAtomProgram : Program ((Context × ℕ) × ℕ) (ℕ × ℕ) (prodBitEncoding XP NB) (prodBitEncoding NB NB) :=
  let xp : Program _ (Context × ℕ) (prodBitEncoding XP NB) XP := projectFirst _ _
  let j : Program _ ℕ (prodBitEncoding XP NB) NB := projectSecond _ _
  let nIn : Program _ ℕ (prodBitEncoding XP NB) NB :=
    lengthProgram ((projectFirst _ _).comp ((projectSecond _ _).comp (termPbProgram.comp xp)))
  (addP (addP ((termBaseProgram rangeTP wordP termPbProgram).comp xp) (combLenProgram nIn)) j).fanout
    (addP (addP (addP (kP.comp ((projectFirst _ _).comp xp)) ((atomBaseProgram rangeTP wordP termPbProgram).comp xp)) nIn) j)

/-! ### The run lemmas -/

variable (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length)

set_option quotPrecheck false in
/-- The number of the token positions. -/
local notation "NT" => fun x => (rangeTP.run x).length
set_option quotPrecheck false in
/-- The word nodes. -/
local notation "WD" => fun x p => wordP.run (x, p)
set_option quotPrecheck false in
/-- The data of the tokens. -/
local notation "PB" => fun x p => termPbProgram.run (x, p)

omit [Group H] in
/-- Running the block length program returns the length of the block at `i`. -/
theorem blockLenProgram_run (i : ℕ) (x : Context) :
    (blockLenProgram wordP termPbProgram).run (i, x) =
      if wordP.run (x, i) then combLen (termPbProgram.run (x, i)).2.1.length + combLen (termPbProgram.run (x, i)).2.2.length
      else 0 := by
  simp only [blockLenProgram, ifProgram_run, addP_run, combLenProgram_run, lengthProgram_run, natProgram_run, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run]

omit [Group H] in
/-- The length of a word term block is the block length program at that index. -/
theorem blockLen_wordTermBlocks (x : Context) {i : ℕ} (hi : i < (rangeTP.run x).length) :
    blockLen ((wordTermBlocks NT WD PB (fun x => kP.run x) x).getD i none) = (blockLenProgram wordP termPbProgram).run (i, x) := by
  rw [getD_wordTermBlocks _ _ _ _ x hi, blockLenProgram_run]
  by_cases h : wordP.run (x, i)
  · simp only [h, ↓reduceIte, blockLen_some, wordTokenBlock, length_preEntries]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rfl

include hr in
omit [Group H] in
/-- **The program of the first entry of a token computes the first index of its block.** -/
theorem termBaseProgram_run (x : Context) {p : ℕ} (hp : p ≤ (rangeTP.run x).length) :
    (termBaseProgram rangeTP wordP termPbProgram).run (x, p) = blockBase (wordTermBlocks NT WD PB (fun x => kP.run x) x) p := by
  simp only [termBaseProgram, Program.comp_run, naturalListSum_run, mapWithProgram_run, takeP_run, projectFirst_run,
    projectSecond_run, Program.fanout_run, entProgram_run, blockBase]
  rw [hr x, List.take_range, Nat.min_eq_left hp]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  exact (blockLen_wordTermBlocks rangeTP wordP termPbProgram kP x (by omega)).symm

include hr in
/-- **The program of the entries of a token computes the entries of its block.** -/
theorem blockEntriesProgram_run (x : Context) {p : ℕ} (hp : p < (rangeTP.run x).length) :
    (blockEntriesProgram rangeTP wordP termPbProgram kP).run (x, p) =
      tokenEntries (wordTermBlocks NT WD PB (fun x => kP.run x) x) p := by
  unfold tokenEntries
  rw [getD_wordTermBlocks _ _ _ _ x hp]
  simp only [blockEntriesProgram, ifProgram_run, appP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, addP_run, lengthProgram_run, combLenProgram_run, preEntriesProgram_run, termCombProgram_run, constant_run,
    atomBaseProgram_run rangeTP wordP termPbProgram x p (hr x) hp.le, termBaseProgram_run rangeTP wordP termPbProgram kP hr x hp.le]
  by_cases h : wordP.run (x, p)
  · simp only [h, ↓reduceIte, blockEntries, wordTokenBlock, length_preEntries]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

include hr in
/-- **The program of the entries of the terms of the word nodes computes them**. -/
theorem termEntriesProgram_run (x : Context) :
    (termEntriesProgram rangeTP wordP termPbProgram kP).run x = termEntries NT WD PB (fun x => kP.run x) x := by
  simp only [termEntriesProgram, flatMapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, termEntries, blocksEntries]
  have hl : (wordTermBlocks NT WD PB (fun x => kP.run x) x).length = (rangeTP.run x).length := by
    simp [wordTermBlocks]
  rw [hl]
  conv_lhs => rw [hr x]
  refine List.flatMap_congr fun p hp => ?_
  rw [List.mem_range] at hp
  exact blockEntriesProgram_run rangeTP wordP termPbProgram kP hr x hp

include hr in
omit [Group H] in
/-- **The roots of the input and the output combs of a token.** -/
theorem termInProgram_run (x : Context) {p : ℕ} (hp : p ≤ (rangeTP.run x).length) :
    (termInProgram rangeTP wordP termPbProgram).run (x, p) =
      blockBase (wordTermBlocks NT WD PB (fun x => kP.run x) x) p + combLen (termPbProgram.run (x, p)).2.1.length - 1 := by
  simp only [termInProgram, subP_run, addP_run, natProgram_run, combLenProgram_run, lengthProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, termBaseProgram_run rangeTP wordP termPbProgram kP hr x hp]

include hr in
omit [Group H] in
/-- Under `hp`, running the program `termOutProgram rangeTP wordP termPbProgram` on `(x, p)` returns the value
of `blockBase` given in the statement. -/
theorem termOutProgram_run (x : Context) {p : ℕ} (hp : p ≤ (rangeTP.run x).length) :
    (termOutProgram rangeTP wordP termPbProgram).run (x, p) =
      blockBase (wordTermBlocks NT WD PB (fun x => kP.run x) x) p + combLen (termPbProgram.run (x, p)).2.1.length +
        combLen (termPbProgram.run (x, p)).2.2.length - 1 := by
  simp only [termOutProgram, subP_run, addP_run, natProgram_run, combLenProgram_run, lengthProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, termBaseProgram_run rangeTP wordP termPbProgram kP hr x hp]

include hr in
/-- **The entries of a word node sit inside the entries of the terms**: from its first entry, the root of its
input comb, then the root of its output comb, before the end. -/
theorem termEntries_visit (x : Context) {p : ℕ} (hp : p < (rangeTP.run x).length) (hw : wordP.run (x, p) = true) :
    (termBaseProgram rangeTP wordP termPbProgram).run (x, p) ≤ (termInProgram rangeTP wordP termPbProgram).run (x, p) ∧
      (termInProgram rangeTP wordP termPbProgram).run (x, p) < (termOutProgram rangeTP wordP termPbProgram).run (x, p) ∧
      (termOutProgram rangeTP wordP termPbProgram).run (x, p) < (termEntries NT WD PB (fun x => kP.run x) x).length := by
  rw [termInProgram_run rangeTP wordP termPbProgram kP hr x hp.le, termOutProgram_run rangeTP wordP termPbProgram kP hr x hp.le,
    termBaseProgram_run rangeTP wordP termPbProgram kP hr x hp.le]
  have h₁ := combLen_pos (termPbProgram.run (x, p)).2.1.length
  have h₂ := combLen_pos (termPbProgram.run (x, p)).2.2.length
  have hlen : blockBase (wordTermBlocks NT WD PB (fun x => kP.run x) x) p +
      blockLen ((wordTermBlocks NT WD PB (fun x => kP.run x) x).getD p none) ≤
        (termEntries NT WD PB (fun x => kP.run x) x).length := by
    rw [termEntries, length_blocksEntries, ← blockBase_succ]
    unfold blockBase
    have hl : (wordTermBlocks NT WD PB (fun x => kP.run x) x).length = (rangeTP.run x).length := by
      simp [wordTermBlocks]
    rw [hl]
    obtain ⟨m, hm⟩ : ∃ m, (rangeTP.run x).length = p + 1 + m := ⟨_, (Nat.add_sub_cancel' hp).symm⟩
    rw [hm, List.range_add (n := p + 1) (m := m), List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  rw [blockLen_wordTermBlocks rangeTP wordP termPbProgram kP x hp, blockLenProgram_run, hw] at hlen
  simp only [↓reduceIte] at hlen
  refine ⟨by omega, by omega, by omega⟩

end BlocksP

end SymPlGH.Record.Direct
