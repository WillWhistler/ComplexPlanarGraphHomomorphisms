module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoCopyBaseP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSiteP

/-!
# The strip nodes of the evaluation expression as programs (Section 14.10, Lemma 14.47; Lemma 14.37)

The strip nodes of a list of strips (`stripsFrom`) are the strip nodes one by one, the strip `j` at the base plus the
lengths of the strip nodes before it (`stripsFrom_eq`); the decoration node of the strip at an offset (`stripAddr`) is
the top of its block (`stripAddr_eq`). So the strip nodes, the addresses read by the island entries
(`Record.privCopyBase`) and the strip entries with the ports of their cups (`Record.privStripCores`) are programs
(`stripsFromP`, `privCopyBaseP`, `privStripCoresP`, with their `_run` lemmas).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB RB ifProgram ifProgram_run andP andP_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run takeP takeP_run
  lengthProgram lengthProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  isNatProgram isNatProgram_run)

/-! ## Closed forms -/

theorem stripsFrom_eq : ∀ (b : ℕ) (ss : List (ℕ × (ℕ × Bool))),
    stripsFrom b ss = (ss.mapIdx fun j s =>
      stripBlock (b + ((ss.take j).map fun s' => stripLen s'.2).sum) s.2).flatten
  | _, [] => rfl
  | b, (off, q) :: rest => by
      rw [stripsFrom, stripsFrom_eq (b + stripLen q) rest, List.mapIdx_cons, List.flatten_cons]
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      congr 2
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp only [List.getElem_mapIdx, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- **The decoration node of the strip at an offset**: the top of its block, at the base plus the lengths of the strip
nodes before it; the end of the strip nodes off the list. -/
theorem stripAddr_eq : ∀ (b : ℕ) (ss : List (ℕ × (ℕ × Bool))) (off : ℕ),
    stripAddr b ss off =
      match ss.findIdx? (fun s => decide (s.1 = off)) with
      | some i => stripTop (b + ((ss.take i).map fun s => stripLen s.2).sum) (ss.getD i (0, (0, false))).2
      | none => b + (ss.map fun s => stripLen s.2).sum
  | b, [], off => by simp [stripAddr]
  | b, (o', q) :: rest, off => by
      rw [List.findIdx?_cons]
      by_cases h : o' = off
      · simp [stripAddr, h]
      · simp only [stripAddr, h, ↓reduceIte, decide_false, Bool.false_eq_true]
        rw [stripAddr_eq (b + stripLen q) rest off]
        cases rest.findIdx? (fun s => decide (s.1 = off)) <;> simp [Nat.add_assoc]

/-- **The address read by an island entry at a record**: the decoration node of a strip, the base of the copy of a
leaf. -/
theorem privCopyBase_eq {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word)
    (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (slL dlL : ℕ → Bool) (varOf : ℕ → ℕ) (r : Record) (off : ℕ) :
    Record.privCopyBase Cat Ev wl K starts slL dlL varOf r off =
      match (Record.privStripCores Cat Ev K starts slL r).findIdx? (fun s => decide (s.1 = off)) with
      | some i => stripTop (Record.privStripBase Cat Ev wl K starts slL dlL varOf r +
          (((Record.privStripCores Cat Ev K starts slL r).take i).map fun s => stripLen s.2).sum)
          ((Record.privStripCores Cat Ev K starts slL r).getD i (0, (0, false))).2
      | none => copyBase (Record.privP0 Cat Ev wl K starts varOf r).length
          (Record.privCores Cat Ev K starts slL dlL r) off := by
  unfold Record.privCopyBase
  rw [stripAddr_eq]
  cases hf : (Record.privStripCores Cat Ev K starts slL r).findIdx? (fun s => decide (s.1 = off)) with
  | none =>
      have : off ∉ (Record.privStripCores Cat Ev K starts slL r).map Prod.fst := by
        intro hm
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
        have := List.findIdx?_eq_none_iff.mp hf s hs
        simp at this
      simp [this]
  | some i =>
      have : off ∈ (Record.privStripCores Cat Ev K starts slL r).map Prod.fst := by
        obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
        exact List.mem_map.mpr ⟨_, List.getElem_mem hlt, by simpa using hp⟩
      simp [this]

/-! ## The programs -/

section Prog

variable {Z : Type} {eZ : BitEncoding Z}

/-- The encoding of a strip with its offset and port. -/
abbrev SsB : BitEncoding (ℕ × (ℕ × Bool)) := prodBitEncoding NB PB

/-- The number of nodes of a strip node over a port, as a program. -/
def stripLenP {J : Type} {eJ : BitEncoding J} (qb : Program J Bool eJ BB) : Program J ℕ eJ NB :=
  ifProgram qb (natProgram 2) (natProgram 1)

@[simp] theorem stripLenP_run {J : Type} {eJ : BitEncoding J} (qb : Program J Bool eJ BB) (j : J) :
    (stripLenP qb).run j = stripLen (0, qb.run j) := by
  simp only [stripLenP, ifProgram_run, natProgram_run, stripLen]

variable (ssP : Program Z (List (ℕ × (ℕ × Bool))) eZ (listBitEncoding SsB)) (bP : Program Z ℕ eZ NB)

/-- The base of the strip `j` of a list, as a program on the position. -/
def stripBaseAtP {J : Type} {eJ : BitEncoding J} (ss : Program J (List (ℕ × (ℕ × Bool))) eJ (listBitEncoding SsB))
    (b j : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  addP b (naturalListSum.comp (mapWithProgram (takeP j ss)
    (stripLenP ((projectSecond NB BB).comp ((projectSecond NB PB).comp (entProgram SsB))))))

theorem stripBaseAtP_run {J : Type} {eJ : BitEncoding J}
    (ss : Program J (List (ℕ × (ℕ × Bool))) eJ (listBitEncoding SsB)) (b j : Program J ℕ eJ NB) (x : J) :
    (stripBaseAtP ss b j).run x = b.run x + (((ss.run x).take (j.run x)).map fun s => stripLen s.2).sum := by
  simp only [stripBaseAtP, addP_run, Program.comp_run, naturalListSum_run, mapWithProgram_run, takeP_run, stripLenP_run,
    projectSecond_run, entProgram_run, List.map_take]
  congr 2

/-- **The strip nodes of a list of strips**, as a program. -/
def stripsFromP : Program Z DecoProgram eZ decoProgramBits :=
  let s : Program ((ℕ × (ℕ × (ℕ × Bool))) × Z) (ℕ × (ℕ × Bool)) _ SsB := (projectSecond NB SsB).comp (entProgram _)
  let q1 := (projectFirst NB BB).comp ((projectSecond NB PB).comp s)
  let qb := (projectSecond NB BB).comp ((projectSecond NB PB).comp s)
  let base := stripBaseAtP (inProgram ssP) (inProgram bP) ((projectFirst NB SsB).comp (entProgram _))
  flatMapWithProgram (enumProgram ssP)
    (ifProgram qb (EvenProg.consP (dualNP q1) (singleProgram (decoNP (addP base (natProgram 1)) base))) (singleProgram (decoNP base q1)))

theorem stripsFromP_run (z : Z) : (stripsFromP ssP bP).run z = stripsFrom (bP.run z) (ssP.run z) := by
  rw [stripsFrom_eq, stripsFromP, flatMapWithProgram_run, enumProgram_run, List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_mapIdx]
  simp only [ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, stripBaseAtP_run, inProgram_run,
    stripBlock, EvenProg.consP_run, singleProgram_run, dualNP_run, decoNP_run, addP_run, natProgram_run, List.map_take]

variable (csP : Program Z (List (ℕ × Word)) eZ CsB) (b0P offP : Program Z ℕ eZ NB)

/-- **The address read by the island entry at an offset** (`Record.privCopyBase`), as a program from the strips, the
base of the strip nodes, the leaf entries with their words and the base of the copies. -/
def privCopyBaseP : Program Z ℕ eZ NB :=
  let i : Program (ℕ × Z) ℕ _ NB := entProgram NB
  let s : Program (ℕ × Z) (ℕ × (ℕ × Bool)) _ SsB := getDP i (inProgram ssP) (0, (0, false))
  let qb := (projectSecond NB BB).comp ((projectSecond NB PB).comp s)
  optCase (findIdxP ssP (eqNatV ((projectFirst NB PB).comp (entProgram SsB)) (inProgram offP))) 0
    (addP (stripBaseAtP (inProgram ssP) (inProgram bP) i) (ifProgram qb (natProgram 1) (natProgram 0))) (copyBaseP csP b0P offP)

theorem privCopyBaseP_run {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word)
    (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (slL dlL : ℕ → Bool) (varOf : ℕ → ℕ) (r : Record) (z : Z)
    (hss : ssP.run z = Record.privStripCores Cat Ev K starts slL r)
    (hb : bP.run z = Record.privStripBase Cat Ev wl K starts slL dlL varOf r)
    (hcs : csP.run z = Record.privCores Cat Ev K starts slL dlL r)
    (hb0 : b0P.run z = (Record.privP0 Cat Ev wl K starts varOf r).length) :
    (privCopyBaseP ssP bP csP b0P offP).run z = Record.privCopyBase Cat Ev wl K starts slL dlL varOf r (offP.run z) := by
  have hf : (ssP.run z).findIdx? (fun a =>
      (eqNatV ((projectFirst NB PB).comp (entProgram SsB)) (inProgram offP)).run (a, z)) =
      (ssP.run z).findIdx? (fun s => decide (s.1 = offP.run z)) := by congr 1
  rw [privCopyBase_eq, privCopyBaseP, optCase_run, findIdxP_run, hf, hss]
  cases (Record.privStripCores Cat Ev K starts slL r).findIdx? (fun s => decide (s.1 = offP.run z)) with
  | none => rw [copyBaseP_run, hcs, hb0]
  | some i =>
      simp only [addP_run, stripBaseAtP_run, inProgram_run, entProgram_run, hss, hb, ifProgram_run, Program.comp_run,
        projectSecond_run, getDP_run, natProgram_run, stripTop]
      split_ifs <;> rfl

/-- **The decoration node of the strip at an offset** (`stripAddr`), as a program. -/
def stripAddrP : Program Z ℕ eZ NB :=
  let i : Program (ℕ × Z) ℕ _ NB := entProgram NB
  let s : Program (ℕ × Z) (ℕ × (ℕ × Bool)) _ SsB := getDP i (inProgram ssP) (0, (0, false))
  let qb := (projectSecond NB BB).comp ((projectSecond NB PB).comp s)
  optCase (findIdxP ssP (eqNatV ((projectFirst NB PB).comp (entProgram SsB)) (inProgram offP))) 0
    (addP (stripBaseAtP (inProgram ssP) (inProgram bP) i) (ifProgram qb (natProgram 1) (natProgram 0)))
    (addP bP (naturalListSum.comp (mapWithProgram ssP
      (stripLenP ((projectSecond NB BB).comp ((projectSecond NB PB).comp (entProgram SsB)))))))

theorem stripAddrP_run (z : Z) : (stripAddrP ssP bP offP).run z = stripAddr (bP.run z) (ssP.run z) (offP.run z) := by
  have hf : (ssP.run z).findIdx? (fun a =>
      (eqNatV ((projectFirst NB PB).comp (entProgram SsB)) (inProgram offP)).run (a, z)) =
      (ssP.run z).findIdx? (fun s => decide (s.1 = offP.run z)) := by congr 1
  rw [stripAddr_eq, stripAddrP, optCase_run, findIdxP_run, hf]
  cases (ssP.run z).findIdx? (fun s => decide (s.1 = offP.run z)) with
  | none =>
      simp only [addP_run, Program.comp_run, naturalListSum_run, mapWithProgram_run, stripLenP_run, projectSecond_run,
        entProgram_run]
      rfl
  | some i =>
      simp only [addP_run, stripBaseAtP_run, inProgram_run, entProgram_run, ifProgram_run, Program.comp_run,
        projectSecond_run, getDP_run, natProgram_run, stripTop]
      split_ifs <;> rfl

end Prog

/-! ## The strip entries with their ports -/

section Cores

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (slL : ℕ → Bool)

theorem islStripE_nodeTok {c : CExpr P.R.signature} {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom c 0 0) (trL : ℕ) :
    islStripE trL slL e.2.2 = stripTokB trL slL (nodeTok e.2.2) := by
  rcases isWord_of_mem_wordNodes c 0 0 e he with ⟨l, s, t, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ <;>
    rw [hJ] <;> simp [islStripE, stripTokB, nodeTok, CExpr.tokens]

/-- **The port of the cup of the site of a strip from its site read off the tags.** -/
theorem sitePort_eq (r : Record)
    (hP : (Record.evalWith Cat Ev K starts r).2.tokens.length ≤ (Record.privTags Cat Ev K starts r).length)
    (hQ : (Record.plusD Cat K r).tokens.length ≤ (Record.pubTags Cat K r).length) (off : ℕ) :
    sitePort (Record.privStripSite Cat Ev K starts slL r off) =
      ((stripSiteT Cat.transLabel slL (Record.privWordTags Cat Ev K starts r) (Record.pubWordTags Cat K r) off).map
        Prod.snd).getD (0, false) := by
  rw [stripSiteT_eq Cat Ev K starts slL r hP hQ]
  cases Record.privStripSite Cat Ev K starts slL r off with
  | none => rfl
  | some e =>
      obtain ⟨a, o, J⟩ := e
      cases J <;> rfl

end Cores

section CoresProg

variable {Z : Type} {eZ : BitEncoding Z} (trL : ℕ) (slLP : Program ℕ Bool NB BB)
  (privWT pubWT : Program Z (List (ℕ × ℕ × CToken × CToken)) eZ (listBitEncoding WTTB))
  (tokP : Program Z (List CToken) eZ (listBitEncoding ctokenBits))

/-- **The strip entries of an expression with the ports of their cups**, as a program from its tokens and the word
nodes with their tags. -/
def privStripCoresP : Program Z (List (ℕ × (ℕ × Bool))) eZ (listBitEncoding SsB) :=
  let off : Program (EX Z) ℕ (EXB eZ) NB := (projectFirst NB _).comp (entProgram wTB)
  let port : Program (EX Z) (ℕ × Bool) (EXB eZ) PB :=
    optCase (stripSiteP trL slLP (inProgram privWT) (inProgram pubWT) off) (0, (0, false))
      ((projectSecond NB PB).comp (entProgram _)) (constant _ PB (0, false))
  flatMapWithProgram (wordToksP tokP)
    (ifProgram (stripTokP trL slLP (exTok (eI := eZ))) (singleProgram (off.fanout port)) (constant _ (listBitEncoding SsB) []))

theorem privStripCoresP_run {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
    (starts : ℕ → ℕ → ℕ → Bool) (z : Z) (r : Record) (htok : tokP.run z = (Record.evalWith Cat Ev K starts r).2.tokens)
    (hpriv : privWT.run z = Record.privWordTags Cat Ev K starts r) (hpub : pubWT.run z = Record.pubWordTags Cat K r)
    (hP : (Record.evalWith Cat Ev K starts r).2.tokens.length ≤ (Record.privTags Cat Ev K starts r).length)
    (hQ : (Record.plusD Cat K r).tokens.length ≤ (Record.pubTags Cat K r).length) :
    (privStripCoresP Cat.transLabel slLP privWT pubWT tokP).run z = Record.privStripCores Cat Ev K starts slLP.run r := by
  unfold privStripCoresP Record.privStripCores
  rw [flatMapWithProgram_run, wordToksP_run, htok, wordToksFrom_tokens, List.flatMap_map]
  apply flatMap_eq_filterMap_mem
  intro e he
  simp only [Function.comp_apply, ifProgram_run, stripTokP_run, exTok, Program.comp_run, projectSecond_run, entProgram_run,
    ← islStripE_nodeTok slLP.run he]
  split_ifs with hs
  · simp only [singleProgram_run, Program.fanout_run, Program.comp_run, projectFirst_run, entProgram_run, optCase_run,
      stripSiteP_run, inProgram_run, hpriv, hpub, sitePort_eq Cat Ev K starts slLP.run r hP hQ]
    cases stripSiteT Cat.transLabel slLP.run (Record.privWordTags Cat Ev K starts r) (Record.pubWordTags Cat K r) e.1 <;>
      simp [constant_run]
  · simp [constant_run]

end CoresProg

end SymPlGH.Paper.Section14Record
