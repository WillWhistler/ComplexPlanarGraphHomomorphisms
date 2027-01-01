module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripValues
public import SymPlGH.Paper.Section14RecordPlusDecoLetterAtP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoMembers

/-!
# The sites of the strips and their decorated letters as programs (Section 14.10, Lemma 14.47; Lemma 14.37)

The word nodes of an expression with their tags (`wordTagsFrom`) carry the tokens of the word nodes at their offsets
(`wordTags_node`, `find_wordTags`). So the strips and the cups of a node are read off the tokens of the word nodes
(`stripTokB`, `cupTokB`), and the site of a strip in `D⁺` with its leaf and port is read off the two lists of word
nodes with their tags (`stripSiteT`, `stripSiteT_eq`). The decorated letter of the turn slot of a cup of `D⁺`
(`Record.pubCupLetter`) is the decorated letter of its node at the place counted from the end at a dual port
(`pubCupLetter_eq`). All of these are programs (`stripSiteP`, `pubCupLetterP`, `privStripLabP`, with their `_run`
lemmas).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB ifProgram ifProgram_run andP andP_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run subP subP_run notP notP_run
  addP addP_run)

/-! ## The word nodes with their tags -/

section Tags

variable {n : ℕ} {S : CouponSignature n}

theorem fst_getElem_wordNodesFrom (c : CExpr S) (i : ℕ) (hi : i < (wordNodesFrom c 0 0).length) :
    ((wordNodesFrom c 0 0)[i]).1 = i := by
  have h := congrArg (fun l => l[i]?) (offsets_wordNodesFrom c 0 0)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at h
  have hlen : (wordNodesFrom c 0 0).length = nWord c := by
    simpa using congrArg List.length (offsets_wordNodesFrom c 0 0)
  rw [List.getElem?_range' (by omega)] at h
  simpa using h

/-- **The word node at an offset is found by its offset.** -/
theorem find?_offset_wordNodesFrom (c : CExpr S) (h : ℕ) :
    (wordNodesFrom c 0 0).find? (fun e => decide (e.1 = h)) = (wordNodesFrom c 0 0)[h]? := by
  by_cases hh : h < (wordNodesFrom c 0 0).length
  · rw [List.getElem?_eq_getElem hh, List.find?_eq_some_iff_getElem]
    refine ⟨by simp [fst_getElem_wordNodesFrom c h hh], h, hh, rfl, fun j hj => ?_⟩
    simp [fst_getElem_wordNodesFrom c j (by omega)]
    omega
  · rw [List.getElem?_eq_none (by omega), List.find?_eq_none]
    intro e he
    obtain ⟨hl, hg⟩ := getElem_wordNodesFrom c he
    simp only [decide_eq_true_eq]
    omega

variable (c : CExpr S) (A : List CToken) (hA : c.tokens.length ≤ A.length)
include hA

theorem map_wordTags :
    (wordTagsFrom (c.tokens.zip A) 0 0).map (fun x => (x.1, x.2.1, x.2.2.1)) =
      (wordNodesFrom c 0 0).map fun e => (e.1, e.2.1, nodeTok e.2.2) := by
  rw [map_wordTagsFrom _ _ _ _ hA, wordToksFrom_tokens]

/-- **A word node with its tag carries the token of the word node at its offset.** -/
theorem wordTags_node {x : ℕ × ℕ × CToken × CToken} (hx : x ∈ wordTagsFrom (c.tokens.zip A) 0 0) :
    ∃ e ∈ wordNodesFrom c 0 0, (wordNodesFrom c 0 0)[x.1]? = some e ∧ e.2.1 = x.2.1 ∧ nodeTok e.2.2 = x.2.2.1 := by
  have hm : (x.1, x.2.1, x.2.2.1) ∈ (wordNodesFrom c 0 0).map fun e => (e.1, e.2.1, nodeTok e.2.2) := by
    rw [← map_wordTags c A hA]; exact List.mem_map_of_mem hx
  obtain ⟨e, he, hee⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at hee
  obtain ⟨h1, h2, h3⟩ := hee
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom c he
  refine ⟨e, he, ?_, h2, h3⟩
  rw [← h1, List.getElem?_eq_getElem hl, hg]

/-- **The word node with its tag at an offset** carries the leaf and the token of the word node at that offset. -/
theorem find_wordTags (h : ℕ) :
    ((wordTagsFrom (c.tokens.zip A) 0 0).find? fun y => decide (y.1 = h)).map (fun y => (y.2.1, y.2.2.1)) =
      ((wordNodesFrom c 0 0)[h]?).map fun e => (e.2.1, nodeTok e.2.2) := by
  have h1 : ((wordTagsFrom (c.tokens.zip A) 0 0).find? fun y => decide (y.1 = h)).map
      (fun x => (x.1, x.2.1, x.2.2.1)) =
      ((wordNodesFrom c 0 0).find? fun e => decide (e.1 = h)).map fun e => (e.1, e.2.1, nodeTok e.2.2) := by
    have e1 : ∀ {α : Type} (l : List α) (f : α → ℕ × ℕ × CToken),
        (l.find? fun y => decide ((f y).1 = h)).map f = (l.map f).find? fun z => decide (z.1 = h) :=
      fun l f => by rw [List.find?_map]; rfl
    have a := e1 (wordTagsFrom (c.tokens.zip A) 0 0) (fun x => (x.1, x.2.1, x.2.2.1))
    have b := e1 (wordNodesFrom c 0 0) (fun e => (e.1, e.2.1, nodeTok e.2.2))
    rw [map_wordTags c A hA] at a
    exact a.trans b.symm
  rw [find?_offset_wordNodesFrom] at h1
  have h2 := congrArg (Option.map fun z : ℕ × ℕ × CToken => (z.2.1, z.2.2)) h1
  simpa [Option.map_map, Function.comp_def] using h2

end Tags

/-! ## The strips and the cups from the tokens -/

section Site

/-- **A strip token**, as a test. -/
def stripTokB (trL : ℕ) (slL : ℕ → Bool) (t : CToken) : Bool := t.1 == 2 && (t.2.1 != trL && slL t.2.1)

/-- **A cup token**, as a test. -/
def cupTokB (t : CToken) : Bool := t.1 == 4

variable {P : PlusData}

theorem stripAtB_tok (slL : ℕ → Bool) (trL : ℕ) (c : CExpr P.R.signature) (A : List CToken)
    (hA : c.tokens.length ≤ A.length) {x : ℕ × ℕ × CToken × CToken} (hx : x ∈ wordTagsFrom (c.tokens.zip A) 0 0) :
    stripAtB slL trL c x.1 = stripTokB trL slL x.2.2.1 := by
  obtain ⟨e, he, hg, -, ht⟩ := wordTags_node c A hA hx
  unfold stripAtB
  rw [hg, ← ht]
  obtain ⟨o', k', J⟩ := e
  rcases isWord_of_mem_wordNodes c 0 0 _ he with ⟨l, s, t, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ <;>
    simp only at hJ <;> subst hJ <;> simp [stripTokB, nodeTok, CExpr.tokens]

theorem cupAtB_tok (c : CExpr P.R.signature) (A : List CToken) (hA : c.tokens.length ≤ A.length)
    {x : ℕ × ℕ × CToken × CToken} (hx : x ∈ wordTagsFrom (c.tokens.zip A) 0 0) :
    cupAtB c x.1 = cupTokB x.2.2.1 := by
  obtain ⟨e, he, hg, -, ht⟩ := wordTags_node c A hA hx
  unfold cupAtB
  rw [hg, ← ht]
  obtain ⟨o', k', J⟩ := e
  rcases isWord_of_mem_wordNodes c 0 0 _ he with ⟨l, s, t, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ <;>
    simp only at hJ <;> subst hJ <;> simp [cupTokB, nodeTok, CExpr.tokens]

/-- The leaf and the port of a cup word node. -/
def cupSite (e : ℕ × ℕ × CExpr P.R.signature) : Option (ℕ × (ℕ × Bool)) :=
  match e.2.2 with
  | .cup q => some (e.2.1, q)
  | _ => none

/-- The leaf and the port of a word node from its leaf and its token, at a cup. -/
def cupSiteT (p : ℕ × CToken) : Option (ℕ × (ℕ × Bool)) := if p.2.1 = 4 then some (p.1, p.2.2.2.1) else none

/-- **The site of a strip of the evaluation expression in `D⁺`**, its leaf and port, from the word nodes of the
evaluation expression and of `D⁺` with their tags (`Record.privStripSite`). -/
def stripSiteT (trL : ℕ) (slL : ℕ → Bool) (privWT pubWT : List (ℕ × ℕ × CToken × CToken)) (off : ℕ) :
    Option (ℕ × (ℕ × Bool)) :=
  (privWT.find? fun x => decide (x.1 = off)).bind fun x =>
    (((pubWT.filter fun y => y.2.2.2.1 == x.2.2.2.1 && cupTokB y.2.2.1).map Prod.fst)[2 *
        (privWT.filter fun y => decide (y.1 < off) && y.2.2.2.1 == x.2.2.2.1 && stripTokB trL slL y.2.2.1).length +
          1]?).bind fun h => ((pubWT.find? fun y => decide (y.1 = h)).map fun y => (y.2.1, y.2.2.1)).bind cupSiteT

variable (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool)
  (slL : ℕ → Bool)

/-- **The site of a strip is read off the word nodes with their tags**, when the tags name the tokens. -/
theorem stripSiteT_eq (r : Record)
    (hP : (Record.evalWith Cat Ev K starts r).2.tokens.length ≤ (Record.privTags Cat Ev K starts r).length)
    (hQ : (Record.plusD Cat K r).tokens.length ≤ (Record.pubTags Cat K r).length) (off : ℕ) :
    stripSiteT Cat.transLabel slL (Record.privWordTags Cat Ev K starts r) (Record.pubWordTags Cat K r) off =
      (Record.privStripSite Cat Ev K starts slL r off).bind cupSite := by
  unfold stripSiteT Record.privStripSite Record.privTagOf Record.privStripIdx Record.pubNodeCups
  simp only [Option.bind_map]
  cases hx : (Record.privWordTags Cat Ev K starts r).find? (fun x => decide (x.1 = off)) with
  | none => rfl
  | some x =>
      simp only [Option.bind_some, Function.comp_apply]
      have hf1 : ((Record.privWordTags Cat Ev K starts r).filter fun y =>
            decide (y.1 < off) && y.2.2.2.1 == x.2.2.2.1 && stripTokB Cat.transLabel slL y.2.2.1) =
          (Record.privWordTags Cat Ev K starts r).filter fun y =>
            decide (y.1 < off) && y.2.2.2.1 == x.2.2.2.1 &&
              stripAtB slL Cat.transLabel (Record.evalWith Cat Ev K starts r).2 y.1 :=
        List.filter_congr fun y hy => by rw [stripAtB_tok slL _ _ _ hP hy]
      have hf2 : ((Record.pubWordTags Cat K r).filter fun y => y.2.2.2.1 == x.2.2.2.1 && cupTokB y.2.2.1) =
          (Record.pubWordTags Cat K r).filter fun y =>
            y.2.2.2.1 == x.2.2.2.1 && cupAtB (Record.plusD Cat K r) y.1 :=
        List.filter_congr fun y hy => by rw [cupAtB_tok _ _ hQ hy]
      rw [hf1, hf2]
      cases (((Record.pubWordTags Cat K r).filter fun y =>
          y.2.2.2.1 == x.2.2.2.1 && cupAtB (Record.plusD Cat K r) y.1).map Prod.fst)[2 *
            ((Record.privWordTags Cat Ev K starts r).filter fun y =>
              decide (y.1 < off) && y.2.2.2.1 == x.2.2.2.1 &&
                stripAtB slL Cat.transLabel (Record.evalWith Cat Ev K starts r).2 y.1).length + 1]? with
      | none => rfl
      | some h =>
          simp only [Option.bind_some]
          have hw := congrArg (fun o => Option.bind o cupSiteT) (find_wordTags _ _ hQ h)
          simp only [Option.bind_map] at hw
          rw [show Record.pubWordTags Cat K r =
            wordTagsFrom ((Record.plusD Cat K r).tokens.zip (Record.pubTags Cat K r)) 0 0 from rfl]
          refine (hw.trans ?_)
          cases hg : (wordNodesFrom (Record.plusD Cat K r) 0 0)[h]? with
          | none => rfl
          | some e =>
              have he := List.mem_of_getElem? hg
              obtain ⟨o', k', J⟩ := e
              simp only [Option.bind_some, Function.comp_apply]
              rcases isWord_of_mem_wordNodes _ 0 0 _ he with ⟨l, s, t, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ <;>
                simp only at hJ <;> subst hJ <;> simp [cupSiteT, cupSite, nodeTok, CExpr.tokens]

end Site

/-! ## The programs -/

section Prog

variable {Z : Type} {eZ : BitEncoding Z} (trL : ℕ) (slLP : Program ℕ Bool NB BB)

/-- The test of a strip token, as a program. -/
def stripTokP {J : Type} {eJ : BitEncoding J} (t : Program J CToken eJ ctokenBits) : Program J Bool eJ BB :=
  let lab : Program J ℕ eJ NB := (projectFirst NB _).comp ((projectSecond NB _).comp t)
  andP (isNatProgram ((projectFirst NB _).comp t) 2) (andP (notP (isNatProgram lab trL)) (slLP.comp lab))

@[simp] theorem stripTokP_run {J : Type} {eJ : BitEncoding J} (t : Program J CToken eJ ctokenBits) (j : J) :
    (stripTokP trL slLP t).run j = stripTokB trL slLP.run (t.run j) := by
  simp only [stripTokP, andP_run, isNatProgram_run, notP_run, Program.comp_run, projectFirst_run, projectSecond_run,
    stripTokB]
  by_cases h : (t.run j).1 = 2 <;> by_cases h' : (t.run j).2.1 = trL <;> simp [h, h']

/-- The token of a word node with its tag. -/
abbrev wtTok {J : Type} {eJ : BitEncoding J} (x : Program J (ℕ × ℕ × CToken × CToken) eJ WTTB) :
    Program J CToken eJ ctokenBits :=
  (projectFirst ctokenBits ctokenBits).comp ((projectSecond NB _).comp ((projectSecond NB _).comp x))

/-- The node of the tag of a word node with its tag. -/
abbrev wtNode {J : Type} {eJ : BitEncoding J} (x : Program J (ℕ × ℕ × CToken × CToken) eJ WTTB) :
    Program J ℕ eJ NB :=
  (projectFirst NB _).comp ((projectSecond ctokenBits ctokenBits).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp x)))

/-- The entry `i` of a list of numbers, if any, as a program. -/
def getOptP {J : Type} {eJ : BitEncoding J} (i : Program J ℕ eJ NB) (l : Program J (List ℕ) eJ (listBitEncoding NB)) :
    Program J (Option ℕ) eJ (optionBitEncoding NB) :=
  ifProgram (ltP i (lengthProgram l)) ((optionSome NB).comp (getDP i l 0)) (constant _ _ none)

@[simp] theorem getOptP_run {J : Type} {eJ : BitEncoding J} (i : Program J ℕ eJ NB)
    (l : Program J (List ℕ) eJ (listBitEncoding NB)) (j : J) : (getOptP i l).run j = (l.run j)[i.run j]? := by
  simp only [getOptP, ifProgram_run, ltP_run, lengthProgram_run, Program.comp_run, optionSome_run, getDP_run, constant_run]
  split_ifs with h
  · rw [List.getElem?_eq_getElem (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h)]
  · rw [List.getElem?_eq_none (by simpa using h)]

variable (privWT pubWT : Program Z (List (ℕ × ℕ × CToken × CToken)) eZ (listBitEncoding WTTB))

/-- **The site of a strip in `D⁺`** (`stripSiteT`), its leaf and port, as a program. -/
def stripSiteP (offP : Program Z ℕ eZ NB) : Program Z (Option (ℕ × (ℕ × Bool))) eZ (optionBitEncoding (prodBitEncoding NB PB)) :=
  let x : Program ((ℕ × ℕ × CToken × CToken) × Z) _ _ WTTB := entProgram WTTB
  let k := wtNode x
  let yN : Program ((ℕ × ℕ × CToken × CToken) × ((ℕ × ℕ × CToken × CToken) × Z)) _ _ WTTB := entProgram WTTB
  let n := lengthProgram (filterWithProgram (inProgram privWT) (andP (andP (ltP ((projectFirst NB _).comp yN) (inProgram (inProgram offP)))
    (eqNatV (wtNode yN) (inProgram k))) (stripTokP trL slLP (wtTok yN))))
  let cups := mapWithProgram (filterWithProgram (inProgram pubWT) (andP (eqNatV (wtNode yN) (inProgram k)) (isNatProgram ((projectFirst NB _).comp
    (wtTok yN)) 4))) ((projectFirst NB _).comp (entProgram WTTB))
  let hh : Program (ℕ × ((ℕ × ℕ × CToken × CToken) × Z)) ℕ _ NB := entProgram NB
  let y3 : Program ((ℕ × ℕ × CToken × CToken) × (ℕ × ((ℕ × ℕ × CToken × CToken) × Z))) _ _ WTTB := entProgram WTTB
  let site := ifProgram (isNatProgram ((projectFirst NB _).comp (wtTok y3)) 4)
    ((optionSome (prodBitEncoding NB PB)).comp (((projectFirst NB _).comp ((projectSecond NB _).comp y3)).fanout
      ((projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (wtTok y3))))))
    (constant _ _ none)
  obindProgram (findP privWT (eqNatV ((projectFirst NB _).comp x) (inProgram offP)) dfltWT) dfltWT
    (obindProgram (getOptP (addP (addP n n) (natProgram 1)) cups) 0
      (obindProgram (findP (inProgram (inProgram pubWT)) (eqNatV ((projectFirst NB _).comp (entProgram WTTB)) (inProgram hh)) dfltWT) dfltWT site))

theorem stripSiteP_run (offP : Program Z ℕ eZ NB) (z : Z) :
    (stripSiteP trL slLP privWT pubWT offP).run z =
      stripSiteT trL slLP.run (privWT.run z) (pubWT.run z) (offP.run z) := by
  unfold stripSiteP stripSiteT
  simp only [obindProgram_run, findP_run, eqNatV_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run,
    inProgram_run, getOptP_run, addP_run, natProgram_run, lengthProgram_run, filterWithProgram_run, mapWithProgram_run, andP_run, ltP_run,
    stripTokP_run, isNatProgram_run, Option.bind_map]
  congr 1
  funext x
  have hc : ∀ t : CToken, cupTokB t = decide (t.1 = 4) := fun t => by
    unfold cupTokB; by_cases h : t.1 = 4 <;> simp [h]
  have hs : ∀ a b : Bool, ∀ t : CToken, (a && b && stripTokB trL slLP.run t) = (a && (b && stripTokB trL slLP.run t)) :=
    fun a b t => by cases a <;> cases b <;> rfl
  simp only [hc, hs, Function.comp_def, cupSiteT, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, entProgram_run, Program.fanout_run, optionSome_run, constant_run, two_mul]
  congr
  funext a
  show (List.find? (fun y => decide (y.1 = a)) (pubWT.run z)).bind (fun y =>
    if decide (y.2.2.1.1 = 4) = true then some (y.2.1, y.2.2.1.2.2.1) else none) = _
  congr 1
  funext y
  by_cases hy : y.2.2.1.1 = 4 <;> simp [hy]

end Prog

/-! ## The decorated letters of the cups and the labels of the strips -/

section Lab

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (slL : ℕ → Bool)

/-- **The decorated letter of a turn slot of a cup is a decorated letter of its node.** -/
theorem pubCupLetter_eq (r : Record) (q : ℕ × Bool) (j : ℕ) :
    Record.pubCupLetter Cat wl K r q j = decoLetterAt (Record.plusDecoProgram Cat wl K r) q.1
      (if q.2 then ((Record.plusDecoProgram Cat wl K r).word q.1).length - 1 - j else j) := rfl

/-- **The label of a letter of a strip from its site in `D⁺`.** -/
theorem privStripLab_site (varOf : ℕ → ℕ) (r : Record)
    (hP : (Record.evalWith Cat Ev K starts r).2.tokens.length ≤ (Record.privTags Cat Ev K starts r).length)
    (hQ : (Record.plusD Cat K r).tokens.length ≤ (Record.pubTags Cat K r).length) (off j : ℕ) :
    Record.privStripLab Cat Ev wl K starts slL varOf r off j =
      match stripSiteT Cat.transLabel slL (Record.privWordTags Cat Ev K starts r) (Record.pubWordTags Cat K r) off with
      | some (_, q) => (varOf (Record.pubCupLetter Cat wl K r q j).2.1.1, (Record.pubCupLetter Cat wl K r q j).2.1.2)
      | none => (0, 0) := by
  rw [stripSiteT_eq Cat Ev K starts slL r hP hQ]
  unfold Record.privStripLab
  cases Record.privStripSite Cat Ev K starts slL r off with
  | none => rfl
  | some e =>
      obtain ⟨a, o, J⟩ := e
      cases J <;> rfl

end Lab

section LabProg

variable {Z : Type} {eZ : BitEncoding Z} (PdP : Program Z DecoProgram eZ decoProgramBits)

/-- **The decorated letter of a turn slot of a cup** (`Record.pubCupLetter`), as a program on the decorated program,
the port and the slot. -/
def pubCupLetterP (qP : Program Z (ℕ × Bool) eZ PB) (jProgram : Program Z ℕ eZ NB) : Program Z DecoLetter eZ DLtB :=
  let q1 := (projectFirst NB BB).comp qP
  let len := getDP q1 (decoLensP PdP) 0
  decoLetterP PdP q1 (ifProgram ((projectSecond NB BB).comp qP) (subP (subP len (natProgram 1)) jProgram) jProgram)

theorem pubCupLetterP_run (qP : Program Z (ℕ × Bool) eZ PB) (jProgram : Program Z ℕ eZ NB) (z : Z) :
    (pubCupLetterP PdP qP jProgram).run z = decoLetterAt (PdP.run z) (qP.run z).1
      (if (qP.run z).2 then ((PdP.run z).word (qP.run z).1).length - 1 - jProgram.run z else jProgram.run z) := by
  simp only [pubCupLetterP, decoLetterP_run, Program.comp_run, projectFirst_run, ifProgram_run, projectSecond_run,
    subP_run, getDP_run, natProgram_run, decoLensP_getD]

variable (trL : ℕ) (slLP : Program ℕ Bool NB BB)
  (privWT pubWT : Program Z (List (ℕ × ℕ × CToken × CToken)) eZ (listBitEncoding WTTB))
  (vP : Program (ℕ × Z) ℕ (prodBitEncoding NB eZ) NB)

/-- **The label of a letter of a strip** (`Record.privStripLab`), as a program on the strip and the
letter. -/
def privStripLabP (offP jProgram : Program Z ℕ eZ NB) : Program Z (ℕ × ℕ) eZ LabB :=
  let qP : Program ((ℕ × (ℕ × Bool)) × Z) (ℕ × Bool) _ PB := (projectSecond NB PB).comp (entProgram _)
  let lt := pubCupLetterP (inProgram PdP) qP (inProgram jProgram)
  let v := (projectFirst NB NB).comp ((projectFirst (prodBitEncoding NB NB) _).comp ((projectSecond PB _).comp lt))
  let v2 := (projectSecond NB NB).comp ((projectFirst (prodBitEncoding NB NB) _).comp ((projectSecond PB _).comp lt))
  optCase (stripSiteP trL slLP privWT pubWT offP) (0, (0, false))
    ((vP.comp (v.fanout (projectSecond _ _))).fanout v2) (constant _ LabB (0, 0))

theorem privStripLabP_run {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word)
    (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ) (offP jProgram : Program Z ℕ eZ NB) (z : Z) (r : Record)
    (hPd : PdP.run z = Record.plusDecoProgram Cat wl K r) (hpriv : privWT.run z = Record.privWordTags Cat Ev K starts r)
    (hpub : pubWT.run z = Record.pubWordTags Cat K r) (hv : ∀ v, vP.run (v, z) = varOf v)
    (hP : (Record.evalWith Cat Ev K starts r).2.tokens.length ≤ (Record.privTags Cat Ev K starts r).length)
    (hQ : (Record.plusD Cat K r).tokens.length ≤ (Record.pubTags Cat K r).length) :
    (privStripLabP PdP Cat.transLabel slLP privWT pubWT vP offP jProgram).run z =
      Record.privStripLab Cat Ev wl K starts slLP.run varOf r (offP.run z) (jProgram.run z) := by
  rw [privStripLab_site Cat Ev wl K starts slLP.run varOf r hP hQ, privStripLabP, optCase_run,
    stripSiteP_run, hpriv, hpub]
  cases stripSiteT Cat.transLabel slLP.run (Record.privWordTags Cat Ev K starts r) (Record.pubWordTags Cat K r)
      (offP.run z) with
  | none => simp [constant_run]
  | some p =>
      obtain ⟨o, q⟩ := p
      simp only [Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, natProgram_run, hv,
        pubCupLetterP_run, inProgram_run, entProgram_run, hPd, pubCupLetter_eq]

end LabProg

end SymPlGH.Paper.Section14Record
