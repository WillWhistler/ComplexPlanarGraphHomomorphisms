module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoNodes
public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoBits
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics

/-!
# The data of the nodes as a program

Lemma 14.37.

The tables of the data of all nodes of a decorated word program (`nodeTabs`: the last letter of the node in both
orientations with the product of its decorations, the maps of the finitely many currents of `Gl` along the node and
along all but its last letter) are computed by one capped fold over the program (`nodeTabsProgram`), the step reading
the tables of the children (`readTabProgram`) and the current maps of the letters from a program for `tr`
(`letterTabProgram`). The tables are never longer than `Gl` and the letters are those of the letter nodes
(`mem_word_letter`), so every state of the fold is quadratic in its input (`nodeTabs_bound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter Word trW decoNodeBits decoProgramBits
  decoNodeCode)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- The encoding of a letter. -/
abbrev letterBits : BitEncoding Letter := prodBitEncoding natBitEncoding boolBitEncoding

/-- The encoding of an entrance label. -/
abbrev labelBits : BitEncoding (ℕ × ℕ) := prodBitEncoding natBitEncoding natBitEncoding

/-- The encoding of the data of a last letter: the letter, its label and the product of its decorations. -/
abbrev lastBits (R : RecordDatum L) : BitEncoding (Letter × (ℕ × ℕ) × R.Perms) :=
  prodBitEncoding letterBits (prodBitEncoding labelBits (permsBits (R := R)))

/-- The encoding of the tables of a node. -/
abbrev nodeTabBits (R : RecordDatum L) : BitEncoding (NodeTab R) :=
  prodBitEncoding (optionBitEncoding (lastBits R)) (prodBitEncoding (optionBitEncoding (lastBits R))
    (prodBitEncoding LNB (prodBitEncoding LNB (prodBitEncoding LNB LNB))))

/-- The encoding of the state of the pass: the values of the decorations and the tables of the nodes so far. -/
abbrev nodePassBits (R : RecordDatum L) : BitEncoding (List R.Perms × List (NodeTab R)) :=
  prodBitEncoding (listBitEncoding (permsBits (R := R))) (listBitEncoding (nodeTabBits R))

/-! ## The letters of the words of a program -/

section Letters

/-- Every letter of the word of a node is, up to its orientation and decorations, the letter of a letter node. -/
def LetterOf (P : DecoProgram) (t : DecoLetter) : Prop :=
  ∃ p : Letter × (ℕ × ℕ), DecoNode.letter p ∈ P ∧ t.1.1 = p.1.1 ∧ t.2.1 = p.2

/-- The letters of a read node are letters of the program. -/
theorem letterOf_read (P : DecoProgram) (w : ℕ → DecoWord) (hw : ∀ j, ∀ t ∈ w j, LetterOf P t) (n : DecoNode)
    (hn : ∀ p, n = .letter p → DecoNode.letter p ∈ P) : ∀ t ∈ n.read w, LetterOf P t := by
  intro t ht
  cases n with
  | empty => simp [DecoNode.read] at ht
  | letter p =>
      simp only [DecoNode.read, List.mem_singleton] at ht
      subst ht
      exact ⟨p, hn p rfl, rfl, rfl⟩
  | cat l r =>
      simp only [DecoNode.read, List.mem_append] at ht
      rcases ht with ht | ht
      · exact hw l t ht
      · exact hw r t ht
  | dual i =>
      simp only [DecoNode.read, List.mem_map, List.mem_reverse] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      obtain ⟨p, hp, h1, h2⟩ := hw i u hu
      exact ⟨p, hp, h1, h2⟩
  | deco h i =>
      simp only [DecoNode.read, List.mem_map] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      obtain ⟨p, hp, h1, h2⟩ := hw i u hu
      exact ⟨p, hp, h1, h2⟩

/-- The letters of the words of the nodes are letters of the program. -/
theorem letterOf_wordsFrom (P : DecoProgram) : ∀ (ps : DecoProgram) (acc : List DecoWord),
    (∀ n ∈ ps, ∀ p, n = .letter p → DecoNode.letter p ∈ P) → (∀ w ∈ acc, ∀ t ∈ w, LetterOf P t) →
      ∀ w ∈ DecoProgram.wordsFrom acc ps, ∀ t ∈ w, LetterOf P t
  | [], acc, _, hacc => hacc
  | n :: ps, acc, hps, hacc => by
      refine letterOf_wordsFrom P ps _ (fun m hm => hps m (List.mem_cons_of_mem n hm)) ?_
      intro w hw t ht
      rcases List.mem_append.mp hw with hw | hw
      · exact hacc w hw t ht
      · rw [List.mem_singleton.mp hw] at ht
        refine letterOf_read P _ (fun j u hu => ?_) n (hps n List.mem_cons_self) t ht
        rw [List.getD_eq_getElem?_getD] at hu
        cases hj : acc[j]? with
        | none => simp [hj] at hu
        | some v =>
            rw [hj, Option.getD_some] at hu
            exact hacc v (List.mem_of_getElem? hj) u hu

end Letters

/-! ## The step and the pass -/

section Program

variable (Gl : List ℕ) (tr : Letter → ℕ → ℕ)
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)

/-- The table of the identity map of the currents. -/
def idTab : List ℕ := tabOf Gl id

/-- The tables of the empty word. -/
def tab0 : NodeTab R := (none, none, idTab Gl, idTab Gl, idTab Gl, idTab Gl)

/-- The summary table of the empty word is the identity table. -/
theorem sumTab_nil (D : DecoReading R) : sumTab Gl (wordSum tr D []) = tab0 (R := R) Gl := rfl

/-- **The table of the current map of a letter**, `tabOf Gl (tr x)`. -/
def letterTabProgram : Program Letter (List ℕ) letterBits LNB :=
  (retainedWordRow ((firstIndexFramedList NB).comp (trProgram.fanout (constant _ LNB Gl)))).comp
    ((Program.identity letterBits).fanout (constant letterBits LNB Gl))

variable {tr trProgram} in
/-- The letter table program computes the table of the transport of a letter. -/
theorem letterTabProgram_run (htrP : ∀ x N, trProgram.run (x, N) = tr x N) (x : Letter) :
    (letterTabProgram Gl trProgram).run x = tabOf Gl (tr x) := by
  simp [letterTabProgram, tabOf, htrP]

/-- The product of a decoration value with the decorations of a last letter. -/
def decoLastProgram : Program ((Letter × (ℕ × ℕ) × R.Perms) × R.Perms) (Letter × (ℕ × ℕ) × R.Perms)
    (prodBitEncoding (lastBits R) permsBits) (lastBits R) :=
  let I := prodBitEncoding (lastBits R) (permsBits (R := R))
  let x : Program _ _ I (lastBits R) := projectFirst _ _
  let v : Program _ R.Perms I permsBits := projectSecond _ _
  let rest : Program _ ((ℕ × ℕ) × R.Perms) I (prodBitEncoding labelBits permsBits) := (projectSecond _ _).comp x
  let mul : Program (R.Perms × R.Perms) R.Perms (prodBitEncoding permsBits permsBits) permsBits :=
    ofFiniteDomain _ _ fun p => p.1 * p.2
  ((projectFirst letterBits _).comp x).fanout (((projectFirst labelBits permsBits).comp rest).fanout
    (mul.comp (v.fanout ((projectSecond labelBits permsBits).comp rest))))

/-- The last-letter program keeps the letter and its first index and multiplies its twist on the
    left by `v`. -/
@[simp] theorem decoLastProgram_run (x : Letter × (ℕ × ℕ) × R.Perms) (v : R.Perms) :
    (decoLastProgram (R := R)).run (x, v) = (x.1, x.2.1, v * x.2.2) := by
  simp [decoLastProgram]

/-- **One step of the pass of the tables**: the tables of the next node from the tables so far (`readTab`). -/
def readTabProgram : Program ((List R.Perms × List (NodeTab R)) × DecoNode) (NodeTab R)
    (prodBitEncoding (nodePassBits R) decoNodeBits) (nodeTabBits R) :=
  let NI := (List R.Perms × List (NodeTab R)) × DecoNode
  let I : BitEncoding NI := prodBitEncoding (nodePassBits R) decoNodeBits
  let T := nodeTabBits R
  let OL := optionBitEncoding (lastBits R)
  let st : Program _ _ I (nodePassBits R) := projectFirst _ _
  let vals : Program _ (List R.Perms) I (listBitEncoding permsBits) := (projectFirst _ _).comp st
  let acc : Program _ (List (NodeTab R)) I (listBitEncoding T) := (projectSecond _ _).comp st
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I _ := decoCodeProgram.comp (projectSecond (nodePassBits R) decoNodeBits)
  let c1 : Program _ (ℕ × ℕ × ℕ × Bool) I _ := (projectSecond NB _).comp code
  let c2 : Program _ (ℕ × ℕ × Bool) I _ := (projectSecond NB _).comp c1
  let c3 : Program _ (ℕ × Bool) I _ := (projectSecond NB _).comp c2
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a1 : Program _ ℕ I NB := (projectFirst NB _).comp c1
  let a2 : Program _ ℕ I NB := (projectFirst NB _).comp c2
  let a3 : Program _ ℕ I NB := (projectFirst NB _).comp c3
  let o : Program _ Bool I BB := (projectSecond NB BB).comp c3
  let G1 : Program _ (NodeTab R) I T := getDP a1 acc (tab0 Gl)
  let G2 : Program _ (NodeTab R) I T := getDP a2 acc (tab0 Gl)
  let r1 (t : Program NI (NodeTab R) I T) : Program NI _ I _ := (projectSecond OL _).comp t
  let r2 (t : Program NI (NodeTab R) I T) : Program NI _ I _ := (projectSecond OL _).comp (r1 t)
  let r3 (t : Program NI (NodeTab R) I T) : Program NI _ I _ := (projectSecond LNB _).comp (r2 t)
  let r4 (t : Program NI (NodeTab R) I T) : Program NI _ I _ := (projectSecond LNB _).comp (r3 t)
  let fF (t : Program NI (NodeTab R) I T) : Program NI _ I OL := (projectFirst OL _).comp t
  let fD (t : Program NI (NodeTab R) I T) : Program NI _ I OL := (projectFirst OL _).comp (r1 t)
  let f3 (t : Program NI (NodeTab R) I T) : Program NI (List ℕ) I LNB := (projectFirst LNB _).comp (r2 t)
  let f4 (t : Program NI (NodeTab R) I T) : Program NI (List ℕ) I LNB := (projectFirst LNB _).comp (r3 t)
  let f5 (t : Program NI (NodeTab R) I T) : Program NI (List ℕ) I LNB := (projectFirst LNB LNB).comp (r4 t)
  let f6 (t : Program NI (NodeTab R) I T) : Program NI (List ℕ) I LNB := (projectSecond LNB LNB).comp (r4 t)
  let mk (p1 p2 : Program NI _ I OL) (p3 p4 p5 p6 : Program NI (List ℕ) I LNB) : Program NI (NodeTab R) I T :=
    p1.fanout (p2.fanout (p3.fanout (p4.fanout (p5.fanout p6))))
  let tabC (tf tg : Program NI (List ℕ) I LNB) : Program NI (List ℕ) I LNB := (gatherFramedList NB 0).comp (tf.fanout tg)
  let idT : Program NI (List ℕ) I LNB := constant I LNB (idTab Gl)
  let x : Program NI Letter I letterBits := a1.fanout o
  let xd : Program NI Letter I letterBits := a1.fanout ((ofFiniteDomain BB BB not).comp o)
  let lab : Program NI (ℕ × ℕ) I labelBits := a2.fanout a3
  let one : Program NI R.Perms I permsBits := constant I permsBits 1
  let eLetter := mk ((optionSome (lastBits R)).comp (x.fanout (lab.fanout one)))
    ((optionSome (lastBits R)).comp (xd.fanout (lab.fanout one))) ((letterTabProgram Gl trProgram).comp x)
    ((letterTabProgram Gl trProgram).comp xd) idT idT
  let eCat := mk (orElseProgram (fF G2) (fF G1)) (orElseProgram (fD G1) (fD G2)) (tabC (f3 G1) (f3 G2)) (tabC (f4 G2) (f4 G1))
    (ifProgram ((optionIsSome _).comp (fF G2)) (tabC (f3 G1) (f5 G2)) (f5 G1))
    (ifProgram ((optionIsSome _).comp (fD G1)) (tabC (f4 G2) (f6 G1)) (f6 G2))
  let eDual := mk (fD G1) (fF G1) (f4 G1) (f3 G1) (f6 G1) (f5 G1)
  let v : Program NI R.Perms I permsBits := getDP a1 vals 1
  let eDeco := mk (optMapProgram (fF G2) v decoLastProgram default default) (optMapProgram (fD G2) v decoLastProgram default default)
    (f3 G2) (f4 G2) (f5 G2) (f6 G2)
  ifProgram (isNatProgram tag 1) eLetter (ifProgram (isNatProgram tag 2) eCat (ifProgram (isNatProgram tag 3) eDual
    (ifProgram (isNatProgram tag 4) eDeco (constant I T (tab0 Gl)))))

/-- A conditional on `o.isSome` is the conditional on `o = none` with the branches swapped. -/
theorem ite_isSome_eq {α β : Type} (o : Option α) (A B : β) :
    (if o.isSome = true then A else B) = (if o = none then B else A) := by
  cases o <;> rfl

variable {tr trProgram} in
/-- The step reads the tables of the children: it is `readTab` at the tables so far. -/
theorem readTabProgram_run (htrP : ∀ x N, trProgram.run (x, N) = tr x N) (D : DecoReading R) (vals : List R.Perms)
    (hD : ∀ a, D.decoVal a = vals.getD a 1) (acc : List (NodeTab R)) (n : DecoNode) :
    (readTabProgram Gl trProgram).run ((vals, acc), n) = readTab tr D Gl (fun j => acc.getD j (tab0 Gl)) n := by
  rcases n with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | j | ⟨h, j⟩
  · simp [readTabProgram, readTab, decoNodeCode, tab0, idTab]
  · simp [readTabProgram, readTab, decoNodeCode, letterTabProgram_run Gl htrP, idTab]
  · simp only [readTabProgram, readTab, decoNodeCode, ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run,
      decoCodeProgram_run, projectFirst_run, projectSecond_run, getDP_run, orElseProgram_run, optionIsSome_run]
    simp [tabComp, List.getD_eq_getElem?_getD, ite_isSome_eq]
  · simp [readTabProgram, readTab, decoNodeCode]
  · simp only [readTabProgram, readTab, decoNodeCode, ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run,
      decoCodeProgram_run, projectFirst_run, projectSecond_run, getDP_run, optMapProgram_run, decoLastProgram_run]
    simp [hD]

/-- One step of the pass: append the tables of the next node. -/
def nodeStepProgram : Program ((List R.Perms × List (NodeTab R)) × DecoNode) (List R.Perms × List (NodeTab R))
    (prodBitEncoding (nodePassBits R) decoNodeBits) (nodePassBits R) :=
  let st := projectFirst (nodePassBits R) decoNodeBits
  ((projectFirst _ _).comp st).fanout ((appendFramedList (nodeTabBits R)).comp
    (((projectSecond _ _).comp st).fanout ((singletonFramedList _).comp (readTabProgram Gl trProgram))))

variable {tr trProgram} in
/-- The node step program computes one node. -/
theorem nodeStepProgram_run (htrP : ∀ x N, trProgram.run (x, N) = tr x N) (D : DecoReading R) (vals : List R.Perms)
    (hD : ∀ a, D.decoVal a = vals.getD a 1) (acc : List (NodeTab R)) (n : DecoNode) :
    (nodeStepProgram Gl trProgram).run ((vals, acc), n) = (vals, sumStep (readTab tr D Gl) (tab0 Gl) acc n) := by
  simp only [nodeStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    appendFramedList_run, singletonFramedList_run, readTabProgram_run Gl htrP D vals hD]
  rfl

end Program

/-! ## The size of the pass -/

section Bound

/-- The size bound of a table of currents. -/
def tabSize (Gl : List ℕ) : ℕ := 2 * (Gl.length * (natBitEncoding.size Gl.length + 1) + 1)

/-- The encoding size of a table is at most `tabSize Gl`. -/
theorem tabOf_size (Gl : List ℕ) (f : ℕ → ℕ) : LNB.size (tabOf Gl f) ≤ tabSize Gl := by
  unfold tabOf tabSize
  refine (listBitEncoding_size_le _ _ (natBitEncoding.size Gl.length) ?_).trans (by simp)
  intro v hv
  obtain ⟨N, _, rfl⟩ := List.mem_map.mp hv
  exact natBitEncoding_size_mono List.idxOf_le_length

/-- The uniform size bound of the members of the slot permutations. -/
def permsSize (R : RecordDatum L) : ℕ := ∑ b : R.Perms, (permsBits (R := R)).size b

/-- The encoding size of a permutation is at most `permsSize R`. -/
theorem permsBits_size_le (p : R.Perms) : (permsBits (R := R)).size p ≤ permsSize R :=
  finiteTypeBitEncoding_size_le_uniform _ p

/-- A bound on the encoding size of a last-letter entry. -/
theorem lastBits_size_le {m : ℕ} (x : Letter × (ℕ × ℕ) × R.Perms) (h1 : natBitEncoding.size x.1.1 ≤ m)
    (h2 : natBitEncoding.size x.2.1.1 ≤ m) (h3 : natBitEncoding.size x.2.1.2 ≤ m) :
    (lastBits R).size x ≤ 10 * m + 8 + permsSize R := by
  obtain ⟨⟨n, o⟩, ⟨y, z⟩, p⟩ := x
  have hp := permsBits_size_le (R := R) p
  simp only [lastBits, letterBits, labelBits, prodBitEncoding_size, boolBitEncoding_size] at h1 h2 h3 ⊢
  omega

/-- The size bound of the tables of a node whose letters have names and labels of at most `m` bits. -/
def nodeTabSize (Gl : List ℕ) (R : RecordDatum L) (m : ℕ) : ℕ := 40 * m + 42 + 4 * permsSize R + 7 * tabSize Gl

/-- A bound on the encoding size of the summary table. -/
theorem sumTab_size (Gl : List ℕ) (tr : Letter → ℕ → ℕ) (D : DecoReading R) {m : ℕ} (w : DecoWord)
    (hw : ∀ t ∈ w, natBitEncoding.size t.1.1 ≤ m ∧ natBitEncoding.size t.2.1.1 ≤ m ∧
      natBitEncoding.size t.2.1.2 ≤ m) :
    (nodeTabBits R).size (sumTab Gl (wordSum tr D w)) ≤ nodeTabSize Gl R m := by
  have hF : (optionBitEncoding (lastBits R)).size (w.getLast?.map (letterInfo D)) ≤ 10 * m + 9 + permsSize R := by
    cases hl : w.getLast? with
    | none => simp; omega
    | some t =>
        obtain ⟨a, b, c⟩ := hw t (List.mem_of_getLast? hl)
        simp only [Option.map_some, optionBitEncoding_size_some]
        have := lastBits_size_le (R := R) (letterInfo D t) a b c
        omega
  have hD : (optionBitEncoding (lastBits R)).size (w.head?.map fun t => letterInfo D (DecoLetter.dual t)) ≤
      10 * m + 9 + permsSize R := by
    cases hl : w.head? with
    | none => simp; omega
    | some t =>
        obtain ⟨a, b, c⟩ := hw t (List.mem_of_head? hl)
        simp only [Option.map_some, optionBitEncoding_size_some]
        have := lastBits_size_le (R := R) (letterInfo D (DecoLetter.dual t)) a b c
        omega
  have t3 := tabOf_size Gl fun N => trW tr (w.map Prod.fst) N
  have t4 := tabOf_size Gl fun N => trW tr ((w.reverse.map DecoLetter.dual).map Prod.fst) N
  have t5 := tabOf_size Gl fun N => trW tr (w.map Prod.fst).dropLast N
  have t6 := tabOf_size Gl fun N => trW tr ((w.reverse.map DecoLetter.dual).map Prod.fst).dropLast N
  simp only [sumTab, wordSum, nodeTabBits, prodBitEncoding_size, nodeTabSize] at hF hD t3 t4 t5 t6 ⊢
  omega

/-- A bound on the size of a letter of the program. -/
theorem natSize_le_of_letterOf (P : DecoProgram) {t : DecoLetter} (h : LetterOf P t) :
    natBitEncoding.size t.1.1 ≤ decoProgramBits.size P ∧ natBitEncoding.size t.2.1.1 ≤ decoProgramBits.size P ∧
      natBitEncoding.size t.2.1.2 ≤ decoProgramBits.size P := by
  obtain ⟨⟨⟨x, o⟩, ⟨y, z⟩⟩, hp, h1, h2⟩ := h
  have hn := elementSize_le_listBitEncodingSize decoNodeBits hp
  have hc : decoNodeBits.size (DecoNode.letter ((x, o), (y, z))) =
      SymPlGH.Record.Direct.decoCodeBits.size (decoNodeCode (DecoNode.letter ((x, o), (y, z)))) := rfl
  simp only [decoNodeCode, SymPlGH.Record.Direct.decoCodeBits, prodBitEncoding_size, boolBitEncoding_size] at hc
  rw [h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [decoProgramBits] <;> omega

end Bound

/-! ## The pass as a program -/

section Pass

variable (Gl : List ℕ) (tr : Letter → ℕ → ℕ)
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)

/-- The constant of the cap of the pass of the tables. -/
def nodeCapConst (Gl : List ℕ) (R : RecordDatum L) : ℕ := 2 * nodeTabSize Gl R 0 + 100

/-- **The tables of the data of all nodes**, by one capped pass over the program. -/
def nodeTabsProgram : Program (List R.Perms × DecoProgram) (List (NodeTab R))
    (prodBitEncoding (listBitEncoding permsBits) decoProgramBits) (listBitEncoding (nodeTabBits R)) :=
  let I := prodBitEncoding (listBitEncoding (permsBits (R := R))) decoProgramBits
  (projectSecond _ _).comp ((boundedFold (nodePassBits R) decoNodeBits (nodeStepProgram Gl trProgram) ([], [])
    (nodeCapConst Gl R) 2).comp ((((projectFirst _ _).fanout (constant I (listBitEncoding (nodeTabBits R)) [])).fanout
      (projectSecond _ _))))

variable {Gl tr trProgram}

/-- Folding the node step program computes the node data. -/
theorem nodeStep_foldl (htrP : ∀ x N, trProgram.run (x, N) = tr x N) (D : DecoReading R) (vals : List R.Perms)
    (hD : ∀ a, D.decoVal a = vals.getD a 1) :
    ∀ (ps : DecoProgram) (acc : List (NodeTab R)),
      ps.foldl (fun s x => (nodeStepProgram Gl trProgram).run (s, x)) (vals, acc) =
        (vals, ps.foldl (sumStep (readTab tr D Gl) (tab0 Gl)) acc)
  | [], _ => rfl
  | n :: ps, acc => by
      rw [List.foldl_cons, List.foldl_cons, nodeStepProgram_run Gl htrP D vals hD]
      exact nodeStep_foldl htrP D vals hD ps _

/-- **The states of the pass fit its cap.** -/
theorem nodeTabs_bound (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (htrP : ∀ x N, trProgram.run (x, N) = tr x N)
    (D : DecoReading R) (vals : List R.Perms) (hD : ∀ a, D.decoVal a = vals.getD a 1) (P : DecoProgram)
    (consumed remaining : List DecoNode) (hsplit : P = consumed ++ remaining) :
    (nodePassBits R).size (stateAfter (nodeStepProgram Gl trProgram).run (vals, []) consumed) ≤
      nodeCapConst Gl R * ((prodBitEncoding (nodePassBits R) (listBitEncoding decoNodeBits)).size
        ((vals, []), P) + 1) ^ 2 := by
  have hst : stateAfter (nodeStepProgram Gl trProgram).run (vals, []) consumed =
      (vals, (DecoProgram.wordsFrom [] consumed).map fun w => sumTab Gl (wordSum tr D w)) := by
    change consumed.foldl (fun s x => (nodeStepProgram Gl trProgram).run (s, x)) (vals, []) = _
    rw [nodeStep_foldl htrP D vals hD]
    have := sum_foldl (fun w => sumTab Gl (wordSum tr D w)) (readTab tr D Gl) (readTab_read tr D hG) consumed []
    simpa [sumTab_nil] using this
  rw [hst]
  set m := decoProgramBits.size P
  have hletters : ∀ w ∈ DecoProgram.wordsFrom [] consumed, ∀ t ∈ w, natBitEncoding.size t.1.1 ≤ m ∧
      natBitEncoding.size t.2.1.1 ≤ m ∧ natBitEncoding.size t.2.1.2 ≤ m := by
    intro w hw t ht
    have hc := letterOf_wordsFrom consumed consumed [] (fun n hn p hp => hp ▸ hn) (by simp) w hw t ht
    obtain ⟨p, hp, h1, h2⟩ := hc
    exact natSize_le_of_letterOf P ⟨p, by rw [hsplit]; exact List.mem_append_left _ hp, h1, h2⟩
  have htabs : (listBitEncoding (nodeTabBits R)).size
      ((DecoProgram.wordsFrom [] consumed).map fun w => sumTab Gl (wordSum tr D w)) ≤
        2 * (consumed.length * (nodeTabSize Gl R m + 1) + 1) := by
    refine (listBitEncoding_size_le _ _ (nodeTabSize Gl R m) ?_).trans ?_
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact sumTab_size Gl tr D w (hletters w hw)
    · rw [List.length_map, DecoProgram.length_wordsFrom]
  have hlen : consumed.length ≤ m := by
    have : consumed.length ≤ P.length := by rw [hsplit]; simp
    exact this.trans (length_le_listBitEncodingSize decoNodeBits P)
  set n := (prodBitEncoding (nodePassBits R) (listBitEncoding decoNodeBits)).size ((vals, []), P)
  have hn1 : (listBitEncoding (permsBits (R := R))).size vals ≤ n := by
    simp only [n, nodePassBits, prodBitEncoding_size]; omega
  have hn2 : m ≤ n := by
    simp only [n, m, decoProgramBits, prodBitEncoding_size]; omega
  have hsize : (nodePassBits R).size (vals, (DecoProgram.wordsFrom [] consumed).map fun w =>
      sumTab Gl (wordSum tr D w)) ≤ 2 * n + 1 + 2 * (n * (nodeTabSize Gl R n + 1) + 1) := by
    simp only [nodePassBits, prodBitEncoding_size]
    have k1 : consumed.length * (nodeTabSize Gl R m + 1) ≤ n * (nodeTabSize Gl R n + 1) := by
      apply Nat.mul_le_mul (hlen.trans hn2)
      simp only [nodeTabSize]; omega
    omega
  refine hsize.trans ?_
  simp only [nodeCapConst, nodeTabSize]
  generalize 4 * permsSize R + 7 * tabSize Gl = K
  nlinarith [Nat.zero_le (K * n * n), Nat.zero_le (K * n), Nat.zero_le (n * n)]

/-- **The pass gives the tables of the data of every node** (Lemma 14.37): one capped fold over the program, with
the currents of `Gl` closed under the transports. -/
theorem nodeTabsProgram_run (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (htrP : ∀ x N, trProgram.run (x, N) = tr x N)
    (D : DecoReading R) (vals : List R.Perms) (hD : ∀ a, D.decoVal a = vals.getD a 1) (P : DecoProgram) :
    (nodeTabsProgram Gl trProgram).run (vals, P) = nodeTabs tr D Gl P := by
  have e1 : (nodeTabsProgram Gl trProgram).run (vals, P) =
      ((boundedFold (nodePassBits R) decoNodeBits (nodeStepProgram Gl trProgram) ([], []) (nodeCapConst Gl R) 2).run
        ((vals, []), P)).2 := rfl
  rw [e1, boundedFold_run _ _ _ _ _ _ _ _ (fun consumed remaining h =>
    nodeTabs_bound hG htrP D vals hD P consumed remaining h), nodeStep_foldl htrP D vals hD]
  unfold nodeTabs sumOf
  rw [sumTab_nil]

end Pass


end SymPlGH.Evaluation.Odd.Record.EvenProg
