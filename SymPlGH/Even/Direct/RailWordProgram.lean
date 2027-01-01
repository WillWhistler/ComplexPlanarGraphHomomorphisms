module

public import SymPlGH.Even.Direct.IdWordPrograms
public import SymPlGH.Even.Direct.Compile.CompileWordCaps

/-!
# The letters off the rails of a word program, as programs

See Lemma 14.34. Every word node stores its length and its number of retained letters, added at
concatenations and kept under duality, and prefix counts and selection by retained index descend one path. A word
program is a decorated program with the off-rail bit of every letter as its label (`railDeco`): its words carry the
letters of the word program, each labelled by its own off-rail bit when the rails are closed under the dual
(`word_railDeco`). One pass gives the number of labelled letters of every node (`countsOf`, `countsProgram`), and the
number off the rails in a prefix of a word is read at the root of the prefix cut off the word (`prefOff`,
`prefOffProgram`, `prefOff_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable (rail : Letter → Bool)

/-- The off-rail bit of a letter. -/
def offBit (c : Letter) : ℕ := if rail c then 0 else 1

/-- **A node of a word program as a decorated node**, the off-rail bit of a letter as its label. -/
def railNode : WordNode ℕ ℕ → DecoNode
  | .empty => .empty
  | .letter a o => .letter ((a, o), (offBit rail (a, o), 0))
  | .cat x y => .cat x y
  | .dual x => .dual x

/-- **A word program as a decorated program** with the off-rail bits as labels. -/
def railDeco (ws : WordProgram) : DecoProgram := ws.map (railNode rail)

/-- A decorated word reads a word, every letter labelled by its off-rail bit. -/
def RailRel (dw : DecoWord) (w : Word) : Prop := dw.map Prod.fst = w ∧ ∀ t ∈ dw, t.2.1.1 = offBit rail t.1

variable {rail}

/-- The empty words are rail related. -/
theorem railRel_nil : RailRel rail [] [] := ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩

/-- Rail relation is preserved by concatenation. -/
theorem RailRel.append {dw dw' : DecoWord} {w w' : Word} (h : RailRel rail dw w) (h' : RailRel rail dw' w') :
    RailRel rail (dw ++ dw') (w ++ w') :=
  ⟨by rw [List.map_append, h.1, h'.1], fun t ht => by
    rcases List.mem_append.mp ht with ht | ht
    · exact h.2 t ht
    · exact h'.2 t ht⟩

/-- Rail relation is preserved by dualizing, when duals have the same rail. -/
theorem RailRel.dual (hrail : ∀ a, rail (dualLetter a) = rail a) {dw : DecoWord} {w : Word} (h : RailRel rail dw w) :
    RailRel rail (dw.reverse.map DecoLetter.dual) (WordNode.dualWord w) := by
  refine ⟨?_, fun t ht => ?_⟩
  · rw [← h.1]
    simp [WordNode.dualWord, List.map_reverse, DecoLetter.dual]
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have h1 := h.2 s (List.mem_reverse.mp hs)
    have h2 := hrail s.1
    simp only [dualLetter] at h2
    simp only [DecoLetter.dual, offBit] at h1 ⊢
    rw [h1]
    simp only [h2]

/-- Rail relation is preserved by taking prefixes. -/
theorem RailRel.take {dw : DecoWord} {w : Word} (h : RailRel rail dw w) (j : ℕ) :
    RailRel rail (dw.take j) (w.take j) :=
  ⟨by rw [List.map_take, h.1], fun t ht => h.2 t (List.mem_of_mem_take ht)⟩

/-- Reading a rail-labelled node on related words gives related words. -/
theorem railRel_read (hrail : ∀ a, rail (dualLetter a) = rail a) (n : WordNode ℕ ℕ) {gD : ℕ → DecoWord}
    {g : ℕ → Word} (hg : ∀ i, RailRel rail (gD i) (g i)) : RailRel rail ((railNode rail n).read gD) (n.read g) := by
  cases n with
  | empty => exact railRel_nil
  | letter a o =>
      refine ⟨rfl, fun t ht => ?_⟩
      rw [List.mem_singleton.mp ht]
  | cat x y => exact (hg x).append (hg y)
  | dual x => exact (hg x).dual hrail

/-- Related lists of words give related entries with default. -/
theorem railRel_getD {accD : List DecoWord} {acc : List Word} (h : List.Forall₂ (RailRel rail) accD acc) (i : ℕ) :
    RailRel rail (accD.getD i []) (acc.getD i []) := by
  induction h generalizing i with
  | nil => exact railRel_nil
  | cons hab _ ih =>
      cases i with
      | zero => exact hab
      | succ i => exact ih i

/-- Reading words of related programs gives related words. -/
theorem readsFrom_railRel (hrail : ∀ a, rail (dualLetter a) = rail a) : ∀ (ws : WordProgram) (accD : List DecoWord)
    (acc : List Word), List.Forall₂ (RailRel rail) accD acc →
      List.Forall₂ (RailRel rail) (DecoProgram.wordsFrom accD (ws.map (railNode rail))) (WordProgram.readsFrom acc ws)
  | [], _, _, h => h
  | n :: ws, accD, acc, h => by
      rw [List.map_cons, DecoProgram.wordsFrom, WordProgram.readsFrom]
      refine readsFrom_railRel hrail ws _ _ ?_
      exact List.rel_append h (List.Forall₂.cons (railRel_read hrail n (fun i => railRel_getD h i)) List.Forall₂.nil)

/-- **The words of the decorated program carry the letters of the word program**, each labelled by its off-rail bit. -/
theorem word_railDeco (hrail : ∀ a, rail (dualLetter a) = rail a) (ws : WordProgram) (i : ℕ) :
    RailRel rail (DecoProgram.word (railDeco rail ws) i) (ws.word i) :=
  railRel_getD (readsFrom_railRel hrail ws [] [] List.Forall₂.nil) i

/-! ## Counts -/

/-- The number of letters labelled `1` of a decorated word. -/
def offCount (dw : DecoWord) : ℕ := dw.countP fun t => t.2.1.1 = 1

/-- The off count of a related word is its count of off-rail letters. -/
theorem offCount_of_rel {dw : DecoWord} {w : Word} (h : RailRel rail dw w) :
    offCount dw = w.countP fun c => !rail c := by
  rw [← h.1, List.countP_map]
  unfold offCount
  refine List.countP_congr fun t ht => ?_
  simp only [Function.comp_apply, h.2 t ht, offBit]
  cases rail t.1 <;> simp

/-- The count of a node from the counts of its references. -/
def cntRead (g : ℕ → ℕ) : DecoNode → ℕ
  | .empty => 0
  | .letter p => if p.2.1 = 1 then 1 else 0
  | .cat a b => g a + g b
  | .dual j => g j
  | .deco _ j => g j

/-- Reading a node on off counts gives the off count of the read word. -/
theorem cntRead_read (w : ℕ → DecoWord) (n : DecoNode) : cntRead (fun j => offCount (w j)) n = offCount (n.read w) := by
  cases n with
  | empty => rfl
  | letter p =>
      simp only [cntRead, DecoNode.read, offCount, List.countP_singleton]
      by_cases h : p.2.1 = 1 <;> simp [h]
  | cat a b => simp only [cntRead, DecoNode.read, offCount, List.countP_append]
  | dual j =>
      simp only [cntRead, DecoNode.read, offCount, List.countP_map, List.countP_reverse]
      rfl
  | deco h j =>
      simp only [cntRead, DecoNode.read, offCount, List.countP_map]
      rfl

/-- One step of the pass of counts. -/
def cntStep (acc : List ℕ) (n : DecoNode) : List ℕ := acc ++ [cntRead (fun j => acc.getD j 0) n]

/-- **The pass of counts**: the number of letters labelled `1` of every node. -/
def countsOf (ps : DecoProgram) : List ℕ := ps.foldl cntStep []

/-- The off count at an index is the off count of the word there. -/
theorem getD_map_offCount (L : List DecoWord) (i : ℕ) : (L.map offCount).getD i 0 = offCount (L.getD i []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[i]? <;> rfl

/-- Folding the count step computes the off counts of the words of the program. -/
theorem counts_foldl : ∀ (ps : DecoProgram) (acc : List DecoWord),
    ps.foldl cntStep (acc.map offCount) = (DecoProgram.wordsFrom acc ps).map offCount
  | [], _ => rfl
  | n :: ps, acc => by
    rw [List.foldl_cons, DecoProgram.wordsFrom, ← counts_foldl ps]
    congr 1
    simp only [cntStep, List.map_append, List.map_cons, List.map_nil]
    congr 2
    rw [← cntRead_read]
    congr 1
    funext j
    exact getD_map_offCount acc j

/-- **The pass of counts reads the count of every node.** -/
theorem countsOf_getD (ps : DecoProgram) (i : ℕ) : (countsOf ps).getD i 0 = offCount (ps.word i) := by
  have h := counts_foldl ps []
  simp only [List.map_nil] at h
  unfold countsOf DecoProgram.word
  rw [h, getD_map_offCount]

/-- **The number of letters off the rails among the first `j` letters of a node**, at the node of a cut. -/
def prefOff (ps : DecoProgram) (w j : ℕ) : ℕ :=
  (countsOf (DecoProgram.piece ps w j true).1).getD (DecoProgram.piece ps w j true).2 0

/-- The prefix offset is the off count of the prefix of the word. -/
theorem prefOff_eq_take (ps : DecoProgram) (w j : ℕ) : prefOff ps w j = offCount ((ps.word w).take j) := by
  unfold prefOff
  rw [countsOf_getD, (DecoProgram.piece_spec ps w j true).2]
  rfl

/-- **The number of letters off the rails among the first `j` letters of a word of a word program.** -/
theorem prefOff_eq (hrail : ∀ a, rail (dualLetter a) = rail a) (ws : WordProgram) (w j : ℕ) :
    prefOff (railDeco rail ws) w j = ((ws.word w).take j).countP fun c => !rail c := by
  rw [prefOff_eq_take]
  exact offCount_of_rel ((word_railDeco hrail ws w).take j)

/-- **The number of letters off the rails of a word of a word program.** -/
theorem countsOf_railDeco (hrail : ∀ a, rail (dualLetter a) = rail a) (ws : WordProgram) (w : ℕ) :
    (countsOf (railDeco rail ws)).getD w 0 = (ws.word w).countP fun c => !rail c := by
  rw [countsOf_getD]
  exact offCount_of_rel (word_railDeco hrail ws w)

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct

/-! ## The programs -/

/-- **One step of the pass of counts**, input `(counts, node)`. -/
def cntStepProgram : Program (List ℕ × DecoNode) (List ℕ) (prodBitEncoding LNB decoNodeBits) LNB :=
  let I := prodBitEncoding LNB decoNodeBits
  let acc : Program _ (List ℕ) I LNB := projectFirst _ _
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB := decoCodeProgram.comp (projectSecond _ _)
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a1 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let a2 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let g (j : Program _ ℕ I NB) : Program _ ℕ I NB := (selectFramedListGetD NB 0).comp (j.fanout acc)
  let isTag (t : ℕ) : Program _ Bool I BB := eqP tag (constant I NB t)
  let v : Program _ ℕ I NB :=
    ifProgram (isTag 1) (ifProgram (eqP a2 (constant I NB 1)) (constant I NB 1) (constant I NB 0))
      (ifProgram (isTag 2) (add.comp ((g a1).fanout (g a2))) (ifProgram (isTag 3) (g a1) (ifProgram (isTag 4) (g a2) (constant I NB 0))))
  (appendFramedList NB).comp (acc.fanout ((singletonFramedList NB).comp v))

/-- Running the program `cntStepProgram` on `(acc, x)` returns `cntStep acc x`. -/
theorem cntStepProgram_run (acc : List ℕ) (x : DecoNode) : cntStepProgram.run (acc, x) = cntStep acc x := by
  simp only [cntStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    appendFramedList_run, singletonFramedList_run, ifProgram_run, eqP, equal_run, constant_run, selectFramedListGetD_run,
    decoCodeProgram_run, add_run]
  unfold cntStep
  rcases x with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | j | ⟨h, j⟩ <;>
    simp [decoNodeCode, cntRead, List.getD_eq_getElem?_getD]
  by_cases hy : y = 1 <;> simp [hy]

/-- **One step of the pass of counts**, its run the step. -/
def cntClient : Program (List ℕ × DecoNode) (List ℕ) (prodBitEncoding LNB decoNodeBits) LNB :=
  cntStepProgram.transport (fun x => cntStep x.1 x.2) fun x => cntStepProgram_run x.1 x.2

/-- One count step at most doubles the bound on the counts. -/
theorem cntStep_bound {B : ℕ} (hB : 1 ≤ B) {acc : List ℕ} (h : ∀ v ∈ acc, v < B) (x : DecoNode) :
    ∀ v ∈ cntStep acc x, v < 2 * B := by
  have hg : ∀ j, acc.getD j 0 < B := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases hj : acc[j]? with
    | none => simp; omega
    | some v => exact h v (List.mem_of_getElem? hj)
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · have := h v hv; omega
  · rw [List.mem_singleton.mp hv]
    rcases x with _ | p | ⟨l, r⟩ | j | ⟨g, j⟩ <;> simp only [cntRead]
    · omega
    · split_ifs <;> omega
    · have := hg l; have := hg r; omega
    · have := hg j; omega
    · have := hg j; omega

/-- Folding the count step over `n` nodes multiplies the bound by `2 ^ n`. -/
theorem cntFold_bound : ∀ (xs : List DecoNode) (acc : List ℕ) (m : ℕ), (∀ v ∈ acc, v < 2 ^ m) →
    (∀ v ∈ xs.foldl cntStep acc, v < 2 ^ (m + xs.length)) ∧ (xs.foldl cntStep acc).length = acc.length + xs.length
  | [], acc, m, h => ⟨by simpa using h, by simp⟩
  | x :: xs, acc, m, h => by
    have h' := cntStep_bound (B := 2 ^ m) (Nat.one_le_two_pow) h x
    have h'' : ∀ v ∈ cntStep acc x, v < 2 ^ (m + 1) := by
      intro v hv; rw [pow_succ]; have := h' v hv; omega
    obtain ⟨g1, g2⟩ := cntFold_bound xs (cntStep acc x) (m + 1) h''
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [List.foldl_cons] at hv
      have := g1 v hv
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    · rw [List.foldl_cons, g2]
      simp [cntStep]
      omega

/-- The intermediate states of the count fold are bounded by a monomial in the input size. -/
theorem counts_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound LNB decoNodeBits (fun x => cntStep x.1 x.2)
      (monomialMajorant lensConstant 2) := by
  intro acc entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding LNB decoNodeBits).size (acc, entries) =
      2 * LNB.size acc + 1 + (listBitEncoding decoNodeBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding LNB decoNodeBits).size (acc, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => cntStep x.1 x.2) acc consumed = consumed.foldl cntStep acc := rfl
  rw [run]
  have hacc : ∀ v ∈ acc, v < 2 ^ n := by
    intro v hv
    have : natBitEncoding.size v ≤ LNB.size acc := elementSize_le_listBitEncodingSize NB hv
    exact lt_two_pow_of_size (by omega)
  obtain ⟨g1, g2⟩ := cntFold_bound consumed acc n hacc
  have hl : acc.length + consumed.length ≤ n := by
    have : acc.length ≤ LNB.size acc := length_le_listBitEncodingSize NB acc
    have : entries.length ≤ (listBitEncoding decoNodeBits).size entries := length_le_listBitEncodingSize _ entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hsz : LNB.size (consumed.foldl cntStep acc) ≤ 2 * ((consumed.foldl cntStep acc).length * (2 * n + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun v hv => size_le_of_lt_two_pow ((g1 v hv).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [g2] at hsz
  have k1 : (acc.length + consumed.length) * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul hl (le_refl _)
  have k2 : 2 * (n * (2 * n + 1) + 1) ≤ 20 * (n + 1) ^ 2 := by nlinarith
  calc LNB.size (consumed.foldl cntStep acc) ≤ 20 * (n + 1) ^ 2 := by omega
    _ = (monomialMajorant lensConstant 2).eval n := by rw [monomialMajorant_eval, lensConstant]

/-- **The pass of counts as a program.** -/
def countsProgram : Program DecoProgram (List ℕ) decoProgramBits LNB :=
  (threadedListFold LNB decoNodeBits cntClient lensConstant 2 counts_prefixBound).comp
    ((constant _ LNB []).fanout (Program.identity _))

/-- Running the program `countsProgram` on `ps` returns `countsOf ps`. -/
theorem countsProgram_run (ps : DecoProgram) : countsProgram.run ps = countsOf ps := by
  simp only [countsProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rfl

/-- **A node of a word program as a decorated node**, the off-rail bit read by `railP`. -/
def railNodeProgram (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) :
    Program (WordNode ℕ ℕ) DecoNode wordNodeBits decoNodeBits :=
  let I := wordNodeBits
  let code : Program _ (ℕ × ℕ × ℕ) I CodeB := wordNodeCodeProgram
  let t : Program _ ℕ I NB := (projectFirst NB _).comp code
  let x : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp code)
  let y : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  let ob (o : Bool) : Program _ ℕ I NB :=
    ifProgram (railP.comp (x.fanout (constant I BB o))) (constant I NB 0) (constant I NB 1)
  let five (a : Program _ ℕ I NB) (b c d : Program _ ℕ I NB) (e : Program _ Bool I BB) :
      Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB := a.fanout (b.fanout (c.fanout (d.fanout e)))
  let z : Program _ ℕ I NB := constant I NB 0
  let codeD : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB :=
    ifProgram (eqP t (constant I NB 1)) (five (constant I NB 1) x (ob false) z (constant I BB false))
      (ifProgram (eqP t (constant I NB 2)) (five (constant I NB 1) x (ob true) z (constant I BB true))
        (ifProgram (eqP t (constant I NB 3)) (five (constant I NB 2) x y z (constant I BB false))
          (ifProgram (eqP t (constant I NB 4)) (five (constant I NB 3) x z z (constant I BB false))
            (five z z z z (constant I BB false)))))
  Structured.Program.ofEncodedWord decoNodeBits ((encodeAsBits dCB).comp codeD) (railNode railP.run) fun n => by
    simp only [Program.comp_run, encodeAsBits_run]
    change dCB.encode (codeD.run n) = dCB.encode (decoNodeCode (railNode railP.run n))
    congr 1
    simp only [codeD, five, ob, ifProgram_run, eqP, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, constant_run, equal_run, wordNodeCodeProgram_run, code, t, x, y, z]
    rcases n with _ | ⟨a, _ | _⟩ | ⟨u, v⟩ | u <;> simp [wordNodeCode, railNode, decoNodeCode, offBit] <;> congr

/-- **A word program as a decorated program** with the off-rail bits read by `railP`. -/
def railDecoProgram (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) :
    Program WordProgram DecoProgram WPB decoProgramBits :=
  mapFramedList (railNodeProgram railP)

/-- Running the program `railDecoProgram railP` on `ws` returns `railDeco railP.run ws`. -/
theorem railDecoProgram_run (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (ws : WordProgram) :
    (railDecoProgram railP).run ws = railDeco railP.run ws := by
  simp only [railDecoProgram, mapFramedList_run, railDeco]
  rfl

/-- **The number of labelled letters among the first `j` letters of a node**, input `(ps, (w, j))`. -/
def prefOffProgram : Program (DecoProgram × (ℕ × ℕ)) ℕ (prodBitEncoding decoProgramBits (prodBitEncoding NB NB)) NB :=
  let I := prodBitEncoding decoProgramBits (prodBitEncoding NB NB)
  let ps : Program _ DecoProgram I decoProgramBits := projectFirst _ _
  let w : Program _ ℕ I NB := (projectFirst NB NB).comp (projectSecond _ _)
  let j : Program _ ℕ I NB := (projectSecond NB NB).comp (projectSecond _ _)
  let q : Program _ (DecoProgram × ℕ) I pNB := pieceProgram.comp (ps.fanout (w.fanout (j.fanout (constant I BB true))))
  (selectFramedListGetD NB 0).comp
    (((projectSecond _ NB).comp q).fanout (countsProgram.comp ((projectFirst _ NB).comp q)))

/-- Running the program `prefOffProgram` on `(ps, (w, j))` returns `prefOff ps w j`. -/
theorem prefOffProgram_run (ps : DecoProgram) (w j : ℕ) : prefOffProgram.run (ps, (w, j)) = prefOff ps w j := by
  simp only [prefOffProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    pieceProgram_run, countsProgram_run, selectFramedListGetD_run]
  unfold prefOff
  rw [List.getD_eq_getElem?_getD]

end SymPlGH.Record.Direct.CompileProg
