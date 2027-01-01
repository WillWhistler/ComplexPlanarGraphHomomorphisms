module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerScanFold
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# The program printing the groups of the compiled expression

Theorem 17.23 and Lemma 17.27: the closing caps (`capGroups`), the blocks, and the program
printing the codes of `compiledGroupsOf hN words collect code`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Geometry Strand

variable {N : ℕ} {W : Type} (hN : 0 < N) {M : ℕ} (roleCode : CompiledRole N W ≃ Fin M)

/-! ## The caps -/

/-- Bits of a done leg. -/
abbrev legBits : BitEncoding (ℕ × Bool) := prodBitEncoding natBitEncoding boolBitEncoding

/-- `eraseIdx`. -/
def eraseIdxProgram {α : Type} (enc : BitEncoding α) :
    Program (List α × ℕ) (List α) (prodBitEncoding (listBitEncoding enc) natBitEncoding) (listBitEncoding enc) := by
  let l := projectFirst (listBitEncoding enc) natBitEncoding
  let i := projectSecond (listBitEncoding enc) natBitEncoding
  exact (appendFramedList enc).comp (((takeFramedList enc).comp (i.fanout l)).fanout
    ((dropVariableFramedList enc).comp ((successor.comp i).fanout l)))

/-- The erase program erases the entry at index `i`. -/
theorem eraseIdxProgram_run {α : Type} (enc : BitEncoding α) (l : List α) (i : ℕ) :
    (eraseIdxProgram enc).run (l, i) = l.eraseIdx i := by
  simp [eraseIdxProgram, List.eraseIdx_eq_take_drop_succ]

/-- The state of the cap fold: the done legs and the group codes. -/
abbrev CapState (M : ℕ) := List (ℕ × Bool) × List (GroupCode M)

/-- Bits of the cap state. -/
abbrev capStateBits (M : ℕ) : BitEncoding (CapState M) := prodBitEncoding pairsBits (codesBits M)

/-- One cap. -/
def capStep (st : CapState M) (e : ℕ) : CapState M :=
  let i := st.1.findIdx fun x => x.1 = e
  ((st.1.eraseIdx i).eraseIdx i, st.2 ++ [encodeGroup roleCode (Group.guarded i (.cap (st.1.getD i (0, false)).2))])

/-- Folding the cap steps appends the cap groups. -/
theorem capStep_foldl : ∀ (caps : List ℕ) (done : List (ℕ × Bool)) (acc : List (GroupCode M)),
    (caps.foldl (capStep roleCode) (done, acc)).2 = acc ++ (capGroups done caps).map (encodeGroup roleCode)
  | [], _, _ => by simp [capGroups]
  | e :: rest, done, acc => by
    rw [List.foldl_cons, capStep_foldl rest]
    simp [capGroups, capStep]

/-- The client of the cap fold. -/
def capClient : Program (CapState M × ℕ) (CapState M) (prodBitEncoding (capStateBits M) natBitEncoding)
    (capStateBits M) := by
  let st := projectFirst (capStateBits M) natBitEncoding
  let e := projectSecond (capStateBits M) natBitEncoding
  let done := (projectFirst pairsBits (codesBits M)).comp st
  let acc := (projectSecond pairsBits (codesBits M)).comp st
  let i := (firstIndexFramedList natBitEncoding).comp (e.fanout
    ((mapFramedList (projectFirst natBitEncoding boolBitEncoding)).comp done))
  let leg := (selectFramedListGetD legBits (0, false)).comp (i.fanout done)
  let r := (ofFiniteDomain boolBitEncoding (finBitEncoding M) (fun o : Bool => roleCode (.cap o))).comp
    ((projectSecond natBitEncoding boolBitEncoding).comp leg)
  let code := (constant _ boolBitEncoding true).fanout (i.fanout r)
  let done' := (eraseIdxProgram legBits).comp (((eraseIdxProgram legBits).comp (done.fanout i)).fanout i)
  exact done'.fanout ((appendFramedList (groupCodeBits M)).comp (acc.fanout ((singletonFramedList (groupCodeBits M)).comp code)))

/-- The index of a key among the first components. -/
theorem findIdx_eq_idxOf_map (l : List (ℕ × Bool)) (e : ℕ) :
    (l.map Prod.fst).idxOf e = l.findIdx fun x => x.1 = e := by
  simp only [List.idxOf, List.findIdx_map]
  congr 1

/-- The cap client program performs one cap step. -/
theorem capClient_run (st : CapState M) (e : ℕ) : (capClient roleCode).run (st, e) = capStep roleCode st e := by
  obtain ⟨done, acc⟩ := st
  simp only [capClient, capStep, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    firstIndexFramedList_run, mapFramedList_run, selectFramedListGetD_run, ofFiniteDomain_run, constant_run,
    eraseIdxProgram_run, appendFramedList_run, singletonFramedList_run]
  rw [show List.map (projectFirst natBitEncoding boolBitEncoding).run done = done.map Prod.fst from rfl,
    findIdx_eq_idxOf_map]
  simp [encodeGroup, List.getD_eq_getElem?_getD]

/-- Iterating the cap client folds the cap step. -/
theorem capClient_iterate (initial : CapState M) (consumed : List ℕ) :
    stateAfter (capClient roleCode).run initial consumed = consumed.foldl (capStep roleCode) initial := by
  induction consumed generalizing initial with
  | nil => rfl
  | cons s rest ih =>
    simp only [stateAfter, List.foldl_cons] at ih ⊢
    rw [capClient_run]; exact ih _

/-- Folding the cap steps grows the state boundedly. -/
theorem capStep_growth : ∀ (caps : List ℕ) (done : List (ℕ × Bool)) (acc : List (GroupCode M)),
    (caps.foldl (capStep roleCode) (done, acc)).1.Sublist done ∧
      ∃ new, (caps.foldl (capStep roleCode) (done, acc)).2 = acc ++ new ∧ new.length = caps.length ∧
        ∀ c ∈ new, c.2.1 ≤ done.length
  | [], _, _ => ⟨List.Sublist.refl _, [], by simp, rfl, by simp⟩
  | e :: rest, done, acc => by
    set i := done.findIdx fun x => x.1 = e
    have hi : i ≤ done.length := List.findIdx_le_length
    obtain ⟨h1, new, h2, h3, h4⟩ := capStep_growth rest ((done.eraseIdx i).eraseIdx i)
      (acc ++ [encodeGroup roleCode (Group.guarded i (.cap (done.getD i (0, false)).2))])
    have hs : ((done.eraseIdx i).eraseIdx i).Sublist done :=
      (List.eraseIdx_sublist _ _).trans (List.eraseIdx_sublist _ _)
    refine ⟨h1.trans hs, encodeGroup roleCode (Group.guarded i (.cap (done.getD i (0, false)).2)) :: new,
      ?_, by simp [h3], ?_⟩
    · rw [List.foldl_cons]; exact h2.trans (by simp)
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simp [encodeGroup, hi]
      · have := h4 c hc; have := hs.length_le; omega

/-- The size of a sublist is at most the size of the list. -/
theorem listSize_sublist {α : Type} (enc : BitEncoding α) {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (listBitEncoding enc).size l₁ ≤ (listBitEncoding enc).size l₂ := by
  rw [listBitEncoding_size, listBitEncoding_size, tokenCount_eq, tokenCount_eq]
  have := (h.map fun x => enc.size x + 1).sum_le_sum (fun _ _ => Nat.zero_le _)
  omega

/-- The constant of the cap envelope. -/
def capConst (M : ℕ) : ℕ :=
  16 * (Finset.univ.sup boolBitEncoding.size + Finset.univ.sup (finBitEncoding M).size + 4)

/-- The intermediate cap states have polynomially bounded size. -/
theorem cap_prefixBound :
    IntermediateStateSizeBound (capStateBits M) natBitEncoding (capClient roleCode).run
      (monomialMajorant (capConst M) 2) := by
  intro initial entries consumed remaining hsplit
  obtain ⟨done, acc⟩ := initial
  rw [capClient_iterate]
  obtain ⟨h1, new, h2, h3, h4⟩ := capStep_growth roleCode consumed done acc
  set Kb := Finset.univ.sup boolBitEncoding.size
  set K := Finset.univ.sup (finBitEncoding M).size
  have hnew : (codesBits M).size new ≤ 2 * (new.length * (2 * Kb + 1 + (2 * done.length + 1 + K) + 1) + 1) :=
    listSize_le_const (groupCodeBits M) new (2 * Kb + 1 + (2 * done.length + 1 + K)) (by
    intro c hc
    have := h4 c hc
    have := natSize_le_self c.2.1
    have := finiteSize_le boolBitEncoding c.1
    have := finiteSize_le (finBitEncoding M) c.2.2
    simp only [groupCodeBits, prodBitEncoding_size]
    omega)
  have happ : (codesBits M).size (acc ++ new) + 2 = (codesBits M).size acc + (codesBits M).size new :=
    listBitEncoding_size_append (groupCodeBits M) acc new
  have hd : pairsBits.size (consumed.foldl (capStep roleCode) (done, acc)).1 ≤ pairsBits.size done :=
    listSize_sublist legBits h1
  have hdl : done.length ≤ pairsBits.size done := length_le_listSize legBits done
  have hk : consumed.length ≤ natsBits.size entries := by
    have := length_le_listSize natBitEncoding entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    change _ ≤ natsBits.size entries at *
    omega
  set S := (inputEncoding (capStateBits M) natBitEncoding).size ((done, acc), entries)
  have hS : S = 2 * (2 * pairsBits.size done + 1 + (codesBits M).size acc) + 1 + natsBits.size entries := by
    simp only [S, capStateBits, prodBitEncoding_size]
  clear_value S
  rw [monomialMajorant_eval]
  simp only [capStateBits, prodBitEncoding_size, h2]
  change 2 * pairsBits.size _ + 1 + (codesBits M).size (acc ++ new) ≤ _
  have p1 : new.length * (2 * Kb + 1 + (2 * done.length + 1 + K) + 1) ≤ S * (2 * S + 2 * Kb + K + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have p2 : 3 * S + 3 + 2 * (S * (2 * S + 2 * Kb + K + 3)) ≤ capConst M * (S + 1) ^ 2 := by
    simp only [capConst, Kb, K]
    nlinarith [Nat.zero_le (Finset.univ.sup boolBitEncoding.size * S),
      Nat.zero_le (Finset.univ.sup (finBitEncoding M).size * S), Nat.zero_le (S * S)]
  omega

/-- **The cap groups** of the done legs along the cap order, as codes. -/
def capGroupsProgram : Program (List (ℕ × Bool) × List ℕ) (List (GroupCode M))
    (prodBitEncoding pairsBits natsBits) (codesBits M) := by
  let I := prodBitEncoding pairsBits natsBits
  let fold := threadedListFold (capStateBits M) natBitEncoding (capClient roleCode) _ 2 (cap_prefixBound roleCode)
  exact (projectSecond pairsBits (codesBits M)).comp (fold.comp (((projectFirst pairsBits natsBits).fanout
    (constant I (codesBits M) [])).fanout (projectSecond pairsBits natsBits)))

/-- The cap groups program computes the cap groups. -/
theorem capGroupsProgram_run (done : List (ℕ × Bool)) (caps : List ℕ) :
    (capGroupsProgram roleCode).run (done, caps) = (capGroups done caps).map (encodeGroup roleCode) := by
  simp only [capGroupsProgram, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run,
    projectSecond_run, threadedListFold_run, foldWords_eq_stateAfter, capClient_iterate]
  rw [capStep_foldl]
  rfl

/-! ## The blocks -/

section Blocks

variable {wBits : BitEncoding W} (wordsP : Program W (List (LineLetter N)) wBits (wordBits N))
  (blockCodeP : Program W (Fin M) wBits (finBitEncoding M))

/-- The lines created by the blocks. -/
def createdProgram : Program (List W) (List (LineLetter N)) (listBitEncoding wBits) (wordBits N) :=
  (flattenFramedList (lineBits N)).comp (mapFramedList wordsP)

/-- The created lines program lists the lines of the blocks. -/
theorem createdProgram_run (blocks : List W) : (createdProgram wordsP).run blocks = blocks.flatMap wordsP.run := by
  simp [createdProgram, mapFramedList_run, flattenFramedList_run, List.flatMap]

/-- The block groups: each block at the number of lines created before it. -/
def blockGroupsProgram : Program (List W) (List (GroupCode M)) (listBitEncoding wBits) (codesBits M) := by
  let cl : Program (List W × (ℕ × W)) (GroupCode M) (prodBitEncoding (listBitEncoding wBits)
      (prodBitEncoding natBitEncoding wBits)) (groupCodeBits M) := by
    let bs := projectFirst (listBitEncoding wBits) (prodBitEncoding natBitEncoding wBits)
    let p := (projectFirst natBitEncoding wBits).comp (projectSecond (listBitEncoding wBits) _)
    let w := (projectSecond natBitEncoding wBits).comp (projectSecond (listBitEncoding wBits) _)
    let pos := (lengthFramedList (lineBits N)).comp ((createdProgram wordsP).comp
      ((takeFramedList wBits).comp (p.fanout bs)))
    exact (constant _ boolBitEncoding false).fanout (pos.fanout (blockCodeP.comp w))
  exact (indexedRetainedWordRow cl).comp ((Program.identity _).fanout (Program.identity _))

/-- The block groups program computes the block groups. -/
theorem blockGroupsProgram_run (words : W → List (LineLetter N)) (hw : ∀ w, wordsP.run w = words w)
    (hb : ∀ w, blockCodeP.run w = roleCode (.block w)) (blocks : List W) :
    (blockGroupsProgram wordsP blockCodeP).run blocks =
      (blocks.zipIdx.map fun p => Group.plain ((blocks.take p.2).flatMap words).length (.block p.1)).map
        (encodeGroup roleCode) := by
  have hw' : wordsP.run = words := funext hw
  simp only [blockGroupsProgram, Program.comp_run, Program.fanout_run, Program.identity_run,
    indexedRetainedWordRow_run, projectFirst_run, projectSecond_run, constant_run, lengthFramedList_run,
    createdProgram_run, takeFramedList_run, hb, hw']
  rw [zipIdx_eq_mapIdx, List.map_map]
  apply List.ext_getElem (by simp)
  intro j _ _
  simp [encodeGroup]

end Blocks

/-! ## The groups -/

section Groups

variable {wBits : BitEncoding W} (wordsP : Program W (List (LineLetter N)) wBits (wordBits N))
  (blockCodeP : Program W (Fin M) wBits (finBitEncoding M))

/-- Bits of the steps and caps of a plane tree code. -/
abbrev walkCapsBits : BitEncoding (List WalkStep × List ℕ) := prodBitEncoding (listBitEncoding stepCodeBits) natsBits

/-- **The groups of the compiled expression** from the steps, the caps and the collected blocks. -/
def compiledGroupsProgram : Program ((List WalkStep × List ℕ) × List W) (List (GroupCode M))
    (prodBitEncoding walkCapsBits (listBitEncoding wBits)) (codesBits M) := by
  let I := prodBitEncoding walkCapsBits (listBitEncoding wBits)
  let steps := (projectFirst (listBitEncoding stepCodeBits) natsBits).comp (projectFirst walkCapsBits (listBitEncoding wBits))
  let caps := (projectSecond (listBitEncoding stepCodeBits) natsBits).comp (projectFirst walkCapsBits (listBitEncoding wBits))
  let blocks := projectSecond walkCapsBits (listBitEncoding wBits)
  let ctx := wctxProgram.comp steps
  let created := (createdProgram wordsP).comp blocks
  let target := (reverseFramedList (lineBits N)).comp ((consumedLinesProgram hN).comp ctx)
  let swaps := (sortSwapsProgram (lineBits N) (lineDefault hN)).comp (created.fanout target)
  let swapGs := (swapGroupsProgram hN roleCode).comp (created.fanout swaps)
  let sc1 := (scanFoldProgram hN roleCode).comp (ctx.fanout target)
  let evenRoot := (ofFiniteDomain boolBitEncoding boolBitEncoding (!·)).comp (parity.comp
    (degreeAtProgram.comp ((constant I natBitEncoding 0).fanout ctx)))
  let sc2 := scSelect evenRoot ((centreEventProgram hN roleCode).comp ((ctx.fanout sc1).fanout
    ((constant I natBitEncoding 0).fanout ((constant I natBitEncoding 0).fanout (constant I boolBitEncoding true))))) sc1
  let capGs := (capGroupsProgram roleCode).comp ((scDone sc2).fanout caps)
  let app := fun (a b : Program _ (List (GroupCode M)) I (codesBits M)) => (appendFramedList (groupCodeBits M)).comp (a.fanout b)
  exact app (app (app ((blockGroupsProgram wordsP blockCodeP).comp blocks) swapGs) (scGroups sc2)) capGs

set_option backward.isDefEq.respectTransparency false in
/-- The groups program computes the compiled groups. -/
theorem compiledGroupsProgram_run (words : W → List (LineLetter N)) (hw : ∀ w, wordsP.run w = words w)
    (hb : ∀ w, blockCodeP.run w = roleCode (.block w)) (steps : List WalkStep) (caps : List ℕ) (blocks : List W) :
    (compiledGroupsProgram hN roleCode wordsP blockCodeP).run ((steps, caps), blocks) =
      (compiledGroups hN steps words caps blocks).map (encodeGroup roleCode) := by
  have hw' : wordsP.run = words := funext hw
  simp only [compiledGroupsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    wctxProgram_run, createdProgram_run, reverseFramedList_run, consumedLinesProgram_run, sortSwapsProgram_run,
    swapGroupsProgram_run, scanFoldProgram_run, scSelect_run, scDone_run, scGroups_run, constant_run,
    ofFiniteDomain_run, parity_run, degreeAtProgram_run, centreEventProgram_run, capGroupsProgram_run,
    appendFramedList_run, blockGroupsProgram_run roleCode wordsP blockCodeP words hw hb, hw']
  unfold compiledGroups
  simp only [List.map_append]
  rw [← swapGroupsFrom_eq hN]
  rcases Nat.mod_two_eq_zero_or_one (degreeAt steps 0) with h | h
  · simp [h, encS, scanInit]
  · simp [h, encS, scanInit]

end Groups

/-! ## The groups of a plane tree code -/

section GroupsOf

variable {wBits : BitEncoding W} (wordsP : Program W (List (LineLetter N)) wBits (wordBits N))
  (blockCodeP : Program W (Fin M) wBits (finBitEncoding M))
  (collectP : Program (List (LineLetter N)) (Option (List W)) (wordBits N) (optionBitEncoding (listBitEncoding wBits)))

/-- **The groups of the compiled expression of a plane tree code**, from its steps and caps. -/
def compiledGroupsOfProgram : Program (List WalkStep × List ℕ) (List (GroupCode M)) walkCapsBits (codesBits M) := by
  let steps := projectFirst (listBitEncoding stepCodeBits) natsBits
  let r := collectP.comp ((consumedLinesProgram hN).comp (wctxProgram.comp steps))
  let ok := andBoolProgram.comp ((lessThan.comp ((constant walkCapsBits natBitEncoding 0).fanout
    ((lengthFramedList stepCodeBits).comp steps))).fanout ((optionIsSome (listBitEncoding wBits)).comp r))
  let main := (compiledGroupsProgram hN roleCode wordsP blockCodeP).comp ((Program.identity walkCapsBits).fanout
    ((optionGetD (listBitEncoding wBits) []).comp r))
  exact (selectByBool (codesBits M)).comp (ok.fanout (main.fanout
    (constant walkCapsBits (codesBits M) [encodeGroup roleCode (Group.guarded 0 .counit)])))

set_option backward.isDefEq.respectTransparency false in
/-- The group program prints the encoded compiled groups, given correct subprograms. -/
theorem compiledGroupsOfProgram_run (words : W → List (LineLetter N)) (hw : ∀ w, wordsP.run w = words w)
    (hb : ∀ w, blockCodeP.run w = roleCode (.block w)) (collect : List (LineLetter N) → Option (List W))
    (hc : ∀ occ, collectP.run occ = collect occ) (code : PlaneTreeCode) :
    (compiledGroupsOfProgram hN roleCode wordsP blockCodeP collectP).run code.2 =
      (compiledGroupsOf hN words collect code).map (encodeGroup roleCode) := by
  obtain ⟨root, steps, caps⟩ := code
  simp only [compiledGroupsOfProgram, Program.comp_run, Program.fanout_run, projectFirst_run, Program.identity_run,
    wctxProgram_run, consumedLinesProgram_run, hc, andBoolProgram_run, lessThan_run, constant_run,
    lengthFramedList_run, optionIsSome_run, optionGetD_run, selectByBool_run]
  unfold compiledGroupsOf
  simp only
  rcases steps with _ | ⟨s, steps⟩
  · simp
  · rcases h : collect (consumedLines hN (s :: steps)) with _ | blocks
    · simp
    · simp [compiledGroupsProgram_run hN roleCode wordsP blockCodeP words hw hb]

end GroupsOf

end SymPlGH.Evaluation.Ordinary.TypedRecord
