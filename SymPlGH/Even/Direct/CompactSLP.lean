module

public import SymPlGH.Even.Direct.CompactSources
public import SymPlGH.Even.Direct.OrbitKeysNodes

/-!
# The compressed decorated program from the straight-line program of the keys

Lemma 14.23 (strings are kept by reference: an event carrying an interval to its next
section applies its run list, cutting the incoming decorated word at the breakpoints, decorating every piece
by its word and concatenating the results; a turn takes the genuine dual and a join concatenates; the words
refer to earlier words and have polynomial size).

From a straight-line program of the keys (`KeySLP`) the compressed program writes, after the ribbon program and its
pointwise-flipped copy, the four sources (the port words of the nodes and their pointwise duals, the fresh letters of
the copies and their duals, `slpSources`), then one node for every node of the straight-line program (`transNodes`: an
interval by two descents, a concatenation, a dual, the empty word), and records the image of the root of every recipe
word (`slpChains`). Every image reads the key word of its node read as letters (`transNodes_spec`), so every recipe word
reads its word in the decorated replay (`slpChains_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The sources -/

/-- The ports of all nodes, in node order. -/
def allPorts (p : MacroState) : List (ℕ × Bool) := p.1.2.2.flatMap Prod.snd

/-- **The fresh letters of intervals of copies of first letters of strands.** -/
def repFresh (p : MacroState) (reps : List (ℕ × ℕ × ℕ)) : List (Letter × StrandStart) :=
  reps.flatMap fun r => (List.range r.2.2).map fun j => freshLetter p r.1 (r.2.1 + j)

/-- **The four sources** written after the ribbon program and its pointwise-flipped copy: the port words of the nodes,
their pointwise duals (over the flipped copy), the fresh letters of the copies, and their duals; with their
addresses. -/
def slpSources (p : MacroState) (reps : List (ℕ × ℕ × ℕ)) : DecoProgram × (ℕ × ℕ × ℕ × ℕ) :=
  let s1 := portCat (wrapperAddr p) 0 (withFlip (ribbonProgram p)) (allPorts p)
  let s2 := portCat (fun e => (ribbonProgram p).length + wrapperAddr p e) 0 s1.1 (allPorts p)
  let s3 := pushLetters s2.1 0 (repFresh p reps)
  let s4 := pushLetters s3.1 0 ((repFresh p reps).map dualLabelled)
  (s4.1, (s1.2, s2.2, s3.2, s4.2))

/-- The key word of a source. -/
def srcWord (p : MacroState) (reps : List (ℕ × ℕ × ℕ)) (b r : Bool) : List (ℕ × Bool) :=
  if r then flipKeys b (repKeys p reps) else flipKeys b (portKeysOf p)

/-- The address of a source. -/
def srcAddr (a : ℕ × ℕ × ℕ × ℕ) (b r : Bool) : ℕ :=
  if r then (if b then a.2.2.2 else a.2.2.1) else (if b then a.2.1 else a.1)

/-! ## The words of the port places -/

/-- The leaf occurrence segments of a node, without directions and ranks, are its leaf occurrences. -/
theorem occSegs_keys (P : DecoProgram) (a : ℕ) (rk : ℕ → ℕ) :
    (occSegs P a rk).map (fun s => (s.1, s.2.1)) = P.occs a := by
  unfold occSegs
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp

/-- Segments read dualized, without directions and ranks, are their keys read in reversed dual order. -/
theorem dualSegs_keys (l : List (ℕ × Bool × Bool × ℕ)) :
    (dualSegs l).map (fun s => (s.1, s.2.1)) = dualKeys (l.map fun s => (s.1, s.2.1)) := by
  simp [dualSegs, dualKeys, List.map_reverse, List.map_map, Function.comp_def]

/-- **The word of a port, read at its end, is its port places read as letters**, in every extension of the ribbon
program. -/
theorem decoWordAt_port (p : MacroState) {Q : DecoProgram} (hQ : Ext (ribbonProgram p) Q) (q : ℕ × Bool) :
    decoWordAt (ribbonProgram p) (wrapperAddr p q.1) (!q.2) =
      ((portSegsAt (fun a => occSegs (ribbonProgram p) a fun _ => 0) (wrapperAddr p) q).map
        (fun s => (s.1, s.2.1))).map (keyLetter Q) := by
  have hR := plain_ribbonProgram p
  set R := ribbonProgram p with hRdef
  have hocc : ∀ a, (R.occs a).map (keyLetter Q) = R.word a := fun a => by
    rw [word_eq_keyLetters R hR a]
    exact List.map_congr_left fun k hk => keyLetter_ext hQ (occs_lt R a k hk)
  have hdual : ∀ a, (dualKeys (R.occs a)).map (keyLetter Q) = ((R.word a).reverse).map DecoLetter.dual := fun a => by
    have e : (dualKeys (R.occs a)).map (keyLetter Q) = (dualKeys (R.occs a)).map (keyLetter R) :=
      List.map_congr_left fun k hk => by
        have hk' : (k.1, !k.2) ∈ R.occs a := by
          unfold dualKeys at hk
          obtain ⟨k', hk', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hk)
          simpa using hk'
        exact keyLetter_ext hQ (occs_lt R a (k.1, !k.2) hk')
    rw [e, map_dualKeys (occs_letterNode R a), ← word_eq_keyLetters R hR a]
  unfold portSegsAt decoWordAt
  cases q.2 with
  | true => simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; rw [dualSegs_keys, occSegs_keys, hdual]
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; rw [occSegs_keys, hocc]

/-- **The port places of the nodes** are the port places of their ports in order. -/
theorem portKeysOf_eq (p : MacroState) : portKeysOf p =
    ((allPorts p).flatMap (portSegsAt (fun a => occSegs (ribbonProgram p) a fun _ => 0) (wrapperAddr p))).map
      fun s => (s.1, s.2.1) := by
  unfold portKeysOf allPorts portSegsZero
  rw [List.flatMap_assoc]

/-- Flipping keys with the flag `false` leaves them unchanged. -/
@[simp] alias flipKeys_false := SymPlGH.Record.Direct.OrbitKeys.flipKeys_false

/-- Keys of letter nodes read pointwise in the other orientation are the duals of their letters. -/
theorem map_flipKeys_true {P : DecoProgram} {l : List (ℕ × Bool)} (h : ∀ k ∈ l, ∃ x, P.node k.1 = .letter x) :
    (flipKeys true l).map (keyLetter P) = (l.map (keyLetter P)).map DecoLetter.dual := by
  unfold flipKeys
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun k hk => ?_
  obtain ⟨x, hx⟩ := h k hk
  simp only [Function.comp_apply, Bool.xor_true]
  exact keyLetter_flip hx

/-! ## The words of the fresh letters -/

section Fresh

variable {dd : MacroState → RecipeDatum} {p : MacroState}
  {key : MacroVertex → SymPlGH.Record.Direct.Expr → ℕ × ℕ → ℕ × Bool}

/-- **A copy of the first letter of a strand reads its fresh letter** (Lemma 14.34): its letter in the decorated replay
is the drawing's letter labelled by the node of its own copy. -/
theorem keyLetter_rep (hF4 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      ((dd p).segs w).map Prod.fst = (Expr.posWord p.1.1 w).map fun x => (key v e x).1)
    {v : MacroVertex} (hv : v ∈ p.1.2.2) {e : SymPlGH.Record.Direct.Expr} (he : v.1 = .inr e) {w : ℕ}
    (hw : w ∈ e.addresses) {i : ℕ} (hi : i < (p.1.1.word w).length)
    (hkey : key v e (w, i) = (chainOccs p w).getD i (0, false)) :
    keyLetter (derivedChains p (dd p)).1 ((chainOccs p w).getD i (0, false)) =
      ((freshLetter p w i).1, (freshLetter p w i).2, []) := by
  have hwr : w ∈ recipeAddrs p := recipeAddrs_of_owner hv he hw
  have hlen := length_chainOccs p hwr
  have hic : i < (chainOccs p w).length := by omega
  have hseg : (((dd p).segs w)[i]?.map Prod.fst).getD 0 = ((chainOccs p w).getD i (0, false)).1 := by
    rw [← List.getElem?_map, hF4 v hv e he w hw, List.getElem?_map]
    simp only [Expr.posWord, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    rw [hkey]
  have hget := derivedWord_getElem? dd p hwr hi
  rw [hseg] at hget
  have hd : (derivedWord dd p w)[i]? = some (keyLetter (derivedChains p (dd p)).1 ((chainOccs p w)[i])) := by
    rw [derivedWord_eq dd p w, List.getElem?_map, List.getElem?_eq_getElem hic]
    rfl
  rw [hd, Option.some.injEq] at hget
  rw [List.getD_eq_getElem _ _ hic, hget]
  rfl

/-- **The copies of an interval of first letters of strands read their fresh letters.** -/
theorem repKeys_letters (hF4 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      ((dd p).segs w).map Prod.fst = (Expr.posWord p.1.1 w).map fun x => (key v e x).1)
    {reps : List (ℕ × ℕ × ℕ)}
    (hreps : ∀ r ∈ reps, ∃ v ∈ p.1.2.2, ∃ e, v.1 = .inr e ∧ r.1 ∈ e.addresses ∧
      r.2.1 + r.2.2 ≤ (p.1.1.word r.1).length ∧
      ∀ i, r.2.1 ≤ i → i < r.2.1 + r.2.2 → key v e (r.1, i) = (chainOccs p r.1).getD i (0, false)) :
    (repKeys p reps).map (keyLetter (derivedChains p (dd p)).1) =
      (repFresh p reps).map fun t => ((t.1, t.2, []) : DecoLetter) := by
  unfold repKeys repFresh
  rw [List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun r hr => ?_
  obtain ⟨v, hv, e, he, hw, hle, hk⟩ := hreps r hr
  have hlen := length_chainOccs p (recipeAddrs_of_owner hv he hw)
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take, List.length_drop, List.length_range]
    omega
  · intro j h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
    have hi : r.2.1 + j < (p.1.1.word r.1).length := by omega
    have e := keyLetter_rep hF4 hv he hw hi (hk (r.2.1 + j) (by omega) (by omega))
    rw [List.getD_eq_getElem _ _ (by omega)] at e
    exact e

end Fresh

/-- Flattening mapped mapped lists is mapping the flat map. -/
theorem flatten_map_map {α β γ : Type} (l : List α) (g : α → List β) (f : β → γ) :
    (l.map fun q => (g q).map f).flatten = (l.flatMap g).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- The port places of the nodes are letter nodes of the decorated replay. -/
theorem portKeysOf_good (dd : MacroState → RecipeDatum) (p : MacroState) :
    ∀ k ∈ portKeysOf p, ∃ x, (derivedChains p (dd p)).1.node k.1 = .letter x := fun k hk => by
  obtain ⟨x, hx⟩ := portKeysOf_letterNode p k hk
  exact ⟨x, by rw [ext_node (chainsInv_derived p (dd p)).ext (portKeysOf_lt p k hk)]; exact hx⟩

/-- The copies of first letters of strands are letter nodes of the decorated replay. -/
theorem repKeys_good (dd : MacroState → RecipeDatum) (p : MacroState) (reps : List (ℕ × ℕ × ℕ)) :
    ∀ k ∈ repKeys p reps, ∃ x, (derivedChains p (dd p)).1.node k.1 = .letter x := fun k hk => by
  unfold repKeys at hk
  obtain ⟨r, -, hkr⟩ := List.mem_flatMap.mp hk
  exact chainOccs_letterNode dd p r.1 k (List.mem_of_mem_drop (List.mem_of_mem_take hkr))

/-! ## The words of the sources -/

/-- **The sources read their key words as letters** (Lemma 14.34): the port words of the nodes and
their pointwise duals,
the fresh letters of the copies and their duals, after the ribbon program, which the program extends; the empty word
stays at `0`. -/
theorem slpSources_spec (dd : MacroState → RecipeDatum) (p : MacroState)
    {key : MacroVertex → SymPlGH.Record.Direct.Expr → ℕ × ℕ → ℕ × Bool}
    (hF4 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      ((dd p).segs w).map Prod.fst = (Expr.posWord p.1.1 w).map fun x => (key v e x).1)
    {reps : List (ℕ × ℕ × ℕ)}
    (hreps : ∀ r ∈ reps, ∃ v ∈ p.1.2.2, ∃ e, v.1 = .inr e ∧ r.1 ∈ e.addresses ∧
      r.2.1 + r.2.2 ≤ (p.1.1.word r.1).length ∧
      ∀ i, r.2.1 ≤ i → i < r.2.1 + r.2.2 → key v e (r.1, i) = (chainOccs p r.1).getD i (0, false)) :
    Ext (ribbonProgram p) (slpSources p reps).1 ∧ (slpSources p reps).1.word 0 = [] ∧
      ∀ b r : Bool, srcAddr (slpSources p reps).2 b r < (slpSources p reps).1.length ∧
        (slpSources p reps).1.word (srcAddr (slpSources p reps).2 b r) =
          (srcWord p reps b r).map (keyLetter (derivedChains p (dd p)).1) := by
  have hRDC : Ext (ribbonProgram p) (derivedChains p (dd p)).1 := (chainsInv_derived p (dd p)).ext
  have hR0 := zero_lt_ribbonProgram p
  have hRw := word_ribbonProgram_zero p
  have eP0 := ext_withFlip (ribbonProgram p)
  have lP0 := length_withFlip (ribbonProgram p)
  have hwl : ∀ e, wrapperAddr p e < (ribbonProgram p).length := wrapperAddr_lt p
  -- the port words
  obtain ⟨e1, l1, w1⟩ := portCat_spec (wrapperAddr p) 0 (allPorts p) (withFlip (ribbonProgram p)) (by omega)
    (by rw [eP0.word hR0, hRw]) fun q _ => by have := hwl q.1; omega
  set s1 := portCat (wrapperAddr p) 0 (withFlip (ribbonProgram p)) (allPorts p) with hs1
  have ll1 := e1.length
  obtain ⟨e2, l2, w2⟩ := portCat_spec (fun e => (ribbonProgram p).length + wrapperAddr p e) 0 (allPorts p) s1.1
    (by omega) (by rw [e1.word (by omega), eP0.word hR0, hRw]) fun q _ => by have := hwl q.1; omega
  set s2 := portCat (fun e => (ribbonProgram p).length + wrapperAddr p e) 0 s1.1 (allPorts p) with hs2
  have ll2 := e2.length
  -- the fresh letters
  obtain ⟨e3, l3, w3⟩ := pushLetters_spec (repFresh p reps) s2.1 0 (by omega)
  set s3 := pushLetters s2.1 0 (repFresh p reps) with hs3
  have ll3 := e3.length
  obtain ⟨e4, l4, w4⟩ := pushLetters_spec ((repFresh p reps).map dualLabelled) s3.1 0 (by omega)
  set s4 := pushLetters s3.1 0 ((repFresh p reps).map dualLabelled) with hs4
  have ll4 := e4.length
  have hz2 : s2.1.word 0 = [] := by rw [e2.word (by omega), e1.word (by omega), eP0.word hR0, hRw]
  have hz3 : s3.1.word 0 = [] := by rw [e3.word (by omega), hz2]
  -- the words of the sources in their own programs
  have hport : ∀ q : ℕ × Bool, decoWordAt (withFlip (ribbonProgram p)) (wrapperAddr p q.1) (!q.2) =
      ((portSegsAt (fun a => occSegs (ribbonProgram p) a fun _ => 0) (wrapperAddr p) q).map
        (fun s => (s.1, s.2.1))).map (keyLetter (derivedChains p (dd p)).1) := by
    intro q
    rw [← decoWordAt_port p hRDC q]
    unfold decoWordAt
    rw [eP0.word (hwl q.1)]
  have hW1 : s1.1.word s1.2 = (portKeysOf p).map (keyLetter (derivedChains p (dd p)).1) := by
    rw [w1, portKeysOf_eq, ← flatten_map_map, List.map_flatten, List.map_map]
    congr 1
    exact List.map_congr_left fun q _ => hport q
  have hflip : ∀ q : ℕ × Bool, decoWordAt s1.1 ((ribbonProgram p).length + wrapperAddr p q.1) (!q.2) =
      (decoWordAt (withFlip (ribbonProgram p)) (wrapperAddr p q.1) (!q.2)).map DecoLetter.dual := by
    intro q
    have hq := hwl q.1
    have hcopy : s1.1.word ((ribbonProgram p).length + wrapperAddr p q.1) =
        ((ribbonProgram p).word (wrapperAddr p q.1)).map DecoLetter.dual := by
      rw [e1.word (by omega), word_withFlip_copy (ribbonProgram p) _ hq]
    unfold decoWordAt
    rw [hcopy, eP0.word hq]
    cases (!q.2)
    · simp [List.map_reverse, Function.comp_def, dual_dual_letter]
    · rfl
  have hgoodP := portKeysOf_good dd p
  have hW2 : s2.1.word s2.2 = (flipKeys true (portKeysOf p)).map (keyLetter (derivedChains p (dd p)).1) := by
    rw [w2, map_flipKeys_true hgoodP, ← hW1, w1, List.map_flatten]
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun q _ => hflip q
  have hgoodR := repKeys_good dd p reps
  have hW3 : s3.1.word s3.2 = (repKeys p reps).map (keyLetter (derivedChains p (dd p)).1) := by
    rw [w3, hz2, List.nil_append, repKeys_letters hF4 hreps]
  have hW4 : s4.1.word s4.2 = (flipKeys true (repKeys p reps)).map (keyLetter (derivedChains p (dd p)).1) := by
    rw [w4, hz3, List.nil_append, map_flipKeys_true hgoodR, repKeys_letters hF4 hreps, List.map_map, List.map_map]
    rfl
  have E3 : Ext s3.1 s4.1 := e4
  have E2 : Ext s2.1 s4.1 := e3.trans e4
  have E1 : Ext s1.1 s4.1 := e2.trans E2
  have hsrc : slpSources p reps = (s4.1, (s1.2, s2.2, s3.2, s4.2)) := by
    rw [hs4, hs3, hs2, hs1]
    rfl
  rw [hsrc]
  dsimp only
  refine ⟨(eP0.trans e1).trans E1, by rw [e4.word (by omega), hz3], ?_⟩
  intro b r
  cases r <;> cases b <;> simp only [srcAddr, srcWord, Bool.false_eq_true, ↓reduceIte, flipKeys_false]
  · exact ⟨by omega, by rw [E1.word l1, hW1]⟩
  · exact ⟨by omega, by rw [E2.word l2, hW2]⟩
  · exact ⟨by omega, by rw [E3.word l3, hW3]⟩
  · exact ⟨l4, hW4⟩

/-! ## The images of the nodes -/

/-- **A piece of a node of a program lies in the program it writes.** -/
theorem piece_lt (ps : DecoProgram) : ∀ (i k : ℕ) (front : Bool), i < ps.length →
    (DecoProgram.piece ps i k front).2 < (DecoProgram.piece ps i k front).1.length := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro k front hi
  rw [DecoProgram.piece]
  generalize DecoProgram.node ps i = n
  cases n <;> simp only <;> split_ifs
  all_goals first
    | (dsimp only; omega)
    | (simp only [DecoProgram.push, List.length_append, List.length_singleton]; omega)
    | (exact ih _ (by assumption) _ _ (by omega))

/-- An interval of a word of a program lies in the program it writes. -/
theorem slice_lt (ps : DecoProgram) {a : ℕ} (ha : a < ps.length) (k n : ℕ) :
    (slice ps a k n).2 < (slice ps a k n).1.length :=
  piece_lt _ _ _ _ (piece_lt ps a (k + n) true ha)

/-- **The image of a node of the straight-line program** (Lemma 14.34): a source keeps its address, an interval of an
earlier image is cut by two descents, a concatenation and a dual are new nodes, and the empty word stays at `0`. -/
def transStep (src : ℕ × ℕ × ℕ × ℕ) (st : DecoProgram × List ℕ) : KNode → DecoProgram × List ℕ
  | .ports b => (st.1, st.2 ++ [srcAddr src b false])
  | .reps b => (st.1, st.2 ++ [srcAddr src b true])
  | .sub u k n => ((slice st.1 (st.2.getD u 0) k n).1, st.2 ++ [(slice st.1 (st.2.getD u 0) k n).2])
  | .cat u v => ((DecoProgram.push st.1 (.cat (st.2.getD u 0) (st.2.getD v 0))).1, st.2 ++ [st.1.length])
  | .dual u => ((DecoProgram.push st.1 (.dual (st.2.getD u 0))).1, st.2 ++ [st.1.length])
  | .empty => (st.1, st.2 ++ [0])

/-- **The images of the nodes of a straight-line program**, written after a program holding the sources. -/
def transNodes (src : ℕ × ℕ × ℕ × ℕ) (ps : DecoProgram) (ns : List KNode) : DecoProgram × List ℕ :=
  ns.foldl (transStep src) (ps, [])

/-- Translating nodes with one more node performs one more translation step. -/
theorem transNodes_append_singleton (src : ℕ × ℕ × ℕ × ℕ) (ps : DecoProgram) (ns : List KNode) (n : KNode) :
    transNodes src ps (ns ++ [n]) = transStep src (transNodes src ps ns) n := by
  unfold transNodes
  rw [List.foldl_append]
  rfl

/-- **The invariant of the images**: the program extends the program of the sources, there is one image for every node
read, and every image lies in the program and reads the key word of its node as letters (the empty word at `0` off the
nodes read). -/
def TransOK (Q DC : DecoProgram) (reads : List (List (ℕ × Bool))) (st : DecoProgram × List ℕ) : Prop :=
  Ext Q st.1 ∧ st.2.length = reads.length ∧
    ∀ u, st.2.getD u 0 < st.1.length ∧ st.1.word (st.2.getD u 0) = (reads.getD u []).map (keyLetter DC)

/-- The empty translation is correct for a program whose address zero is the empty word. -/
theorem transOK_nil {Q DC : DecoProgram} (hQ0 : 0 < Q.length) (hQw : Q.word 0 = []) :
    TransOK Q DC [] (Q, []) :=
  ⟨Ext.refl Q, rfl, fun u => by simp only [List.getD_nil, List.map_nil]; exact ⟨hQ0, hQw⟩⟩

/-- **One more image**: an address in an extension of the program that reads the key word of the next node. -/
theorem transOK_push {Q DC : DecoProgram} (hQ0 : 0 < Q.length) (hQw : Q.word 0 = [])
    {reads : List (List (ℕ × Bool))} {st : DecoProgram × List ℕ} (h : TransOK Q DC reads st)
    {ps : DecoProgram} (hext : Ext st.1 ps) {x : ℕ} {r : List (ℕ × Bool)} (hx : x < ps.length)
    (hw : ps.word x = r.map (keyLetter DC)) : TransOK Q DC (reads ++ [r]) (ps, st.2 ++ [x]) := by
  obtain ⟨hQ, hlen, hu⟩ := h
  have hQps := hQ.trans hext
  have l1 := hQ.length
  have l2 := hext.length
  refine ⟨hQps, by simp [hlen], fun u => ?_⟩
  dsimp only
  rcases Nat.lt_trichotomy u st.2.length with hlt | rfl | hgt
  · have hlt' : u < reads.length := hlen ▸ hlt
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hlt']
    obtain ⟨hb, hw'⟩ := hu u
    exact ⟨by omega, by rw [hext.word hb, hw']⟩
  · rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ hlen.ge, hlen, Nat.sub_self,
      List.getD_cons_zero, List.getD_cons_zero]
    exact ⟨hx, hw⟩
  · rw [List.getD_eq_default (st.2 ++ [x]) 0 (by simp; omega), List.getD_eq_default (reads ++ [r]) [] (by simp; omega)]
    exact ⟨by omega, by simp only [hQps.word hQ0, hQw, List.map_nil]⟩

/-- A key of an entry of a list of words read with default `[]` is a key of a word of the list. -/
theorem mem_getD_words {l : List (List (ℕ × Bool))} {u : ℕ} {k : ℕ × Bool} (hk : k ∈ l.getD u []) :
    ∃ w ∈ l, k ∈ w := by
  rcases Nat.lt_or_ge u l.length with h | h
  · rw [List.getD_eq_getElem _ _ h] at hk
    exact ⟨_, List.getElem_mem h, hk⟩
  · rw [List.getD_eq_default _ _ h] at hk
    simp at hk

/-- Every key read at an index of the reads is a letter node. -/
theorem getD_good {DC : DecoProgram} {reads : List (List (ℕ × Bool))}
    (hgood : ∀ l ∈ reads, ∀ k ∈ l, ∃ x, DC.node k.1 = .letter x) (u : ℕ) :
    ∀ k ∈ reads.getD u [], ∃ x, DC.node k.1 = .letter x := fun k hk => by
  obtain ⟨l, hl, hkl⟩ := mem_getD_words hk
  exact hgood l hl k hkl

/-- **The keys of the key words of the nodes** have the nodes of keys of the sources. -/
theorem slpReadsOf_good (G : ℕ → Prop) {P Rk : List (ℕ × Bool)} (hP : ∀ k ∈ P, G k.1) (hR : ∀ k ∈ Rk, G k.1)
    (ns : List KNode) : ∀ l ∈ slpReadsOf P Rk ns, ∀ k ∈ l, G k.1 := by
  induction ns using List.reverseRecOn with
  | nil => simp
  | append_singleton ns n ih =>
    rw [slpReadsOf_append_singleton]
    intro l hl k hk
    rcases List.mem_append.mp hl with hl | hl
    · exact ih l hl k hk
    · rw [List.mem_singleton] at hl
      subst hl
      have hget : ∀ u, ∀ k ∈ (slpReadsOf P Rk ns).getD u [], G k.1 := fun u k hk => by
        obtain ⟨w, hw, hkw⟩ := mem_getD_words hk
        exact ih w hw k hkw
      cases n with
      | ports b =>
        simp only [readKNode, flipKeys] at hk
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
        exact hP k' hk'
      | reps b =>
        simp only [readKNode, flipKeys] at hk
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
        exact hR k' hk'
      | sub u i m => exact hget u k (List.mem_of_mem_drop (List.mem_of_mem_take hk))
      | cat u v =>
        rcases List.mem_append.mp hk with hk | hk
        · exact hget u k hk
        · exact hget v k hk
      | dual u =>
        simp only [readKNode, dualKeys] at hk
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hk)
        exact hget u k' hk'
      | empty => simp [readKNode] at hk

/-- **The image of a node reads its key word** (Lemma 14.34), from images that read theirs. -/
theorem transStep_ok {Q DC : DecoProgram} {src : ℕ × ℕ × ℕ × ℕ} {P Rk : List (ℕ × Bool)}
    (hQ0 : 0 < Q.length) (hQw : Q.word 0 = [])
    (hsrc : ∀ b r : Bool, srcAddr src b r < Q.length ∧
      Q.word (srcAddr src b r) = (if r then flipKeys b Rk else flipKeys b P).map (keyLetter DC))
    {reads : List (List (ℕ × Bool))} (hgood : ∀ l ∈ reads, ∀ k ∈ l, ∃ x, DC.node k.1 = .letter x)
    {st : DecoProgram × List ℕ} (h : TransOK Q DC reads st) (n : KNode) :
    TransOK Q DC (reads ++ [readKNode P Rk reads n]) (transStep src st n) := by
  have hQ := h.1
  have hu := h.2.2
  have hQl := hQ.length
  cases n with
  | ports b =>
    obtain ⟨hb, hw⟩ := hsrc b false
    exact transOK_push hQ0 hQw h (Ext.refl _) (by omega) ((hQ.word hb).trans hw)
  | reps b =>
    obtain ⟨hb, hw⟩ := hsrc b true
    exact transOK_push hQ0 hQw h (Ext.refl _) (by omega) ((hQ.word hb).trans hw)
  | sub u k m =>
    obtain ⟨hb, hwu⟩ := hu u
    obtain ⟨hext, hw⟩ := slice_spec st.1 (st.2.getD u 0) k m
    refine transOK_push hQ0 hQw h hext (slice_lt st.1 hb k m) ?_
    simp only [readKNode]
    rw [hw, hwu, List.map_take, List.map_drop]
  | cat u v =>
    obtain ⟨-, hwu⟩ := hu u
    obtain ⟨-, hwv⟩ := hu v
    refine transOK_push hQ0 hQw h (ext_push _ _) (lt_push _ _) ?_
    simp only [readKNode]
    refine (DecoProgram.word_push_last _ _).trans ?_
    simp only [DecoNode.read]
    rw [hwu, hwv, List.map_append]
  | dual u =>
    obtain ⟨-, hwu⟩ := hu u
    refine transOK_push hQ0 hQw h (ext_push _ _) (lt_push _ _) ?_
    simp only [readKNode]
    rw [map_dualKeys (getD_good hgood u)]
    refine (DecoProgram.word_push_last _ _).trans ?_
    simp only [DecoNode.read]
    rw [hwu]
  | empty =>
    exact transOK_push hQ0 hQw h (Ext.refl _) (by omega) (by simp only [hQ.word hQ0, hQw, readKNode, List.map_nil])

/-- **The images of the nodes read their key words as letters** (Lemma 14.34). -/
theorem transNodes_spec {Q DC : DecoProgram} {src : ℕ × ℕ × ℕ × ℕ} {P Rk : List (ℕ × Bool)}
    (hQ0 : 0 < Q.length) (hQw : Q.word 0 = [])
    (hsrc : ∀ b r : Bool, srcAddr src b r < Q.length ∧
      Q.word (srcAddr src b r) = (if r then flipKeys b Rk else flipKeys b P).map (keyLetter DC))
    (hP : ∀ k ∈ P, ∃ x, DC.node k.1 = .letter x) (hR : ∀ k ∈ Rk, ∃ x, DC.node k.1 = .letter x)
    (ns : List KNode) : TransOK Q DC (slpReadsOf P Rk ns) (transNodes src Q ns) := by
  induction ns using List.reverseRecOn with
  | nil => exact transOK_nil hQ0 hQw
  | append_singleton ns n ih =>
    rw [transNodes_append_singleton, slpReadsOf_append_singleton]
    exact transStep_ok hQ0 hQw hsrc (slpReadsOf_good (fun i => ∃ x, DC.node i = .letter x) hP hR ns) ih n

/-! ## The recipe words -/

/-- **The compressed program of the recipe words** (Lemma 14.34): the sources, then the images of the nodes of the
straight-line program; every recipe word at the image of its root. -/
def slpChains (p : MacroState) (S : KeySLP) : CState :=
  ((transNodes (slpSources p S.2.1).2 (slpSources p S.2.1).1 S.1).1,
    S.2.2.map fun e => (e.1, (transNodes (slpSources p S.2.1).2 (slpSources p S.2.1).1 S.1).2.getD e.2 0))

/-- **The compressed program writes the recipe words of the decorated replay** (Lemma 14.34): from a
straight-line program
of the keys whose roots read the keys of the recipe words (`KeySLPOK`), when the recipe words of the decorated replay
read the letters of their keys (`hF1`) and the segments of the recipe datum lie at the nodes of the keys (`hF4`). -/
theorem slpChains_spec (dd : MacroState → RecipeDatum) (p : MacroState)
    {key : MacroVertex → SymPlGH.Record.Direct.Expr → ℕ × ℕ → ℕ × Bool} {S : KeySLP} (hS : KeySLPOK p key S)
    (hF1 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      derivedWord dd p w = (Expr.posWord p.1.1 w).map fun x => keyLetter (derivedChains p (dd p)).1 (key v e x))
    (hF4 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      ((dd p).segs w).map Prod.fst = (Expr.posWord p.1.1 w).map fun x => (key v e x).1) :
    ChainsOK p (derivedWord dd p) (recipeAddrs p) (slpChains p S) := by
  obtain ⟨hext, hz, hsrcs⟩ := slpSources_spec dd p hF4 hS.reps
  have hT := transNodes_spec (P := portKeysOf p) (Rk := repKeys p S.2.1) (src := (slpSources p S.2.1).2)
    (Nat.lt_of_lt_of_le (zero_lt_ribbonProgram p) hext.length) hz hsrcs (portKeysOf_good dd p)
    (repKeys_good dd p S.2.1) S.1
  generalize hTd : transNodes (slpSources p S.2.1).2 (slpSources p S.2.1).1 S.1 = T at hT
  have hC : slpChains p S = (T.1, S.2.2.map fun e => (e.1, T.2.getD e.2 0)) := by
    rw [← hTd]
    rfl
  rw [hC]
  obtain ⟨hQT, -, hu⟩ := hT
  have hnd : (S.2.2.map Prod.fst).Nodup := by rw [hS.addrs]; exact List.nodup_dedup _
  refine ⟨hext.trans hQT, by simpa [List.map_map, Function.comp_def] using hS.addrs, ?_⟩
  intro e he
  obtain ⟨⟨w, u⟩, ha, rfl⟩ := List.mem_map.mp he
  dsimp only
  have hw : w ∈ recipeAddrs p := by rw [← hS.addrs]; exact List.mem_map_of_mem ha
  obtain ⟨v, hv, r, hr, hwr⟩ := mem_recipeAddrs hw
  have hroot : rootOf S w = u := by simp [rootOf, tableAddr', CompileProg.tableAddr, lookup_of_mem_keys_nodup ha hnd]
  obtain ⟨hb, hword⟩ := hu u
  refine ⟨hb, ?_⟩
  have hk := hS.keys v hv r hr w hwr
  rw [hroot] at hk
  have hk' : (slpReadsOf (portKeysOf p) (repKeys p S.2.1) S.1).getD u [] = (Expr.posWord p.1.1 w).map (key v r) := hk
  rw [hword, hk', hF1 v hv r hr w hwr, List.map_map]
  rfl

end KeyRuns

end SymPlGH.Record.Direct
