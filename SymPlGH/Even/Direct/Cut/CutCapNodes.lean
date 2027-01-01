module

public import SymPlGH.Even.Direct.Cut.CutCapShapes
public import SymPlGH.Even.Direct.PathTermLists

/-!
# The facts at the cap and cup word nodes of the compiled expression

Lemmas 14.23 and 14.37 (at a turn the word is reversed and dualized; the handle of a decorated
word is memoised by node and orientation), Lemma 14.22 (the rails are never selected at a block).

* Terms along one path expand to the words of their references (`expandM_of_pathTerm`); the values of the letters of
  references (`refValues`). At the letter midpoint, a value of two halves with one number of letters whose first half,
  read in the reverse order and the other orientations, reads the values of the second reads the values of its
  normalized read cup (`palindrome_cupNorm`, `palindrome_twoRefs`, `CutReads.palindrome_capReads`).
* The two slices of the word of a cup of an owner off the rails read one list of values at every solution of the cut
  graph, in any group (`slices_cup`, `ownerCupSlices`; `ownerCupSlices_perms` at the cut graph).
* At every cap word node whose port word is off the rails: the keys at the letter midpoint spell the port word
  (`capMidSpell`) and the key carries no rail (`capKey_railFree`); at every cap word node the value is a term along one
  path (`capKey_pathTerm`), and a key with a rail has the two whole readings of the port word as its pieces
  (`capRail_origins`).
* At every cup word node: the value is a term along one path (`cupKey_pathTerm`); without a rail on the key, the keys
  at the letter midpoint spell the port word (`cupMidSpell`) and the value reads the values of its normalized read cup
  (`cupMidPalindrome`, in every group under a hypothesis on the slices, `cupMidPalindrome_perms` at the cut graph);
  with a rail, its pieces are the two whole readings of the port word, carrying parts under one member
  (`cupRail_origins`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The values of the letters of the read cups -/

section Palindromes

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A join of terms along one path is a term along one path.** -/
theorem pathTerm_joinSels {G : Type} : ∀ l : List (DecoSel R G), (∀ x ∈ l, PathTerm x) → PathTerm (joinSels l)
  | [], _ => by simp only [joinSels, PathTerm]
  | [x], h => h x (List.mem_singleton_self x)
  | x :: y :: rest, h => by
      simp only [joinSels, PathTerm]
      exact ⟨h x List.mem_cons_self, pathTerm_joinSels (y :: rest) fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

/-- **A term along one path expands to the words of its references**, in order, each letter under the member of its
reference. -/
theorem expandM_of_pathTerm {G : Type} (P : DecoProgram) : ∀ σ : DecoSel R G, PathTerm σ →
    expandM P σ = σ.refs.flatMap fun r => (decoWordAt P r.1 r.2.2).map fun u => (u, r.2.1)
  | .lit _, _ => rfl
  | .ref _ _ _, _ => by simp [expandM, DecoSel.refs]
  | .cat x y, h => by
      simp only [PathTerm] at h
      simp only [expandM, DecoSel.refs, List.flatMap_append, expandM_of_pathTerm P x h.1,
        expandM_of_pathTerm P y h.2]
  | .dupRef _ _ _ _, h => by simp only [PathTerm] at h

/-- **The values of the letters of references**: the decorated words of their nodes in their orientations, each letter
under the value of the member of its reference. -/
def refValues {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G) (rs : List (ℕ × ℕ × Bool)) :
    List ((Letter × (ℕ × ℕ)) × G) :=
  rs.flatMap fun r => ((decoWordAt P r.1 r.2.2).map fun u => (u, dv r.2.1)).map (letterValue dv)

/-- The reference values of a concatenation are the concatenated reference values. -/
theorem refValues_append {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G) (xs ys : List (ℕ × ℕ × Bool)) :
    refValues P dv (xs ++ ys) = refValues P dv xs ++ refValues P dv ys := by
  simp only [refValues, List.flatMap_append]

/-- References on nodes without letters read no value. -/
theorem refValues_eq_nil {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G) {rs : List (ℕ × ℕ × Bool)}
    (h : ∀ r ∈ rs, P.len r.1 = 0) : refValues P dv rs = [] := by
  unfold refValues
  rw [List.flatMap_eq_nil_iff]
  intro r hr
  rw [List.map_eq_nil_iff, List.map_eq_nil_iff, ← List.length_eq_zero_iff, length_decoWordAt]
  exact h r hr

/-- **A term along one path read through the values of its members** reads the values of the letters of its
references. -/
theorem expandM_map_letterValue {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G) {σ : DecoSel R ℕ}
    (hσ : PathTerm σ) : (expandM P (σ.map dv)).map (letterValue dv) = refValues P dv σ.refs := by
  rw [expandM_of_pathTerm P _ (pathTerm_map dv σ hσ), refs_map_members]
  simp only [refValues, List.flatMap_map, List.map_flatMap]

/-- The references of the normalized read cup: those of the value before its letter midpoint, then the same in the
reverse order and the other orientations. -/
theorem refs_cupNorm {G : Type} (len : ℕ → ℕ) (σ : DecoSel R G) :
    (cupNorm len σ).refs = σ.refs.take (midRefs len σ) ++
      (σ.refs.take (midRefs len σ)).reverse.map fun r => (r.1, r.2.1, !r.2.2) := by
  simp [cupNorm, refs_cupSegs, cupMidKeys, Function.comp_def]

/-- The normalized read cup is a term along one path. -/
theorem pathTerm_cupNorm {G : Type} (len : ℕ → ℕ) (σ : DecoSel R G) : PathTerm (cupNorm len σ) := by
  unfold cupNorm cupSegs
  refine pathTerm_catAll _ fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx <;> exact trivial

/-- **At the letter midpoint of a value of two halves with one number of letters, the normalized read cup reads the
values of the first half, then those of the first half in the reverse order and the other orientations**
(Lemma 14.37), the references without letters reading nothing. -/
theorem refValues_cupNorm {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G) {σ : DecoSel R ℕ}
    {xs ys : List (ℕ × ℕ × Bool)} (h : σ.refs = xs ++ ys)
    (hsum : (xs.map fun r => P.len r.1).sum = (ys.map fun r => P.len r.1).sum) :
    refValues P dv (cupNorm P.len σ).refs =
      refValues P dv xs ++ refValues P dv (xs.reverse.map fun r => (r.1, r.2.1, !r.2.2)) := by
  obtain ⟨i, hi, he, hz⟩ := refsWithin_halves P.len xs ys
  have h0 : refValues P dv (xs.drop i) = [] := refValues_eq_nil P dv hz
  have h1 : refValues P dv ((xs.drop i).reverse.map fun r => (r.1, r.2.1, !r.2.2)) = [] :=
    refValues_eq_nil P dv fun r hr => by
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      exact hz r' (List.mem_reverse.mp hr')
  rw [refs_cupNorm, midRefs_eq_refsWithin h hsum, he, h, List.take_append_of_le_length hi]
  conv_rhs => rw [← List.take_append_drop i xs]
  simp only [List.reverse_append, List.map_append, refValues_append, h0, h1, List.append_nil, List.nil_append]

/-- **The palindrome at a read cup** (Lemmas 14.34 and 14.37): a term along one path of two halves
with one number of letters,
whose first half read in the reverse order and the other orientations reads the values of its second half, reads the
values of its normalized read cup. -/
theorem palindrome_cupNorm {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G) {σ : DecoSel R ℕ}
    (hσ : PathTerm σ) {xs ys : List (ℕ × ℕ × Bool)} (h : σ.refs = xs ++ ys)
    (hsum : (xs.map fun r => P.len r.1).sum = (ys.map fun r => P.len r.1).sum)
    (hrf : refValues P dv (xs.reverse.map fun r => (r.1, r.2.1, !r.2.2)) = refValues P dv ys) :
    (expandM P ((cupNorm P.len σ).map dv)).map (letterValue dv) = (expandM P (σ.map dv)).map (letterValue dv) := by
  rw [expandM_map_letterValue P dv (pathTerm_cupNorm _ σ), expandM_map_letterValue P dv hσ,
    refValues_cupNorm P dv h hsum, hrf, h, refValues_append]

/-- **A node read in the dual orientation** reads the values of its letters read forward, in the reverse order, with
the dual letters. -/
theorem refValues_dual {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G) (i m : ℕ) :
    refValues P dv [(i, m, false)] =
      (refValues P dv [(i, m, true)]).reverse.map fun t => (dualLabelled t.1, t.2) := by
  simp only [refValues, List.flatMap_singleton, decoWordAt, Bool.false_eq_true, ↓reduceIte, List.map_reverse,
    List.map_map]
  rfl

/-- **A node read forward under a member, at the values of the group words of a cut graph**, reads the values of its
letters with their members multiplied on the left by the value of the member. -/
theorem refValues_true_eq {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G) (i m : ℕ) :
    refValues P dv [(i, m, true)] = ((P.word i).map (evalDeco dv)).map fun t => ((t.1, t.2.1), dv m * t.2.2) := by
  simp only [refValues, List.flatMap_singleton, decoWordAt, ↓reduceIte, List.map_map]
  rfl

/-- **The palindrome at a read cup of two references** (Lemmas 14.34 and 14.37): a term along one
path reading a node forward,
then a node of the same length backwards and dualized, under one member, reads the values of its normalized read cup
whenever the two nodes read forward read one list of values. -/
theorem palindrome_twoRefs {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G) {σ : DecoSel R ℕ} (hσ : PathTerm σ)
    {i i' m : ℕ} (h : σ.refs = [(i, m, true), (i', m, false)]) (hsum : P.len i = P.len i')
    (hsl : refValues P dv [(i, m, true)] = refValues P dv [(i', m, true)]) :
    (expandM P ((cupNorm P.len σ).map dv)).map (letterValue dv) = (expandM P (σ.map dv)).map (letterValue dv) := by
  refine palindrome_cupNorm P dv hσ (xs := [(i, m, true)]) (ys := [(i', m, false)]) h (by simp [hsum]) ?_
  simp only [List.reverse_singleton, List.map_singleton, Bool.not_true]
  rw [refValues_dual, refValues_dual, hsl]

namespace CutReads

variable (c : CutReads R)

/-- **The palindrome at a read cup of one side** (Lemmas 14.34 and 14.37): the value of the runs of
a side read backwards and
dualized in the reverse order, then in order, reads the values of its normalized read cup. -/
theorem palindrome_capReads {G : Type} [Group G] (dv : ℕ → G) {σ : DecoSel R ℕ} (hσ : PathTerm σ)
    {segs : List (ReadSeg R)} (hruns : ∀ x ∈ segs, x.IsRun)
    (h : σ.refs = ((capReads segs).map c.segSel).flatMap DecoSel.refs) :
    (expandM c.trans.1 ((cupNorm c.trans.1.len σ).map dv)).map (letterValue dv) =
      (expandM c.trans.1 (σ.map dv)).map (letterValue dv) := by
  rw [c.refs_capReads hruns] at h
  refine palindrome_cupNorm c.trans.1 dv hσ h ?_ ?_
  · simp only [List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def]
  · simp only [List.reverse_reverse, List.map_map, Function.comp_def]

/-- **The two parts of the join of two runs** are references under the group words of their terms. -/
theorem leafMember_joinSels_pair {x y : ReadSeg R} (hx : x.IsRun) (hy : y.IsRun) :
    leafMember (joinSels ([x, y].map c.segSel)) 0 = some (c.runKey x).2.2 ∧
      leafMember (joinSels ([x, y].map c.segSel)) 1 = some (c.runKey y).2.2 := by
  cases x with
  | lit s => exact hx.elim
  | run st len rev d g =>
      cases y with
      | lit s => exact hy.elim
      | run st' len' rev' d' g' => exact ⟨rfl, rfl⟩

end CutReads

/-- The segments of a read cap of one side of runs are runs. -/
theorem isRun_capReads {segs : List (ReadSeg R)} (h : ∀ x ∈ segs, x.IsRun) : ∀ x ∈ capReads segs, x.IsRun := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · simp only [revSegs, List.mem_reverse, List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    cases y with
    | lit s => exact (h _ hy).elim
    | run st len rev d g => exact trivial
  · exact h x hx

end Palindromes

/-! ## The two slices of the word of a cup -/

section CupSlices

variable {L : ExactFieldPresentation} {R : RecordDatum L} {rail : Letter → Bool} {p : MacroState}

/-- The reference of a run of a word of an owner read with equal order and dual flags. -/
theorem CutReads.refs_segSel_wordRun (c : CutReads R) (vi : ℕ) (r : Recipe) (w n : ℕ) (b d : Bool) :
    (c.segSel (wordRun rail p vi r w n b d d)).refs =
      [((c.runEntry (wordStart rail p vi r w b, Expr.retBefore p.1.1 rail r w n - Expr.retBefore p.1.1 rail r w 0)).1,
        c.termAddr .one, !d)] := by
  cases d <;> rfl

/-- The node of a run of a word of an owner read with equal order and dual flags is the node of the values of its
slice. -/
theorem CutReads.runKey_wordRun_fst (c : CutReads R) (vi : ℕ) (r : Recipe) (w n : ℕ) (b d : Bool) :
    (c.runKey (wordRun rail p vi r w n b d d)).1 = (c.runEntry (wordStart rail p vi r w b,
      Expr.retBefore p.1.1 rail r w n - Expr.retBefore p.1.1 rail r w 0)).1 := by
  cases d <;> rfl

/-- **A run of the first letters of a word of an owner, all off the rails, reads the values at their ends**
(Lemma 14.34). -/
theorem slice_wordRun_vals {G : Type} {v : CEnd → CutValG G} {vals : List (CutValG G)}
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) (b : Bool) :
    ∀ n ≤ (p.1.1.word w).length, (∀ j < n, rail (Expr.letterOf p.1.1 (w, j)) = false) →
      (vals.drop (wordStart rail p vi r w b)).take
          (Expr.retBefore p.1.1 rail r w n - Expr.retBefore p.1.1 rail r w 0) =
        (List.range n).map fun j => v (.own (w, j) b) := by
  intro n
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
      intro hn hoff
      have hj : n < (p.1.1.word w).length := by omega
      have hrl : rail (Expr.letterOf p.1.1 (w, n)) = false := hoff n (Nat.lt_succ_self n)
      have hmono := Expr.retBefore_mono (ws := p.1.1) (rail := rail) r w (Nat.zero_le n)
      have hsucc := Expr.retBefore_succ (ws := p.1.1) (rail := rail) r hj hrl
      have hin : CEnd.own (w, n) b ∈ endsOf rail p := (own_mem_endsOf_iff hvi hr hw hj b).mpr hrl
      have hcoord := cutCoord_own_word hnd hvi hr hw hj hrl b
      rw [hsucc, show Expr.retBefore p.1.1 rail r w n + 1 - Expr.retBefore p.1.1 rail r w 0 =
        (Expr.retBefore p.1.1 rail r w n - Expr.retBefore p.1.1 rail r w 0) + 1 by omega, List.take_add_one,
        ih (by omega) fun j hj' => hoff j (by omega), List.getElem?_drop, ← hcoord, hvals _ hin, List.range_succ,
        List.map_append]
      rfl

variable {K : Type} [Field K] [StarRing K] {X : CompressedExpansion R.signature} {NT : NodeTables R.signature}
  {T : ReplayTable K} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **At a solution of the cut graph, the two runs of the word of a cup of an owner off the rails read one list of
values** (Lemma 14.34), in any group: no cut lies on the word of a cup. -/
theorem slices_cup {G : Type} [Group G] {leaf : ℕ → G} {v : CEnd → CutValG G}
    (hv : PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v) {vals : List (CutValG G)}
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : Expr.cup w ∈ leavesOf r)
    (hoff : ∀ j < (p.1.1.word w).length, rail (Expr.letterOf p.1.1 (w, j)) = false) :
    (vals.drop (wordStart rail p vi r w true)).take
        (Expr.retBefore p.1.1 rail r w (p.1.1.word w).length - Expr.retBefore p.1.1 rail r w 0) =
      (vals.drop (wordStart rail p vi r w false)).take
        (Expr.retBefore p.1.1 rail r w (p.1.1.word w).length - Expr.retBefore p.1.1 rail r w 0) := by
  have hwa : w ∈ r.addresses := addresses_of_mem_leavesOf hw w (by simp [Expr.addresses])
  rw [slice_wordRun_vals hvals hnd hvi hr hwa true _ le_rfl hoff,
    slice_wordRun_vals hvals hnd hvi hr hwa false _ le_rfl hoff]
  exact List.map_congr_left fun j hj => pathSol_cup_ends hnd hv hvi hr hw (List.mem_range.mp hj) false

end CupSlices

/-- **The two slices of the word of every cup of an owner off the rails read one list of values**, wherever the cup
reads them: the run at the ends `true` and the run at the ends `false`, each read forward under its member, through
the values `dv` of the group words. -/
def OwnerCupSlices {L : ExactFieldPresentation} {R : RecordDatum L} (c : CutReads R) (Dd : ReplayDeco)
    (rail : Letter → Bool) (p : MacroState) {G : Type} [Group G] (dv : ℕ → G) : Prop :=
  ∀ (vi : ℕ) (r : Recipe) (w : ℕ), (vertexAt p vi).1 = .inr r → Expr.cup w ∈ leavesOf r →
    (∀ j < (p.1.1.word w).length, rail (Expr.letterOf p.1.1 (w, j)) = false) →
    wordRun rail p vi r w (Dd.segsAt p (Dd.raOf p w)).length true false false ∈ c.segs →
    wordRun rail p vi r w (Dd.segsAt p (Dd.raOf p w)).length false true true ∈ c.segs →
      refValues c.trans.1 dv (c.segSel (wordRun rail p vi r w (Dd.segsAt p (Dd.raOf p w)).length true false
          false)).refs =
        refValues c.trans.1 dv (c.segSel (wordRun rail p vi r w (Dd.segsAt p (Dd.raOf p w)).length false false
          false)).refs

/-! ## The pieces of the read caps and cups of the words of the owners -/

section PieceShapes

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (Dd : ReplayDeco) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool) (p : MacroState)

/-- **The pieces of the cap of a word of an owner off the rails** (Lemma 14.34): its dual reading, then its word, both
whole and carrying the parts `0` and `1`. -/
theorem capPieces_eq {w : ℕ} (hrw : railWord rail (portWordAt (Dd.words p) (Dd.raOf p w, false)) = false) :
    numberPieces 0 (((passPieces X NT Dd hpos transportLabel coreOf rail p (.cap w) 0).lookup
        (4 * (Dd.cutsAt p w).length)).getD []) =
      [.inr (Dd.raOf p w, false, 0, (Dd.segsAt p (Dd.raOf p w)).length, some 0),
        .inr (Dd.raOf p w, true, 0, (Dd.segsAt p (Dd.raOf p w)).length, some 1)] := by
  simp [passPieces, hrw, numberPieces]

/-- **The pieces of the cup of a word of an owner** (Lemma 14.34): its word, then its dual reading, both whole and
carrying the parts `0` and `1`. -/
theorem cupPieces_eq {w : ℕ} :
    numberPieces 0 (((passPieces X NT Dd hpos transportLabel coreOf rail p (.cup w) 0).lookup 0).getD []) =
      [.inr (Dd.raOf p w, true, 0, (Dd.segsAt p (Dd.raOf p w)).length, some 0),
        .inr (Dd.raOf p w, false, 0, (Dd.segsAt p (Dd.raOf p w)).length, some 1)] := by
  simp [passPieces, numberPieces]

end PieceShapes

/-! ## The facts at the cap and cup word nodes -/

section NodeFacts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

/-- The standalone nodes of the positions with sharing are the nodes of the value word. -/
theorem CutReads.extra_build (c : CutReads R) : c.build.extra = c.trans.1 := rfl

/-- The address of a word of the compiled expression lies in its program. -/
theorem raOf_lt_prog (a : ℕ) :
    (termDeco NT listOne tsrc rail p).raOf p a < ((termDeco NT listOne tsrc rail p).prog p).length := by
  obtain ⟨extra, he⟩ := compressDeco_derived_ext (fun _ => terminalDatum listOne tsrc rail NT p) p
  have h := derivedRa_lt_derivedProg (fun _ => terminalDatum listOne tsrc rail NT p) p a
  show derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p a <
    (compressDeco (derivedProg fun _ => terminalDatum listOne tsrc rail NT p) wrapperAddr p).length
  rw [he]
  simp only [List.length_append, List.length_singleton]
  omega

/-- The address of the ribbon of a port of the compiled expression lies in its program. -/
theorem addrOf_lt_prog (e : ℕ) :
    (termDeco NT listOne tsrc rail p).addrOf p e < ((termDeco NT listOne tsrc rail p).prog p).length := by
  obtain ⟨extra, he⟩ := compressDeco_derived_ext (fun _ => terminalDatum listOne tsrc rail NT p) p
  have h := wrapperAddr_lt_derivedProg (fun _ => terminalDatum listOne tsrc rail NT p) p e
  show wrapperAddr p e <
    (compressDeco (derivedProg fun _ => terminalDatum listOne tsrc rail NT p) wrapperAddr p).length
  rw [he]
  simp only [List.length_append, List.length_singleton]
  omega

/-- **The port words of the program with the standalone nodes after it**, at an address of the program: the decorated
word in the other orientation, erased. -/
theorem portWordAt_compactProg (S : SharedPositions R) (P : DecoProgram) {i : ℕ} (hi : i < P.length) (b : Bool) :
    portWordAt (eraseDecorated (compactProg S P)) (i, b) = (decoWordAt P i (!b)).map Prod.fst := by
  rw [show portWordAt (eraseDecorated (compactProg S P)) (i, b) = pw (eraseDecorated (compactProg S P)) i b from rfl,
    pw_eraseDecorated]
  simp only [decoWordAt, compactProg, DecoProgram.word_append P _ hi]

/-- **The word of the program with the standalone nodes at the address of a word of an owner** carries the letters of
the word. -/
theorem word_compactProg_owner (S : SharedPositions R) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) :
    ((compactProg S ((termDeco NT listOne tsrc rail p).prog p)).word
      ((termDeco NT listOne tsrc rail p).raOf p w)).map Prod.fst = p.1.1.word w := by
  rw [compactProg, DecoProgram.word_append _ _ (raOf_lt_prog NT listOne tsrc rail p w)]
  exact word_raOf_owner NT listOne tsrc rail p hv hr hw

/-- **The port word of a word of an owner** over the program with the standalone nodes is the word. -/
theorem portWordAt_owner (S : SharedPositions R) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) :
    portWordAt (eraseDecorated (compactProg S ((termDeco NT listOne tsrc rail p).prog p)))
      ((termDeco NT listOne tsrc rail p).raOf p w, false) = p.1.1.word w := by
  rw [portWordAt_compactProg S _ (raOf_lt_prog NT listOne tsrc rail p w)]
  exact word_raOf_owner NT listOne tsrc rail p hv hr hw

include T in
/-- **The pieces of the key of a rotation or a ribbon carry no rail** over the program with the standalone nodes. -/
theorem pieceHasRail_portKey
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) (S : SharedPositions R) {o : KeyOrigin}
    (ho : ∀ v k, o ≠ .word v k) :
    (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).any
      (pieceHasRail (compactProg S ((termDeco NT listOne tsrc rail p).prog p)) rail) = false := by
  rw [List.any_eq_false]
  intro x hx
  rw [pieceHasRail_compactProg S _ rail (originPieces_fits X NT T carries tableSrc stripL hpos transportLabel coreOf
    chartL listOne tsrc rail p hB hRl hpr o x hx), pieceHasRail_portOrigin X NT carries tableSrc stripL hpos
      transportLabel coreOf chartL listOne tsrc rail p hB hRl hpr ho x hx]
  exact Bool.false_ne_true

/-- **The value of the positions with sharing at a key** is the join of the terms of the segments of its origin. -/
theorem buildKey_eq (TP : TablePieces listOne tsrc) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ))
    (J : List (DecoSel R ℕ) → DecoSel R ℕ)
    (hbuild : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).BuildJoins J)
    {off : ℕ} {o : KeyOrigin}
    (hk : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some o) :
    ((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).build.turns.lookup off).getD (.lit []) =
      J ((originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).map (cutReadsOf X NT T
        (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).segSel) := by
  have hkeys : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).keys.lookup off = some (originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p
        o) := by
    show ((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map fun t =>
      (t.1, originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p t.2)).lookup off = _
    rw [lookup_map_snd, hk, Option.map_some]
  rw [hbuild off, hkeys, Option.map_some, Option.getD_some]

/-- **The value at a key reading runs only is a term along one path**, the join keeping terms along one path. -/
theorem pathTerm_buildKey (TP : TablePieces listOne tsrc) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ))
    (J : List (DecoSel R ℕ) → DecoSel R ℕ) (hJP : ∀ l, (∀ x ∈ l, PathTerm x) → PathTerm (J l))
    (hbuild : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).BuildJoins J)
    {off : ℕ} {o : KeyOrigin}
    (hk : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some o)
    (hruns : ∀ x ∈ originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o, x.IsRun) :
    PathTerm (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).build.turns.lookup off).getD (.lit [])) := by
  rw [buildKey_eq X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hbuild hk]
  refine hJP _ fun x hx => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  rw [CutReads.segSel_of_isRun _ (hruns s hs)]
  exact trivial

/-- **The word of a cup of an owner whose key carries no rail is off the rails** (Lemma 14.22): the pieces of the key
are the whole word and its dual reading. -/
theorem cupOff_of_free
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (S : SharedPositions R) {v : ℕ} {r : Recipe} {w : ℕ} (hr : (vertexAt p v).1 = .inr r)
    (hw : Expr.cup w ∈ leavesOf r) {o : KeyOrigin}
    (hpieces : originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o =
      numberPieces 0 (((passPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p (.cup w)
        0).lookup 0).getD []))
    (hfree : (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).any
      (pieceHasRail (compactProg S ((termDeco NT listOne tsrc rail p).prog p)) rail) = false) :
    ∀ j < (p.1.1.word w).length, rail (Expr.letterOf p.1.1 (w, j)) = false := by
  have hvi := lt_of_vertexAt_inr hr
  have hwa : w ∈ r.addresses := addresses_of_mem_leavesOf hw w (by simp [Expr.addresses])
  have hword := word_compactProg_owner NT listOne tsrc rail p S hvi hr hwa
  have hlen := len_compactProg_raOf X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hvi
    hr hwa S
  rw [hpieces, cupPieces_eq X NT _ hpos transportLabel coreOf rail p] at hfree
  simp only [List.any_cons, List.any_nil, pieceHasRail, Bool.or_false, Bool.or_eq_false_iff] at hfree
  have h0 := hfree.1
  unfold railIn at h0
  rw [List.drop_zero, Nat.sub_zero, ← hlen, List.any_eq_false] at h0
  have hall : ∀ t ∈ (compactProg S ((termDeco NT listOne tsrc rail p).prog p)).word
      ((termDeco NT listOne tsrc rail p).raOf p w), rail t.1 = false := by
    intro t ht
    have h := h0 t (by rw [List.take_of_length_le (length_decoWordAt _ _ _).le]; exact ht)
    simpa using h
  intro j hj
  rw [Expr.letterOf_eq hj]
  have hm : (p.1.1.word w)[j] ∈ ((compactProg S ((termDeco NT listOne tsrc rail p).prog p)).word
      ((termDeco NT listOne tsrc rail p).raOf p w)).map Prod.fst := by
    rw [hword]
    exact List.getElem_mem hj
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact hall t ht

include T hpos in
/-- **The node of a run of a word of an owner off the rails** has the letters of the word in number. -/
theorem len_runKey_owner
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) {v : ℕ} {r : Recipe} {w : ℕ}
    (hr : (vertexAt p v).1 = .inr r) (hw : w ∈ r.addresses)
    (hoff : ∀ j < (p.1.1.word w).length, rail (Expr.letterOf p.1.1 (w, j)) = false) {b rev d : Bool}
    (hm : wordRun rail p v r w ((termDeco NT listOne tsrc rail p).segsAt p
      ((termDeco NT listOne tsrc rail p).raOf p w)).length b rev d ∈ (cutReadsOf X NT T
        (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).segs) :
    (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).trans.1.len ((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
          tsrc p TP ss rd).runKey (wordRun rail p v r w ((termDeco NT listOne tsrc rail p).segsAt p
            ((termDeco NT listOne tsrc rail p).raOf p w)).length b rev d)).1 =
      (p.1.1.word w).length := by
  have hroot := root_cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
    TP (ss := ss) (rd := rd)
  obtain ⟨u, hvals, hlet⟩ := exists_vals_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
    listOne tsrc rail p hB hC hE hF hRl hpr hseg TP hss hrd (fun _ => 1)
  have hvi := lt_of_vertexAt_inr hr
  have hword := word_raOf_owner NT listOne tsrc rail p hvi hr hw
  have hnw := hseg v hvi r hr w hw
  have h : (segWord (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
      TP ss rd).trans.1 [(cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
        tsrc p TP ss rd).runKey (wordRun rail p v r w ((termDeco NT listOne tsrc rail p).segsAt p
          ((termDeco NT listOne tsrc rail p).raOf p w)).length b rev d)]).length = (p.1.1.word w).length := by
    rw [CutReads.segWord_runKey_single _ hroot hm trivial (fun _ => 1), hnw]
    exact length_valLetters_wordRun hvals hlet hB.segs.nodup hvi hr hw hword hoff b rev d
  rw [length_segWord] at h
  simpa using h

/-- The value of the positions with sharing off the keys is the empty word. -/
theorem pathTerm_buildKey_none (TP : TablePieces listOne tsrc) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ))
    (J : List (DecoSel R ℕ) → DecoSel R ℕ)
    (hbuild : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).BuildJoins J)
    {off : ℕ}
    (hk : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      none) :
    PathTerm (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).build.turns.lookup off).getD (.lit [])) := by
  have hkeys : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).keys.lookup off = none := by
    show ((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map fun t =>
      (t.1, originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p t.2)).lookup off = _
    rw [lookup_map_snd, hk]
    rfl
  rw [hbuild off, hkeys]
  exact rfl

/-- **The values at the read caps are terms along one path** (Lemma 14.34): at every cap word node of the compiled
expression the value of the positions with sharing is a term along one path, the join keeping terms along one path. -/
theorem capKey_pathTerm (TP : TablePieces listOne tsrc) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ))
    (J : List (DecoSel R ℕ) → DecoSel R ℕ) (hJP : ∀ l, (∀ x ∈ l, PathTerm x) → PathTerm (J l))
    (hbuild : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).BuildJoins J)
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false) {off : ℕ} {q : ℕ × Bool}
    (hJn : WordNodeAt (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).1 off
      (.cap q)) :
    PathTerm (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).build.turns.lookup off).getD (.lit [])) := by
  have hcase := capKey_finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p hcoupon hJn
  rcases hcase with ⟨v, r, w, hr, hw, rfl, ⟨-, hnone⟩ | ⟨hrw, k, hk, -, hsegs⟩⟩ | ⟨q', P, -, -, hk⟩ |
      ⟨q', P₀, P₁, -, -, -, hk⟩
  · exact pathTerm_buildKey_none X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hbuild hnone
  · refine pathTerm_buildKey X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hJP hbuild hk ?_
    rw [hsegs, capWordRuns_eq X NT _ hpos transportLabel coreOf rail p v r hrw]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> exact trivial
  · refine pathTerm_buildKey X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hJP hbuild hk ?_
    rw [show originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p (.rotCap q' P) =
      capReads (portSegs rail p q' false P) from rotReads_eq_capReads rail p q' P]
    exact isRun_capReads (isRun_portSegs rail p q' false P)
  · refine pathTerm_buildKey X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hJP hbuild hk ?_
    intro x hx
    have hx' : x ∈ portSegs rail p (q'.1, !q'.2) false P₀ ++ portSegs rail p q' false P₁ := hx
    exact (List.mem_append.mp hx').elim (isRun_portSegs rail p _ false P₀ x) (isRun_portSegs rail p _ false P₁ x)

include T in
/-- **The read caps with a rail** (Lemmas 14.22 and 14.23): at every cap word node of the compiled expression whose key
carries a rail, the pieces of the key are the two whole readings of the port word, its own orientation first. -/
theorem capRail_origins
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) (S : SharedPositions R)
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false) {off : ℕ} {q : ℕ × Bool}
    (hJn : WordNodeAt (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).1 off
      (.cap q))
    (hany : ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup
        off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD
          []).any (pieceHasRail (compactProg S ((termDeco NT listOne tsrc rail p).prog p)) rail) = true) :
    ∃ p₀ p₁ : Option ℕ,
      (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off).map
          (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD [] =
        [.inr (q.1, q.2, 0, (compactProg S ((termDeco NT listOne tsrc rail p).prog p)).len q.1, p₀),
          .inr (q.1, !q.2, 0, (compactProg S ((termDeco NT listOne tsrc rail p).prog p)).len q.1, p₁)] := by
  have hcase := capKey_finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p hcoupon hJn
  rcases hcase with
    ⟨v, r, w, hr, hw, rfl, ⟨-, hnone⟩ | ⟨hrw, k, hk, hpieces, -⟩⟩ | ⟨q', P, -, -, hk⟩ | ⟨q', P₀, P₁, -, -, -, hk⟩
  · rw [hnone] at hany
    exact absurd hany (by simp)
  · have hvi := lt_of_vertexAt_inr hr
    have hwa : w ∈ r.addresses := addresses_of_mem_leavesOf hw w (by simp [Expr.addresses])
    refine ⟨some 0, some 1, ?_⟩
    simp only [hk, Option.map_some, Option.getD_some, hpieces,
      capPieces_eq X NT _ hpos transportLabel coreOf rail p hrw,
      len_compactProg_raOf X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hvi hr hwa
        S, Bool.not_false]
  · rw [hk, Option.map_some, Option.getD_some, pieceHasRail_portKey X NT T carries tableSrc stripL hpos transportLabel
      coreOf chartL listOne tsrc rail p hB hRl hpr S fun _ _ h => KeyOrigin.noConfusion h] at hany
    exact absurd hany Bool.false_ne_true
  · rw [hk, Option.map_some, Option.getD_some, pieceHasRail_portKey X NT T carries tableSrc stripL hpos transportLabel
      coreOf chartL listOne tsrc rail p hB hRl hpr S fun _ _ h => KeyOrigin.noConfusion h] at hany
    exact absurd hany Bool.false_ne_true

include T hpos in
/-- **The keys of the read cups without rails spell their port words** (Lemmas 14.22, 14.23 and 14.37): at every cup
word node of the compiled expression whose key carries no rail, the keys of the value of the positions with sharing at
the letter midpoint of the read cup spell the port word, the values of the keys being the joins `J` of the terms of
their segments. -/
theorem cupMidSpell
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) (J : List (DecoSel R ℕ) → DecoSel R ℕ)
    (hJ : ∀ l, (J l).refs = l.flatMap DecoSel.refs)
    (hbuild : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).BuildJoins J)
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false) {off : ℕ} {q : ℕ × Bool}
    (hJn : WordNodeAt (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).1 off
      (.cup q))
    (hfree : ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup
        off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD
          []).any (pieceHasRail (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel
            coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail) = false) :
    segWord (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).build.extra (cupMidKeys (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
          rail listOne tsrc p TP ss rd).build.extra.len (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build.turns.lookup off).getD (.lit []))) =
      portWordAt (eraseDecorated (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))) q := by
  simp only [CutReads.extra_build]
  have hcase := cupKey_finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p hcoupon hJn
  rcases hcase with ⟨v, r, w, hr, hw, rfl, k, hk, hpieces, hsegs⟩ | ⟨q', P, rfl, ⟨vk, hq⟩, hk⟩
  · have hvi := lt_of_vertexAt_inr hr
    have hwa : w ∈ r.addresses := addresses_of_mem_leavesOf hw w (by simp [Expr.addresses])
    rw [hk, Option.map_some, Option.getD_some] at hfree
    have hoff := cupOff_of_free X NT carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB _
      hr hw hpieces hfree
    rw [portWordAt_owner NT listOne tsrc rail p _ hvi hr hwa]
    exact cupMid_owner X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hC hE hF
      hRl hpr hseg TP hss hrd J hJ hbuild hk hr hw hsegs hoff
  · rw [show (((portAt ((termDeco NT listOne tsrc rail p).addrOf p) q').1,
        !(portAt ((termDeco NT listOne tsrc rail p).addrOf p) q').2) : ℕ × Bool) =
        ((termDeco NT listOne tsrc rail p).addrOf p q'.1, !q'.2) from rfl,
      portWordAt_compactProg _ _ (addrOf_lt_prog NT listOne tsrc rail p q'.1), Bool.not_not]
    exact cupMid_rot X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hC hE hF
      hRl hpr hseg TP hss hrd J hJ hbuild hq hk

/-- **The values at the read cups are terms along one path** (Lemma 14.34): at every cup word node of the compiled
expression the value of the positions with sharing is a term along one path, the join keeping terms along one path. -/
theorem cupKey_pathTerm (TP : TablePieces listOne tsrc) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ))
    (J : List (DecoSel R ℕ) → DecoSel R ℕ) (hJP : ∀ l, (∀ x ∈ l, PathTerm x) → PathTerm (J l))
    (hbuild : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).BuildJoins J)
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false) {off : ℕ} {q : ℕ × Bool}
    (hJn : WordNodeAt (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).1 off
      (.cup q)) :
    PathTerm (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).build.turns.lookup off).getD (.lit [])) := by
  have hcase := cupKey_finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p hcoupon hJn
  rcases hcase with ⟨v, r, w, hr, hw, -, k, hk, -, hsegs⟩ | ⟨q', P, -, -, hk⟩
  · refine pathTerm_buildKey X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hJP hbuild hk ?_
    rw [hsegs, cupWordRuns_eq X NT hpos transportLabel coreOf rail p _ v r]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> exact trivial
  · refine pathTerm_buildKey X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hJP hbuild hk ?_
    rw [show originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p (.rotCup q' P) =
      capReads (portSegs rail p q' false P) from rotReads_eq_capReads rail p q' P]
    exact isRun_capReads (isRun_portSegs rail p q' false P)

include T in
/-- **The read cups with a rail** (Lemmas 14.22, 14.23 and 14.37): at every cup word node of the
compiled expression whose
key carries a rail, the cup is the cup of a word of an owner, the pieces of its key are the port word, then its dual
reading, both whole, and the parts they carry are references under one member in the value of the positions with
sharing. -/
theorem cupRail_origins
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) (TP : TablePieces listOne tsrc) (ss : List CEnd)
    (rd : ℕ → ℕ → List (ℕ × ℕ)) (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false) {off : ℕ}
    {q : ℕ × Bool}
    (hJn : WordNodeAt (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).1 off
      (.cup q))
    (hany : ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup
        off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD
          []).any (pieceHasRail (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel
            coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail) = true) :
    ∃ p₀ p₁ : Option ℕ,
      (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off).map
          (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD [] =
        [.inr (q.1, !q.2, 0, (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel
            coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)).len q.1, p₀),
          .inr (q.1, q.2, 0, (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel
            coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)).len q.1, p₁)] ∧
        p₀.bind (leafMember (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          listOne tsrc p TP ss rd).build.turns.lookup off).getD (.lit []))) =
          p₁.bind (leafMember (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
            listOne tsrc p TP ss rd).build.turns.lookup off).getD (.lit []))) := by
  set c := cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd
    with hc
  have hcase := cupKey_finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p hcoupon hJn
  rcases hcase with
    ⟨v, r, w, hr, hw, rfl, k, hk, hpieces, hsegs⟩ | ⟨q', P, -, -, hk⟩
  · have hvi := lt_of_vertexAt_inr hr
    have hwa : w ∈ r.addresses := addresses_of_mem_leavesOf hw w (by simp [Expr.addresses])
    refine ⟨some 0, some 1, ?_, ?_⟩
    · simp only [hk, Option.map_some, Option.getD_some, hpieces, cupPieces_eq X NT _ hpos transportLabel coreOf rail p,
        len_compactProg_raOf X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hvi hr hwa
          c.build, Bool.not_false]
    · show leafMember _ 0 = leafMember _ 1
      rw [buildKey_eq X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd joinSels c.buildJoins_joinSels hk,
        hsegs, cupWordRuns_eq X NT hpos transportLabel coreOf rail p _ v r]
      obtain ⟨h0, h1⟩ := c.leafMember_joinSels_pair (isRun_wordRun rail p v r w _ true false false)
        (isRun_wordRun rail p v r w _ false true true)
      rw [h0, h1]
      rfl
  · rw [hk, Option.map_some, Option.getD_some, pieceHasRail_portKey X NT T carries tableSrc stripL hpos transportLabel
      coreOf chartL listOne tsrc rail p hB hRl hpr c.build fun _ _ h => KeyOrigin.noConfusion h] at hany
    exact absurd hany Bool.false_ne_true

include T hpos in
/-- **At an assignment of the leaves in any group with a solution of the cut graph read by its values, the two slices
of the word of every cup of an owner off the rails read one list of values** (Lemma 14.34): no cut lies on the word of a
cup. -/
theorem ownerCupSlices
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    {G : Type} [Group G] (leaf : ℕ → G)
    (hvG : ∃ v, PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf
      v ∧ ∀ e ∈ endsOf rail p, ((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).vals leaf)[cutCoord rail p e false]? = some (v e)) :
    OwnerCupSlices (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
      TP ss rd) (termDeco NT listOne tsrc rail p) rail p (groupWordValue (cutReadsOf X NT T
        (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build.words
          leaf) := by
  set c := cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd
    with hc
  intro vi r w hr hw hoff hx hy
  obtain ⟨v, hv, hvals⟩ := hvG
  have hroot := root_cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
    TP (ss := ss) (rd := rd)
  have hvi := lt_of_vertexAt_inr hr
  have hwa : w ∈ r.addresses := addresses_of_mem_leavesOf hw w (by simp [Expr.addresses])
  have hnw := hseg vi hvi r hr w hwa
  rw [hnw] at hx hy ⊢
  have hkt : (wordStart rail p vi r w true, Expr.retBefore p.1.1 rail r w (p.1.1.word w).length -
      Expr.retBefore p.1.1 rail r w 0) ∈ c.runKeys := List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨_, hx, rfl⟩)
  have hkf : (wordStart rail p vi r w false, Expr.retBefore p.1.1 rail r w (p.1.1.word w).length -
      Expr.retBefore p.1.1 rail r w 0) ∈ c.runKeys := List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨_, hy, rfl⟩)
  rw [c.refs_segSel_wordRun, c.refs_segSel_wordRun, Bool.not_false, refValues_true_eq, refValues_true_eq,
    show groupWordValue c.build.words leaf = groupWordValue c.members.1 leaf from rfl,
    (c.runEntry_spec hroot hkt leaf).1, (c.runEntry_spec hroot hkf leaf).1]
  dsimp only
  rw [slices_cup hv hvals hB.segs.nodup hvi hr hw hoff]

include T hpos in
/-- **The palindromes at the read cups without rails** (Lemmas 14.34 and 14.37): at every cup word node of the compiled
expression whose key carries no rail, the value of the positions with sharing and its normalized read cup read one
list of values of decorated letters, in a group `G` at every assignment `leaf` of the leaves with `HasSol leaf`,
whenever under `HasSol` the two slices of the words of the cups of the owners read one list of values; the read cups
of the rotations read their port runs, then the same in the reverse order and the other orientations, at every
assignment. -/
theorem cupMidPalindrome
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) (J : List (DecoSel R ℕ) → DecoSel R ℕ)
    (hJ : ∀ l, (J l).refs = l.flatMap DecoSel.refs) (hJP : ∀ l, (∀ x ∈ l, PathTerm x) → PathTerm (J l))
    (hbuild : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).BuildJoins J)
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false) {off : ℕ} {q : ℕ × Bool}
    (hJn : WordNodeAt (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).1 off
      (.cup q))
    (hfree : ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup
        off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD
          []).any (pieceHasRail (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel
            coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail) = false)
    {G : Type} [Group G] (HasSol : (ℕ → G) → Prop)
    (hslices : ∀ leaf, HasSol leaf → OwnerCupSlices (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
      transportLabel coreOf rail listOne tsrc p TP ss rd) (termDeco NT listOne tsrc rail p) rail p
        (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
          tsrc p TP ss rd).build.words leaf))
    (leaf : ℕ → G) (hsol : HasSol leaf) :
    (expandM (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).build.extra ((cupNorm (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          listOne tsrc p TP ss rd).build.extra.len (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build.turns.lookup off).getD (.lit []))).map
              (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
                listOne tsrc p TP ss rd).build.words leaf))).map (letterValue (groupWordValue (cutReadsOf X NT T
                  (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
                    rd).build.words leaf)) =
      (expandM (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP
          ss rd).build.extra ((((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
            listOne tsrc p TP ss rd).build.turns.lookup off).getD (.lit [])).map (groupWordValue (cutReadsOf X NT T
              (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
                rd).build.words leaf))).map (letterValue (groupWordValue (cutReadsOf X NT T
                  (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
                    rd).build.words leaf)) := by
  set c := cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd
    with hc
  have hcase := cupKey_finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p hcoupon hJn
  rcases hcase with
    ⟨v, r, w, hr, hw, rfl, k, hk, hpieces, hsegs⟩ | ⟨q', P, rfl, -, hk⟩
  · have hwa : w ∈ r.addresses := addresses_of_mem_leavesOf hw w (by simp [Expr.addresses])
    rw [hk, Option.map_some, Option.getD_some] at hfree
    have hoff := cupOff_of_free X NT carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
      c.build hr hw hpieces hfree
    have hmem := originSegs_mem_segs X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd hk
    rw [hsegs, cupWordRuns_eq X NT hpos transportLabel coreOf rail p _ v r] at hmem
    have hx := hmem _ List.mem_cons_self
    have hy := hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hP := pathTerm_buildKey X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hJP hbuild hk (by
      rw [hsegs, cupWordRuns_eq X NT hpos transportLabel coreOf rail p _ v r]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl) <;> exact trivial)
    have hσ := refs_buildKey X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hJ hbuild hk
    rw [hsegs, cupWordRuns_eq X NT hpos transportLabel coreOf rail p _ v r] at hσ
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hσ
    rw [c.refs_segSel_wordRun, c.refs_segSel_wordRun] at hσ
    simp only [Bool.not_false, Bool.not_true, List.cons_append, List.nil_append] at hσ
    have hl₁ := len_runKey_owner X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
      hC hE hF hRl hpr hseg TP hss hrd hr hwa hoff hx
    have hl₂ := len_runKey_owner X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
      hC hE hF hRl hpr hseg TP hss hrd hr hwa hoff hy
    rw [c.runKey_wordRun_fst] at hl₁
    rw [c.runKey_wordRun_fst] at hl₂
    have hsl := hslices leaf hsol v r w hr hw hoff hx hy
    rw [c.refs_segSel_wordRun, c.refs_segSel_wordRun, Bool.not_false] at hsl
    exact palindrome_twoRefs c.trans.1 _ hP hσ (hl₁.trans hl₂.symm) hsl
  · have hP := pathTerm_buildKey X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hJP hbuild hk (by
      rw [show originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p (.rotCup q' P) =
        capReads (portSegs rail p q' false P) from rotReads_eq_capReads rail p q' P]
      exact isRun_capReads (isRun_portSegs rail p q' false P))
    have hσ := refs_buildKey X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hJ hbuild hk
    rw [show originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p (.rotCup q' P) =
      capReads (portSegs rail p q' false P) from rotReads_eq_capReads rail p q' P] at hσ
    exact c.palindrome_capReads _ hP (isRun_portSegs rail p q' false P) hσ

include T hpos in
/-- **The palindromes at the read cups without rails, in any group** (Lemmas 14.34 and 14.37): `cupMidPalindrome` at an
assignment of the leaves with a solution of the cut graph read by its values, the slices by `ownerCupSlices`. -/
theorem cupMidPalindrome_sol
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) (J : List (DecoSel R ℕ) → DecoSel R ℕ)
    (hJ : ∀ l, (J l).refs = l.flatMap DecoSel.refs) (hJP : ∀ l, (∀ x ∈ l, PathTerm x) → PathTerm (J l))
    (hbuild : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).BuildJoins J)
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false) {off : ℕ} {q : ℕ × Bool}
    (hJn : WordNodeAt (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).1 off
      (.cup q))
    (hfree : ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup
        off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD
          []).any (pieceHasRail (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel
            coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail) = false)
    {G : Type} [Group G] (leaf : ℕ → G)
    (hsol : ∃ v, PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf
      v ∧ ∀ e ∈ endsOf rail p, ((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).vals leaf)[cutCoord rail p e false]? = some (v e)) :
    (expandM (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).build.extra ((cupNorm (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          listOne tsrc p TP ss rd).build.extra.len (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build.turns.lookup off).getD (.lit []))).map
              (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
                listOne tsrc p TP ss rd).build.words leaf))).map (letterValue (groupWordValue (cutReadsOf X NT T
                  (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
                    rd).build.words leaf)) =
      (expandM (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP
          ss rd).build.extra ((((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
            listOne tsrc p TP ss rd).build.turns.lookup off).getD (.lit [])).map (groupWordValue (cutReadsOf X NT T
              (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
                rd).build.words leaf))).map (letterValue (groupWordValue (cutReadsOf X NT T
                  (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
                    rd).build.words leaf)) :=
  cupMidPalindrome X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hC hE hF hRl
    hpr hseg TP hss hrd J hJ hJP hbuild hcoupon hJn hfree
    (fun leaf => ∃ v, PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
      leaf v ∧ ∀ e ∈ endsOf rail p, ((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
        rail listOne tsrc p TP ss rd).vals leaf)[cutCoord rail p e false]? = some (v e))
    (fun leaf h => ownerCupSlices X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
      hB hseg TP leaf h)
    leaf hsol

end NodeFacts

end CutGraph

end SymPlGH.Record.Direct
