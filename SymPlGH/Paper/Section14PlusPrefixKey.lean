module

public import SymPlGH.Paper.Section14PlusValueFold
public import SymPlGH.Complexity.Structured.FramedListDropLast

/-!
# The nodes of the expansion in prefix order, read off the key (Lemmas 14.36 and 14.37)

The key of a compressed expression (`localKey`) lists its tokens with children first. A stack machine whose stack
letters are lists of nodes turns it into the list of the nodes of the expansion in prefix order (`preN`): a leaf
pushes the nodes of its expansion, a letter of a selection extends the readers on top, a composite or a tensor product
joins the two lists on top behind its own node (`foldl_preStep`). It is a program (`preKeyP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr CToken CompressedExpansion portWordAt OExpr WordProgram Letter Word castSource
  readsOn)
open SymPlGH.Record.Direct.CompileProg (NB ifProgram ifProgram_run)
open SymPlGH.Complexity.TM2ThreadedListFold (IntermediateStateSizeBound)

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {S : CouponSignature n} (Ls : List Letter) (B trl N : ℕ) (X : CompressedExpansion S)

/-! ## The nodes of the expansions of the letters of a key -/

/-- The nodes of an expansion, if any. -/
def preO : Option (Σ u v, OExpr S u v) → List (NTok n S.coupons N)
  | some s => preN N s.2.2
  | none => []

/-- **The nodes pushed or appended for a letter of a key.** -/
def keyChunk : RTok n S.coupons Ls.length B → List (NTok n S.coupons N)
  | .occ k => [.coupon k]
  | .read a => [.read a, .rslot]
  | .table tr u v => preO N ((keyWordOf Ls B u).bind fun u' => (keyWordOf Ls B v).bind fun v' =>
      (X.table (if tr then trl else trl + 1) u' v').map fun e => ⟨_, _, e⟩)
  | .identity w => preO N ((keyWordOf Ls B w).map fun w' => ⟨_, _, Expr.id (w'.map X.letterOf)⟩)
  | .cup w => preO N ((keyWordOf Ls B w).bind fun w' => (X.cup w').map fun e => ⟨_, _, e⟩)
  | .cap w => preO N ((keyWordOf Ls B w).bind fun w' => (X.cap w').map fun e => ⟨_, _, e⟩)
  | .selTag => [idTok (S₀ := S) N []]
  | .letter a => [.tensor, .read a, .rslot, idTok (S₀ := S) N []]
  | .comp => [.comp]
  | .tensor => [.tensor]
  | .bad => []

/-- The kind of a letter of a key: a leaf, a letter of a selection, a composite or tensor product, or nothing. -/
def keyKind : RTok n S.coupons Ls.length B → Fin 4
  | .letter _ => 1
  | .comp => 2
  | .tensor => 2
  | .bad => 3
  | _ => 0

/-- **One step of the machine of the nodes.** -/
def preStep (st : List (List (NTok n S.coupons N))) (t : RTok n S.coupons Ls.length B) :
    List (List (NTok n S.coupons N)) :=
  match keyKind Ls B t with
  | 0 => keyChunk Ls B trl N X t :: st
  | 1 => ((st.getD 0 []).dropLast ++ keyChunk Ls B trl N X t) :: st.drop 1
  | 2 => (keyChunk Ls B trl N X t ++ (st.getD 1 [] ++ st.getD 0 [])) :: st.drop 2
  | _ => st

/-! ## The nodes of the readers of a selection -/

theorem preN_castSource {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    preN N (castSource h e) = preN N e := by
  subst h; rfl

theorem preN_readsOn_ne : ∀ ls : List (Fin n), preN N (readsOn (S := S) ls) ≠ []
  | [] => by simp [readsOn, preN]
  | a :: ls => by simp [readsOn, preN_castSource, preN]

theorem preN_readsOn_snoc : ∀ (ls : List (Fin n)) (a : Fin n),
    preN N (readsOn (S := S) (ls ++ [a])) =
      (preN N (readsOn (S := S) ls)).dropLast ++ [.tensor, .read a, .rslot, idTok (S₀ := S) N []]
  | [], a => by simp [readsOn, preN_castSource, preN]
  | b :: ls, a => by
      simp only [List.cons_append, readsOn, preN_castSource, preN, preN_readsOn_snoc ls a, List.nil_append]
      rw [List.dropLast_cons_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil (by simp),
        List.dropLast_cons_of_ne_nil (preN_readsOn_ne N ls)]
      simp

theorem foldl_preStep_letters (rest : List (RTok n S.coupons Ls.length B)) (st : List (List (NTok n S.coupons N))) :
    ∀ (ls' ls : List (Fin n)),
      ((ls'.map fun a => RTok.letter a) ++ rest).foldl (preStep Ls B trl N X) (preN N (readsOn (S := S) ls) :: st) =
        rest.foldl (preStep Ls B trl N X) (preN N (readsOn (S := S) (ls ++ ls')) :: st)
  | [], ls => by rw [List.map_nil, List.nil_append, List.append_nil]
  | a :: ls', ls => by
      rw [List.map_cons, List.cons_append, List.foldl_cons]
      have : preStep Ls B trl N X (preN N (readsOn (S := S) ls) :: st) (RTok.letter a) =
          preN N (readsOn (S := S) (ls ++ [a])) :: st := by
        simp [preStep, keyKind, keyChunk, preN_readsOn_snoc]
      rw [this, foldl_preStep_letters rest st ls' (ls ++ [a]), List.append_assoc, List.singleton_append]

/-- **The machine of the nodes reads the key of a compressed expression into the nodes of its expansion in prefix
order**, when every word of the expression has a code and the tables off the label `trl` are empty. -/
theorem foldl_preStep (htab : ∀ l u v, l ≠ trl → X.table l u v = none) (ws : WordProgram) :
    ∀ (c : CExpr S) (s : Σ u v, OExpr S u v) (p : List ℕ), CExpr.expandVars X ws c = some (s, p) →
      (∀ q ∈ cPorts c, (spellCode Ls B (portWordAt ws q)).isSome) →
      ∀ (rest : List (RTok n S.coupons Ls.length B)) (st : List (List (NTok n S.coupons N))),
        (localKey (S := S) Ls B trl ws c ++ rest).foldl (preStep Ls B trl N X) st =
          rest.foldl (preStep Ls B trl N X) (preN N s.2.2 :: st) := by
  intro c
  induction c with
  | occ k =>
      intro s p h _ rest st
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [localKey, CExpr.tokens, localTok, k.isLt, preStep, keyKind, keyChunk, preN]
  | read a =>
      intro s p h _ rest st
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [localKey, CExpr.tokens, localTok, a.isLt, preStep, keyKind, keyChunk, preN]
  | table l s₀ t₀ =>
      intro s p h hp rest st
      simp only [CExpr.expandVars] at h
      cases ht : X.table l (portWordAt ws s₀) (portWordAt ws t₀) with
      | none => rw [ht] at h; simp at h
      | some e =>
          rw [ht] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hl : l = trl := by
            by_contra hne
            rw [htab l _ _ hne] at ht
            simp at ht
          subst hl
          have h1 := wordOf_spellCode Ls B (hp s₀ (by simp [cPorts]))
          have h2 := wordOf_spellCode Ls B (hp t₀ (by simp [cPorts]))
          simp only [localKey, CExpr.tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.foldl_cons, localTok, portCode_wordCodes, decide_true]
          congr 1
          simp [preStep, keyKind, keyChunk, h1, h2, ht, preO]
  | identity w =>
      intro s p h hp rest st
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have h1 := wordOf_spellCode Ls B (hp w (by simp [cPorts]))
      simp only [localKey, CExpr.tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.foldl_cons, localTok, portCode_wordCodes]
      congr 1
      simp [preStep, keyKind, keyChunk, h1, preO, preN]
  | cup w =>
      intro s p h hp rest st
      simp only [CExpr.expandVars] at h
      cases ht : X.cup (portWordAt ws w) with
      | none => rw [ht] at h; simp at h
      | some e =>
          rw [ht] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have h1 := wordOf_spellCode Ls B (hp w (by simp [cPorts]))
          simp only [localKey, CExpr.tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.foldl_cons, localTok, portCode_wordCodes]
          congr 1
          simp [preStep, keyKind, keyChunk, h1, ht, preO]
  | cap w =>
      intro s p h hp rest st
      simp only [CExpr.expandVars] at h
      cases ht : X.cap (portWordAt ws w) with
      | none => rw [ht] at h; simp at h
      | some e =>
          rw [ht] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have h1 := wordOf_spellCode Ls B (hp w (by simp [cPorts]))
          simp only [localKey, CExpr.tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.foldl_cons, localTok, portCode_wordCodes]
          congr 1
          simp [preStep, keyKind, keyChunk, h1, ht, preO]
  | select ls =>
      intro s p h _ rest st
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have hmap : (localKey (S := S) Ls B trl ws (.select ls)) = RTok.selTag :: ls.map fun a => RTok.letter a := by
        simp only [localKey, CExpr.tokens, List.map_cons, List.map_map]
        congr 1
        refine List.map_congr_left fun a _ => ?_
        simp [localTok, CExpr.letterTok, a.isLt]
      rw [hmap, List.cons_append, List.foldl_cons]
      have : preStep Ls B trl N X st RTok.selTag = preN N (readsOn (S := S) []) :: st := by
        simp [preStep, keyKind, keyChunk, readsOn, preN]
      rw [this, foldl_preStep_letters Ls B trl N X rest st ls []]
      simp
  | comp f g ihf ihg =>
      intro s p h hp rest st
      simp only [CExpr.expandVars] at h
      cases hf : CExpr.expandVars X ws f with
      | none => rw [hf] at h; simp at h
      | some rf =>
          obtain ⟨⟨u, v, e⟩, pf⟩ := rf
          cases hg : CExpr.expandVars X ws g with
          | none => rw [hf, hg] at h; simp at h
          | some rg =>
              obtain ⟨⟨v', w, e'⟩, pg⟩ := rg
              rw [hf, hg] at h
              simp only at h
              split_ifs at h with hvv
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              have hk : localKey (S := S) Ls B trl ws (.comp f g) =
                  localKey (S := S) Ls B trl ws f ++ localKey (S := S) Ls B trl ws g ++ [RTok.comp] := by
                simp [localKey, CExpr.tokens, localTok]
              rw [hk, List.append_assoc, List.append_assoc, List.singleton_append,
                ihf _ _ hf (fun q hq => hp q (by simp [cPorts, hq])),
                ihg _ _ hg (fun q hq => hp q (by simp [cPorts, hq])), List.foldl_cons]
              congr 1
              simp [preStep, keyKind, keyChunk, preN, preN_castSource]
  | tensor f g ihf ihg =>
      intro s p h hp rest st
      simp only [CExpr.expandVars] at h
      cases hf : CExpr.expandVars X ws f with
      | none => rw [hf] at h; simp at h
      | some rf =>
          obtain ⟨⟨u, v, e⟩, pf⟩ := rf
          cases hg : CExpr.expandVars X ws g with
          | none => rw [hf, hg] at h; simp at h
          | some rg =>
              obtain ⟨⟨u', v', e'⟩, pg⟩ := rg
              rw [hf, hg] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              have hk : localKey (S := S) Ls B trl ws (.tensor f g) =
                  localKey (S := S) Ls B trl ws f ++ localKey (S := S) Ls B trl ws g ++ [RTok.tensor] := by
                simp [localKey, CExpr.tokens, localTok]
              rw [hk, List.append_assoc, List.append_assoc, List.singleton_append,
                ihf _ _ hf (fun q hq => hp q (by simp [cPorts, hq])),
                ihg _ _ hg (fun q hq => hp q (by simp [cPorts, hq])), List.foldl_cons]
              rfl

/-! ## The machine of the nodes as a program -/

/-- The bound of the nodes added by one step. -/
def chunkBound : ℕ := ∑ t : RTok n S.coupons Ls.length B, (keyChunk Ls B trl N X t).length

theorem chunk_le (t : RTok n S.coupons Ls.length B) : (keyChunk Ls B trl N X t).length ≤ chunkBound Ls B trl N X :=
  Finset.single_le_sum (f := fun t => (keyChunk Ls B trl N X t).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ t)

/-- The number of nodes on a stack. -/
def totNodes (st : List (List (NTok n S.coupons N))) : ℕ := (st.map List.length).sum

theorem getD_length_le (st : List (List (NTok n S.coupons N))) (i : ℕ) :
    (st.getD i []).length ≤ totNodes N st := by
  induction st generalizing i with
  | nil => simp
  | cons x st ih =>
      cases i with
      | zero => simp [totNodes]
      | succ i => have := ih i; simp only [List.getD_cons_succ, totNodes, List.map_cons, List.sum_cons] at this ⊢; omega

theorem totNodes_drop_add (st : List (List (NTok n S.coupons N))) :
    totNodes N (st.drop 1) + (st.getD 0 []).length = totNodes N st := by
  cases st <;> simp [totNodes]; omega

theorem totNodes_drop2_add (st : List (List (NTok n S.coupons N))) :
    totNodes N (st.drop 2) + (st.getD 0 []).length + (st.getD 1 []).length = totNodes N st := by
  rcases st with _ | ⟨x, _ | ⟨y, st⟩⟩ <;> simp [totNodes] <;> omega

theorem preStep_tot (st : List (List (NTok n S.coupons N))) (t : RTok n S.coupons Ls.length B) :
    totNodes N (preStep Ls B trl N X st t) ≤ totNodes N st + chunkBound Ls B trl N X ∧
      (preStep Ls B trl N X st t).length ≤ st.length + 1 := by
  have hc := chunk_le Ls B trl N X t
  unfold preStep
  split
  · simp only [totNodes, List.map_cons, List.sum_cons, List.length_cons] at hc ⊢
    omega
  · have h1 := totNodes_drop_add N st
    have h2 : ((st.getD 0 []).dropLast).length ≤ (st.getD 0 []).length := by simp
    simp only [totNodes, List.map_cons, List.sum_cons, List.length_cons, List.length_append, List.length_drop] at h1 ⊢
    omega
  · have h1 := totNodes_drop2_add N st
    simp only [totNodes, List.map_cons, List.sum_cons, List.length_cons, List.length_append, List.length_drop] at h1 ⊢
    omega
  · omega

/-- The encodings of the stack of the machine of the nodes. -/
abbrev nodeListBits : BitEncoding (List (NTok n S.coupons N)) := listBitEncoding (ntokBits N (S₀ := S))

/-- **One step of the machine of the nodes, as a program.** -/
def preStepP : Program (List (List (NTok n S.coupons N)) × RTok n S.coupons Ls.length B)
    (List (List (NTok n S.coupons N)))
    (prodBitEncoding (listBitEncoding (nodeListBits N (S := S))) (rtokBits Ls B (S := S)))
    (listBitEncoding (nodeListBits N (S := S))) :=
  let NE := ntokBits N (S₀ := S)
  let LNE := nodeListBits N (S := S)
  let I := prodBitEncoding (listBitEncoding LNE) (rtokBits Ls B (S := S))
  let st : Program _ _ I (listBitEncoding LNE) := projectFirst _ _
  let t : Program _ _ I (rtokBits Ls B (S := S)) := projectSecond _ _
  let kind : Program _ (Fin 4) I (finiteTypeBitEncoding (Fin 4)) :=
    (ofFiniteDomain _ (finiteTypeBitEncoding (Fin 4)) (keyKind Ls B (S := S))).comp t
  let chunk : Program _ _ I LNE := (ofFiniteDomain _ LNE (keyChunk Ls B trl N X)).comp t
  let h (i : ℕ) : Program _ _ I LNE := (selectFramedListGetD LNE []).comp ((constant I NB i).fanout st)
  let r0 : Program _ _ I (listBitEncoding LNE) := (consFramedList LNE).comp (chunk.fanout st)
  let r1 : Program _ _ I (listBitEncoding LNE) := (consFramedList LNE).comp
    (((appendFramedList NE).comp (((dropLastFramedList NE).comp (h 0)).fanout chunk)).fanout
      ((dropPrefixFramedList LNE 1).comp st))
  let r2 : Program _ _ I (listBitEncoding LNE) := (consFramedList LNE).comp
    (((appendFramedList NE).comp (chunk.fanout ((appendFramedList NE).comp ((h 1).fanout (h 0))))).fanout
      ((dropPrefixFramedList LNE 2).comp st))
  let isK (j : Fin 4) : Program _ Bool I boolBitEncoding :=
    (ofFiniteDomain _ boolBitEncoding (fun k : Fin 4 => decide (k = j))).comp kind
  ifProgram (isK 0) r0 (ifProgram (isK 1) r1 (ifProgram (isK 2) r2 st))

theorem preStepP_run (st : List (List (NTok n S.coupons N))) (t : RTok n S.coupons Ls.length B) :
    (preStepP Ls B trl N X).run (st, t) = preStep Ls B trl N X st t := by
  simp only [preStepP, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, constant_run, selectFramedListGetD_run, consFramedList_run, appendFramedList_run,
    dropLastFramedList_run, dropPrefixFramedList_run, preStep, List.getD_eq_getElem?_getD]
  generalize keyKind Ls B t = k
  fin_cases k <;> simp

/-- The uniform bound of the bits of a node. -/
abbrev ntokBound : ℕ := ∑ a : NTok n S.coupons N, (ntokBits N (S₀ := S)).size a

theorem nested_size_le (st : List (List (NTok n S.coupons N))) :
    (listBitEncoding (nodeListBits N (S := S))).size st ≤
      2 * (st.length * (2 * (totNodes N st * (ntokBound N (S := S) + 1) + 1) + 1) + 1) := by
  refine listBitEncoding_size_le _ st _ fun x hx => ?_
  refine (listBitEncoding_size_le _ x (ntokBound N (S := S))
    (fun a _ => finiteTypeBitEncoding_size_le_uniform _ a)).trans ?_
  have : x.length ≤ totNodes N st := by
    unfold totNodes
    exact List.le_sum_of_mem (List.mem_map_of_mem hx)
  have := Nat.mul_le_mul_right (ntokBound N (S := S) + 1) this
  omega

theorem preStep_bound :
    IntermediateStateSizeBound (listBitEncoding (nodeListBits N (S := S))) (rtokBits Ls B (S := S))
      (preStepP Ls B trl N X).run
      (monomialMajorant (16 * (chunkBound Ls B trl N X + 1) * (ntokBound N (S := S) + 2)) 2) := by
  intro init entries consumed remaining hsplit
  have hrun : TM2ThreadedListFold.stateAfter (preStepP Ls B trl N X).run init consumed =
      consumed.foldl (preStep Ls B trl N X) init := by
    simp only [TM2ThreadedListFold.stateAfter]
    congr 1
    funext st t
    exact preStepP_run Ls B trl N X st t
  rw [hrun]
  have hfold : ∀ (xs : List (RTok n S.coupons Ls.length B)) (st : List (List (NTok n S.coupons N))),
      totNodes N (xs.foldl (preStep Ls B trl N X) st) ≤ totNodes N st + xs.length * chunkBound Ls B trl N X ∧
        (xs.foldl (preStep Ls B trl N X) st).length ≤ st.length + xs.length := by
    intro xs
    induction xs with
    | nil => intro st; simp
    | cons x xs ih =>
        intro st
        rw [List.foldl_cons]
        obtain ⟨a1, a2⟩ := ih (preStep Ls B trl N X st x)
        obtain ⟨b1, b2⟩ := preStep_tot Ls B trl N X st x
        simp only [List.length_cons]
        constructor
        · nlinarith
        · omega
  obtain ⟨t1, t2⟩ := hfold consumed init
  have hin : (TM2ThreadedListFold.inputEncoding (listBitEncoding (nodeListBits N (S := S)))
      (rtokBits Ls B (S := S))).size (init, entries) =
      2 * (listBitEncoding (nodeListBits N (S := S))).size init + 1 +
        (listBitEncoding (rtokBits Ls B (S := S))).size entries := prodBitEncoding_size _ _ _
  have l1 := length_le_listBitEncodingSize (nodeListBits N (S := S)) init
  have l1' := sum_lengths_le_nestedListBitEncodingSize (ntokBits N (S₀ := S)) init
  have l2 := length_le_listBitEncodingSize (rtokBits Ls B (S := S)) entries
  have l3 : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have hsz := nested_size_le N (consumed.foldl (preStep Ls B trl N X) init)
  generalize (TM2ThreadedListFold.inputEncoding (listBitEncoding (nodeListBits N (S := S)))
    (rtokBits Ls B (S := S))).size (init, entries) = m at hin ⊢
  rw [monomialMajorant_eval]
  generalize hC : chunkBound Ls B trl N X = C at t1
  generalize hb : ntokBound N (S := S) = b at hsz
  have hL : (consumed.foldl (preStep Ls B trl N X) init).length ≤ m := by omega
  have hT : totNodes N (consumed.foldl (preStep Ls B trl N X) init) ≤ (C + 1) * m := by
    have h0 : totNodes N init ≤ (listBitEncoding (nodeListBits N (S := S))).size init := l1'
    have : totNodes N init ≤ m := by omega
    nlinarith
  generalize (consumed.foldl (preStep Ls B trl N X) init).length = ℓ at hL hsz
  generalize totNodes N (consumed.foldl (preStep Ls B trl N X) init) = τ at hT hsz
  have e1 : τ * (b + 1) ≤ (C + 1) * m * (b + 1) := Nat.mul_le_mul_right _ hT
  have e2 : ℓ * (2 * (τ * (b + 1) + 1) + 1) ≤ m * (2 * ((C + 1) * m * (b + 1) + 1) + 1) :=
    Nat.mul_le_mul hL (by omega)
  have e3 : 2 * (m * (2 * ((C + 1) * m * (b + 1) + 1) + 1) + 1) ≤ 16 * (C + 1) * (b + 2) * (m + 1) ^ 2 := by
    nlinarith
  omega

/-- **The machine of the nodes, as a program**: the nodes of the expansion in prefix order from the key. -/
def preKeyP : Program (List (RTok n S.coupons Ls.length B)) (List (NTok n S.coupons N))
    (listBitEncoding (rtokBits Ls B (S := S))) (nodeListBits N (S := S)) :=
  (selectFramedListGetD (nodeListBits N (S := S)) []).comp
    ((constant _ NB 0).fanout ((threadedListFold (listBitEncoding (nodeListBits N (S := S))) (rtokBits Ls B (S := S))
      (preStepP Ls B trl N X) _ 2 (preStep_bound Ls B trl N X)).comp
        ((constant _ (listBitEncoding (nodeListBits N (S := S))) []).fanout (Program.identity _))))

theorem preKeyP_run (key : List (RTok n S.coupons Ls.length B)) :
    (preKeyP Ls B trl N X).run key = (key.foldl (preStep Ls B trl N X) []).getD 0 [] := by
  simp only [preKeyP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    threadedListFold_run, TM2ThreadedListFold.foldWords, selectFramedListGetD_run, List.getD_eq_getElem?_getD]
  congr 3
  funext st t
  exact preStepP_run Ls B trl N X st t

/-- **The program of the nodes reads the key of a compressed expression into the nodes of its expansion.** -/
theorem preKeyP_localKey (htab : ∀ l u v, l ≠ trl → X.table l u v = none) (ws : WordProgram) (c : CExpr S)
    {s : Σ u v, OExpr S u v} {p : List ℕ} (h : CExpr.expandVars X ws c = some (s, p))
    (hp : ∀ q ∈ cPorts c, (spellCode Ls B (portWordAt ws q)).isSome) :
    (preKeyP Ls B trl N X).run (localKey (S := S) Ls B trl ws c) = preN N s.2.2 := by
  rw [preKeyP_run]
  have := foldl_preStep Ls B trl N X htab ws c s p h hp [] []
  rw [List.append_nil] at this
  rw [this]
  rfl

end SymPlGH.Paper.Section14Record
